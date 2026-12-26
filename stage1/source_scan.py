"""Estimate unused declarations from source text, without building anything.

The scan reads the modules that the targets import and matches names as text.
It never edits a project and proves nothing. Anything it cannot read with
confidence counts as used, so parsing gaps should lower the estimate.
"""
import argparse
from array import array
from bisect import bisect_right
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
import json
import os
from pathlib import Path
import re
import sys

from .runtime import atomic

POLICY = 'source-text-names-v1'
CHUNK = 256

WORD = re.compile(r"[^\W\d][\w'!?₀-₉ᵢⱼ]*")
IMPORT = re.compile(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(.+)$', re.M)
LEXEME = re.compile(
    r'''r(?P<h>\#+)".*?"(?P=h)|(?<!\w)r"[^"]*"|"(?:[^"\\]|\\.)*"'''
    r"""|(?<![\w'])'(?:\\[^'\n]*|[^'\\\n])'|--[^\n]*|/-|-/""", re.S)
MODIFIER = r'(?:(?:private|protected|noncomputable|public|nonrec|unsafe|partial)\s+)*'
ATTRIBUTE = r'(?:@\[(?:[^\[\]]|\[[^\[\]]*\])*\]\s*)*'
DECLARATION = re.compile(
    r'^(?P<attr>' + ATTRIBUTE + r')' + MODIFIER +
    r'(?P<kind>theorem|lemma|def|abbrev)\s+(?P<name>[^\s:({\[⦃]+?)(?=\.?[\s:({\[⦃])', re.M)
# A line at the left margin starts a new command unless it continues a proof.
# Indented commands also end the previous declaration.
BOUNDARY = re.compile(
    r'^(?!(?:by|where|termination_by|decreasing_by|with|then|else|from|deriving\s+\w+(?:\s*,\s*\w+)*\s*$)\b)[^\s|)\]}⟩]'
    r'|^[ \t]+(?=(?:@\[|(?:(?:private|protected|noncomputable|public|nonrec|unsafe|partial|local|scoped|meta)\s+)*'
    r'(?:theorem|lemma|def|abbrev|instance|structure|class|inductive|alias|export|attribute|namespace|section|end)\b))', re.M)
SCOPE = re.compile(
    r'^\s*(?:(?:@\[[^\]]*\]\s*)?(?:(?:public|noncomputable|meta)\s+)*(?P<section>section)\b'
    r'|namespace\s+(?P<namespace>\S+)|(?P<end>end)\b(?:[ \t]+(?P<closed>\S+))?)', re.M)
IGNORED = {'.lake', '.git', 'build', 'lake-packages'}


def without_comments(text):
    """Drop comments, including nested ones. Keep strings, which can hold names."""
    kept, start, depth = [], 0, 0
    position = 0
    while match := LEXEME.search(text, position):
        token, position = match[0], match.end()
        if depth:
            if token == '/-':
                depth += 1
            elif token == '-/':
                depth -= 1
                start = position
            elif token not in ('-/', '/-'):
                # Quotes and dashes have no meaning inside a comment.
                position = match.start() + 1
        elif token == '/-':
            kept.append(text[start:match.start()] + ' ')
            depth = 1
        elif token.startswith('--'):
            kept.append(text[start:match.start()])
            start = position
    if not depth:
        kept.append(text[start:])
    return ''.join(kept)


def code_lines(text):
    return sum(1 for line in text.split('\n') if line.strip())


def commands(text):
    """Yield (match, body, readable) for each declaration in comment-free text."""
    starts = [m.start() for m in BOUNDARY.finditer(text)] + [len(text)]
    for match in DECLARATION.finditer(text):
        body = text[match.start():starts[bisect_right(starts, match.start('kind'))]]
        before = starts[max(0, bisect_right(starts, match.start()) - 2)]
        last = match['name'].split('.')[-1]
        # An attribute can register the declaration, even on an earlier line.
        readable = (not match['attr'] and WORD.fullmatch(last) is not None and
                    not (before < match.start() and text.startswith('@[', before)))
        yield match, body, readable


def full_names(text):
    """Best-effort qualified names, used only to find a target's module."""
    scopes, events = [], [(m.start(), m, None) for m in SCOPE.finditer(text)]
    events += [(m.start('kind'), None, m['name']) for m in DECLARATION.finditer(text)]
    for _, scope, name in sorted(events, key=lambda e: e[0]):
        if name is not None:
            prefix = [part for part in scopes if part]
            yield name.removeprefix('_root_.') if name.startswith('_root_.') else '.'.join([*prefix, name])
        elif scope['namespace']:
            scopes.append(scope['namespace'])
        elif scope['section']:
            scopes.append(None)
        elif scopes:
            scopes.pop()


class Project:
    def __init__(self, root):
        self.root = root
        folders = [root]
        for name in ('lakefile.toml', 'lakefile.lean'):
            if (root/name).is_file():
                found = re.findall(r'srcDir\s*:?=\s*"([^"]+)"', (root/name).read_text(encoding='utf-8'))
                folders += [root/value for value in found]
        self.folders = [f for f in dict.fromkeys(folders) if f.is_dir()]
        if not any((root/name).is_file() for name in ('lakefile.toml', 'lakefile.lean')):
            raise ValueError(f'No Lake project in {root}. Use --subdir for a package inside a repository')

    def path(self, module):
        *parents, last = module.split('.')
        relative = Path(*parents, last + '.lean')
        return next((folder/relative for folder in self.folders if (folder/relative).is_file()), None)

    def text(self, module):
        return without_comments(self.path(module).read_text(encoding='utf-8'))

    def closure(self, roots):
        """Project modules reachable from the roots. Other imports are dependencies."""
        found, queue = set(), list(roots)
        while queue:
            module = queue.pop()
            if module in found or self.path(module) is None:
                continue
            found.add(module)
            for match in IMPORT.finditer(self.text(module)):
                queue += match[1].split()
        return sorted(found)

    def locate(self, targets, modules=()):
        """Find the module that declares each target. Search the given modules first."""
        for module in modules:
            if self.path(module) is None:
                raise ValueError(f'No module {module} in {self.root}')
        # A macro can set the namespace, so a named module needs only the last component.
        given = {t: m for m in modules for t in targets if t.split('.')[-1] in declared((self, [m]))}
        targets = [t for t in targets if t not in given]
        if not targets:
            return given
        wanted, owners, stated = {t.split('.')[-1] for t in targets}, defaultdict(set), set()
        needles = [w.encode() for w in wanted]
        for folder, names, files in os.walk(self.root):
            names[:] = [n for n in names if n not in IGNORED]
            for name in files:
                path = Path(folder)/name
                if path.suffix != '.lean' or name == 'lakefile.lean':
                    continue
                raw = path.read_bytes()
                if not any(n in raw for n in needles):
                    continue
                text = without_comments(raw.decode('utf-8'))
                present = set(full_names(text)) & set(targets)
                for target in present:
                    base = max((f for f in self.folders if path.is_relative_to(f)), key=lambda f: len(f.parts))
                    module = '.'.join(path.relative_to(base).with_suffix('').parts)
                    owners[target].add(module)
                    if re.search(r'\bsorry\b', text):
                        stated.add(module)
        for target in targets:
            if len(owners[target]) > 1:
                # A challenge file states the theorem without proving it.
                owners[target] = owners[target] - stated or owners[target]
            if len(owners[target]) != 1:
                where = ', '.join(sorted(owners[target])) or 'no module'
                raise ValueError(f'Found {target} in {where}. Use its full name, or name its module with --module')
        return given | {t: next(iter(owners[t])) for t in targets}


def comparator_targets(folder):
    """Read targets from a folder of Comparator challenge files."""
    modules, names = set(), set()
    for path in sorted(folder.rglob('*.json')):
        value = json.loads(path.read_text(encoding='utf-8'))
        if isinstance(value, dict) and value.get('solution_module') and value.get('theorem_names'):
            modules.add(value['solution_module'])
            names.update(value['theorem_names'], value.get('definition_names') or [])
    if not modules:
        raise ValueError(f'No Comparator challenge files in {folder}')
    return modules, names


def declared(job):
    project, modules = job
    return {m['name'].split('.')[-1] for name in modules for m, _, _ in commands(project.text(name))}


_ids = {}


def share(ids):
    global _ids
    _ids = ids


def counted(text):
    pairs = Counter(_ids[w] for w in WORD.findall(text) if w in _ids)
    return array('I', [value for pair in pairs.items() for value in pair]).tobytes()


def mentions(job):
    """Count declared names in each module and inside each declaration."""
    project, modules = job
    result = []
    for module in modules:
        text = project.text(module)
        rows = []
        for match, body, readable in commands(text):
            key, packed = _ids[match['name'].split('.')[-1]], counted(body)
            rows.append((key, match['name'], readable, code_lines(body), dict(pairs(packed)).get(key, 0), packed))
        result.append((module, code_lines(text), counted(text), rows))
    return result


def pairs(packed):
    values = array('I')
    values.frombytes(packed)
    return zip(values[::2], values[1::2])


def scan(project, roots, keep, jobs=1):
    """Return the modules read and the declarations that nothing kept refers to."""
    modules = project.closure(roots)
    batches = [(project, modules[i:i+CHUNK]) for i in range(0, len(modules), CHUNK)]
    ids = {}
    with ProcessPoolExecutor(jobs) as pool:
        for names in pool.map(declared, batches):
            for name in names:
                ids.setdefault(name, len(ids))
    total, sizes, rows = array('q', bytes(8*len(ids))), {}, []
    with ProcessPoolExecutor(jobs, initializer=share, initargs=(ids,)) as pool:
        for part in pool.map(mentions, batches):
            for module, lines, packed, found in part:
                sizes[module] = lines
                for key, count in pairs(packed):
                    total[key] += count
                rows += [(module, *row) for row in found]
    protected = {ids[name.split('.')[-1]] for name in keep if name.split('.')[-1] in ids}
    named = defaultdict(list)
    for index, row in enumerate(rows):
        if row[3] and row[1] not in protected:
            named[row[1]].append(index)
    unused, removed, step, changed = [], set(), 0, set(named)
    while changed:
        # Removing one unused declaration can free the ones that it used.
        step += 1
        found = [i for key in changed for i in named.get(key, ()) if i not in removed and total[key] == rows[i][5]]
        removed.update(found)
        changed = set()
        for index in found:
            module, _, name, _, lines, _, packed = rows[index]
            unused.append(dict(module=module, name=name, lines=lines, step=step))
            for key, count in pairs(packed):
                total[key] -= count
                changed.add(key)
    unused.sort(key=lambda row: (-row['lines'], row['module'], row['name']))
    return sizes, len(rows), unused


def summary(value):
    percent = 100*value['unused_lines']/max(1, value['code_lines'])
    lines = ['# Source scan', '',
             'This is an estimate from source text. Nothing was built, checked or changed.', '',
             f"- Modules read: {value['modules']:,}",
             f"- Code lines: {value['code_lines']:,}, without comments and blank lines",
             f"- Likely unused: {value['unused_lines']:,} lines ({percent:.1f}%) in {len(value['unused']):,} of "
             f"{value['declarations']:,} declarations"]
    by_module = Counter()
    for row in value['unused']:
        by_module[row['module']] += row['lines']
    if by_module:
        lines += ['', '| Module | Likely unused lines |', '| --- | ---: |']
        lines += [f'| `{module}` | {count:,} |' for module, count in by_module.most_common(10)]
    lines += ['', 'Unused means that no kept declaration mentions the name. It can still explain an argument '
              'or prove a result that you did not list.',
              'Run `proof-reducer trim` to remove code and check the result with Lean.', '']
    return '\n'.join(lines)


def main(argv=None):
    p = argparse.ArgumentParser(prog='proof-reducer scan', description='Estimate unused declarations from source '
                                'text. It needs no Lean installation or build, and it verifies nothing.')
    p.add_argument('project', type=Path, help='local checkout')
    p.add_argument('--target', action='append', default=[], help='fully qualified theorem name to keep; repeatable')
    p.add_argument('--module', action='append', default=[], help='module that declares a target, when a macro hides its full name; repeatable')
    p.add_argument('--comparator', type=Path, metavar='DIR',
                   help='folder of Comparator challenge files, relative to the package; keeps every theorem they list')
    p.add_argument('--keep', type=Path, help='UTF-8 file of declaration names to keep, one per line')
    p.add_argument('--subdir', default='', help='path to the Lean package within the repository')
    p.add_argument('--json', type=Path, metavar='FILE', help='write every likely unused declaration to a new file')
    p.add_argument('--jobs', type=int, default=min(4, os.cpu_count() or 1), help='worker processes')
    args = p.parse_args(argv)
    if not args.target and not args.comparator:
        p.error('give at least one --target, or --comparator')
    if args.module and not args.target:
        p.error('--module needs a --target')
    if args.jobs < 1:
        p.error('--jobs must be positive')
    try:
        if args.json and args.json.exists():
            raise ValueError(f'{args.json} already exists')
        project = Project((args.project.expanduser()/args.subdir).resolve())
        targets = [t.removeprefix('_root_.') for t in dict.fromkeys(args.target)]
        roots, keep = set(), set(targets)
        if targets:
            roots.update(project.locate(targets, args.module).values())
        if args.comparator:
            modules, names = comparator_targets(project.root/args.comparator)
            absent = sorted(m for m in modules if project.path(m) is None)
            if absent:
                raise ValueError('Missing solution modules: ' + ', '.join(absent[:5]))
            roots |= modules
            keep |= names
        from .review import read_keep
        committed = project.root/'.proof-reducer-keep'
        keep |= {*read_keep(args.keep), *read_keep(committed if committed.is_file() else None)}
        sizes, count, unused = scan(project, roots, keep, args.jobs)
        value = dict(schema=1, verified=False, policy=POLICY, targets=sorted(keep), root_modules=sorted(roots),
                     modules=len(sizes), code_lines=sum(sizes.values()), declarations=count,
                     unused_lines=sum(row['lines'] for row in unused), unused=unused)
        if args.json:
            atomic(args.json, value)
    except (OSError, ValueError) as exc:
        print('proof-reducer scan: ' + str(exc), file=sys.stderr)
        return 1
    print(summary(value))
    return 0
