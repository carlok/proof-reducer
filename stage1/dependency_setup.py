"""Run a project's documented dependency setup in the private baseline copy.

Lake runs `post_update` hooks only from `lake update`. A project with a locked
manifest can rely on such a hook to patch its dependencies, so building a fresh
copy without the update compiles different sources. The update must leave every
locked revision and project file unchanged. Its effect on the dependency
checkouts is hashed, and every later workspace must reproduce the same hash.
"""
import hashlib
import json
import subprocess
from pathlib import Path

from .runtime import atomic, sha

LOCK = 'lake-manifest.json'
POLICY = 'lake-update-locked-dependencies-v1'
PINNED = ('type', 'url', 'rev', 'subDir', 'dir', 'scope')


def locked(data):
    return {p['name']: {key: p.get(key) for key in PINNED} for p in data.get('packages', [])}


def git(package, *args):
    run = subprocess.run(['git', '-c', 'core.quotePath=false', *args], cwd=package, capture_output=True)
    if run.returncode:
        raise ValueError(f'Cannot inspect dependency {package.name}: ' + run.stderr.decode(errors='replace').strip())
    return run.stdout


def package_state(root, manifest):
    """Hash each Git dependency's revision and local source changes."""
    from .v01 import lake_package_directory_name
    base = root / (manifest.get('packagesDir') or '.lake/packages')
    rows = []
    for package in sorted(manifest.get('packages', []), key=lambda p: p['name']):
        if package.get('type') != 'git':
            continue
        path = base / lake_package_directory_name(package['name'])
        # A plain directory here would make Git report the enclosing repository.
        if not (path / '.git').exists():
            raise ValueError(f"Dependency {package['name']} has no Git checkout")
        head = git(path, 'rev-parse', 'HEAD').decode().strip()
        if head != package['rev']:
            raise ValueError(f"Dependency {package['name']} is at {head}, not its locked revision {package['rev']}")
        # Compiled output is rebuilt or fetched separately and is not source.
        scope = ('--', '.', ':(exclude).lake')
        tracked = git(path, 'diff', '--binary', '--no-ext-diff', '--no-textconv', '--no-renames', 'HEAD', *scope)
        names = git(path, 'ls-files', '--others', '--exclude-standard', '-z', *scope).split(b'\0')
        added = []
        for name in sorted(filter(None, names)):
            file = path / name.decode()
            added.append([name.decode(), str(file.readlink()) if file.is_symlink() else sha(file)])
        rows.append(dict(name=package['name'], rev=head, changed=bool(tracked or added),
                         tracked_diff_sha256=hashlib.sha256(tracked).hexdigest(), added=added))
    digest = hashlib.sha256(json.dumps([POLICY, rows], sort_keys=True).encode()).hexdigest()
    return dict(policy=POLICY, sha256=digest, packages=rows)


def prepare(root, source, source_files, adapter, receipt):
    """Run `lake update` once and return the hash of the resulting dependencies."""
    from .runtime import manifest
    if LOCK not in source_files:
        raise ValueError('--lake-update needs a committed lake-manifest.json. Without one, lake update already runs')
    lock = root / LOCK
    # An interrupted update can leave a rewritten copy, so start from the input.
    original = (source / LOCK).read_bytes()
    if hashlib.sha256(original).hexdigest() != source_files[LOCK]:
        raise ValueError('lake-manifest.json changed during the run')
    before = json.loads(original)
    if receipt.exists():
        saved = json.loads(receipt.read_text())
        if package_state(root, before)['sha256'] != saved['sha256']:
            raise ValueError('Dependency sources changed after lake update. Start a new run')
        return saved
    lock.write_bytes(original)
    adapter.run(root, 'dependency-setup', '--keep-toolchain', 'update')
    after = json.loads(lock.read_text())
    old, new = locked(before), locked(after)
    if (before.get('packagesDir') or '.lake/packages') != (after.get('packagesDir') or '.lake/packages'):
        raise ValueError('lake update changed the dependency directory')
    moved = sorted(name for name in old.keys() | new.keys() if old.get(name) != new.get(name))
    if moved:
        raise ValueError('lake update changed locked dependencies: ' + ', '.join(moved) +
                         '. Commit the updated lake-manifest.json before using --lake-update')
    # Lake can rewrite the file's layout. Keep the input's exact bytes.
    lock.write_bytes(original)
    if manifest(root) != source_files:
        raise ValueError('lake update changed project files. Commit its changes before using --lake-update')
    value = package_state(root, before)
    atomic(receipt, value)
    return value


def verify(root, identity):
    """Require a workspace to hold the dependency sources recorded for the baseline."""
    expected = identity.get('dependency_setup')
    if expected is None:
        return None
    actual = package_state(root, json.loads((root / LOCK).read_text()))
    if actual['sha256'] != expected:
        raise ValueError('Dependency sources differ from the original project after lake update')
    return dict(passed=True, policy=POLICY, sha256=expected,
                changed_packages=[p['name'] for p in actual['packages'] if p['changed']])
