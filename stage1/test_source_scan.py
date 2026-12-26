"""The scan must count anything it cannot read as used."""
import contextlib
import io
import json
import tempfile
import unittest
from pathlib import Path

from .cli import main
from .source_scan import full_names, without_comments


class SourceScanTests(unittest.TestCase):
    def setUp(self):
        holder = tempfile.TemporaryDirectory()
        self.addCleanup(holder.cleanup)
        self.root = Path(holder.name)/'project'
        self.root.mkdir()
        (self.root/'lakefile.toml').write_text('name = "app"\n[[lean_lib]]\nname = "App"\n')

    def write(self, name, text):
        path = self.root/name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def run_scan(self, *options):
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            code = main(['scan', str(self.root), '--jobs', '1', *options])
        return code, out.getvalue(), err.getvalue()

    def unused(self, *options):
        result = self.root.parent/'scan.json'
        result.unlink(missing_ok=True)
        code, _, err = self.run_scan('--json', str(result), *(options or ('--target', 'target')))
        self.assertEqual(code, 0, err)
        self.value = json.loads(result.read_text())
        return {row['name'] for row in self.value['unused']}

    def test_chain_across_modules(self):
        self.write('App.lean', 'import App.Lib\nimport Mathlib\n\ntheorem target : True := used\n')
        self.write('App/Lib.lean', 'theorem used : True := trivial\n\ntheorem a : True := trivial\n\n'
                                   'theorem b : True := a\n\n-- b is mentioned here\n/- and b /- b -/ b -/\n'
                                   'theorem c : True :=\n  b\n')
        self.write('App/Other.lean', 'theorem elsewhere : True := c\n')
        self.assertEqual(self.unused(), {'a', 'b', 'c'})
        self.assertEqual({r['name']: r['step'] for r in self.value['unused']}, {'c': 1, 'b': 2, 'a': 3})
        self.assertEqual((self.value['modules'], self.value['unused_lines'], self.value['code_lines']), (2, 4, 8))
        self.assertIs(self.value['verified'], False)

    def test_unreadable_forms_count_as_used(self):
        # Each case names `helper` in a form that the scan does not fully read.
        cases = {
            'alias': 'theorem helper : True := trivial\n\nalias short := helper\n',
            'alias after an unused theorem': 'theorem helper : True := trivial\n\ntheorem gone : True := trivial\nalias short := helper\n',
            'export': 'theorem helper : True := trivial\n\ntheorem gone : True := trivial\nexport Foo (helper)\n',
            'attribute': '@[simp] theorem helper : True := trivial\n',
            'attribute line': '@[simp]\ntheorem helper : True := trivial\n',
            'nested attribute': '@[foo [a [b]]]\ntheorem helper : True := trivial\n',
            'later attribute': 'theorem helper : True := trivial\n\nattribute [simp] helper\n',
            'instance': 'theorem helper : True := trivial\n\ninstance : Foo := ⟨helper⟩\n',
            'indented command': 'theorem helper : True := trivial\n\ntheorem gone : True := trivial\n  instance : Foo := ⟨helper⟩\n',
            'string': 'theorem helper : True := trivial\n\ninitialize register "a -- b" helper\n',
            'raw string': 'theorem helper : True := trivial\n\ninitialize register r#"a " -- b"# helper\n',
            'quote character': "theorem helper : True := trivial\n\ninitialize register '\"' helper -- \"\n",
            'escaped name': 'theorem «helper» : True := trivial\n',
            'macro': 'theorem helper : True := trivial\n\nmacro "go" : tactic => `(tactic| exact helper)\n',
        }
        for label, text in cases.items():
            with self.subTest(label):
                self.write('App.lean', text + '\ntheorem target : True := trivial\n')
                self.assertFalse({'helper', '«helper»'} & self.unused())

    def test_universe_names_and_wrapped_proofs(self):
        self.write('App.lean', 'theorem helper.{u} (α : Type u) : True := trivial\n\n'
                               'theorem spare.{u} (α : Type u) : True :=\nby\n  trivial\n\n'
                               "theorem target : True := helper.{0} Nat\n")
        self.assertEqual(self.unused(), {'spare'})
        self.assertEqual(self.value['unused_lines'], 3)

    def test_brackets_that_end_a_proof_are_not_attributes(self):
        self.write('App.lean', 'theorem target : True := by\n  simp [Nat]\n\ntheorem spare : True := trivial\n')
        self.assertEqual(self.unused(), {'spare'})

    def test_keep_and_committed_keep_file(self):
        self.write('App.lean', 'theorem a : True := trivial\n\ntheorem b : True := a\n\n'
                               'theorem c : True := trivial\n\ntheorem target : True := trivial\n')
        keep = self.root.parent/'keep.txt'
        keep.write_text('b # public\n')
        self.assertEqual(self.unused('--target', 'target', '--keep', str(keep)), {'c'})
        self.write('.proof-reducer-keep', 'c\n')
        self.assertEqual(self.unused(), {'a', 'b'})

    def test_targets_are_found_by_full_name(self):
        self.write('App.lean', 'import App.A\nimport App.B\n')
        self.write('App/A.lean', 'namespace One\nsection\ntheorem main : True := trivial\nend\nend One\n')
        self.write('App/B.lean', 'namespace Two\ntheorem main : True := trivial\nend Two\n')
        self.write('.lake/packages/x/X.lean', 'namespace One\ntheorem main : True := trivial\nend One\n')
        self.unused('--target', 'One.main')
        self.assertEqual(self.value['root_modules'], ['App.A'])
        self.write('Challenge.lean', 'theorem One.main : True := by sorry\n')
        self.unused('--target', 'One.main')
        self.assertEqual(self.value['root_modules'], ['App.A'])
        for target in ('main', 'Three.main'):
            code, _, err = self.run_scan('--target', target)
            self.assertEqual(code, 1)
            self.assertIn('in no module', err)

    def test_module_names_a_target_hidden_by_a_macro(self):
        self.write('App.lean', 'open_pair\n\ntheorem main : True := trivial\n\ntheorem spare : True := trivial\n')
        self.assertEqual(self.run_scan('--target', 'Hidden.main')[0], 1)
        self.assertEqual(self.unused('--target', 'Hidden.main', '--module', 'App'), {'spare'})
        code, _, err = self.run_scan('--target', 'Hidden.main', '--module', 'Gone')
        self.assertEqual((code, 'No module Gone' in err), (1, True))

    def test_comparator_folder_and_source_directory(self):
        (self.root/'lakefile.toml').write_text('name = "app"\n[[lean_lib]]\nname = "App"\nsrcDir = "src"\n')
        self.write('src/App/A.lean', 'theorem a : True := trivial\n\ntheorem shared : True := trivial\n')
        self.write('src/App/B.lean', 'import App.A\n\ntheorem b : True := shared\n\ntheorem spare : True := trivial\n')
        for name in 'AB':
            self.write(f'Challenges/{name}.json', json.dumps(dict(
                solution_module=f'App.{name}', theorem_names=[name.lower()])))
        self.assertEqual(self.unused('--comparator', 'Challenges'), {'spare'})
        self.write('Challenges/C.json', json.dumps(dict(solution_module='App.C', theorem_names=['c'])))
        code, _, err = self.run_scan('--comparator', 'Challenges')
        self.assertEqual((code, 'Missing solution modules: App.C' in err), (1, True))

    def test_summary_says_nothing_was_checked(self):
        self.write('App.lean', 'theorem spare : True := trivial\n\ntheorem target : True := trivial\n')
        code, out, _ = self.run_scan('--target', 'target')
        self.assertEqual(code, 0)
        self.assertIn('Nothing was built, checked or changed.', out)
        self.assertIn('1 lines (50.0%) in 1 of 2 declarations', out)

    def test_comments_and_scopes(self):
        self.assertEqual(without_comments('a /- "x -/ b -- "\nc "--" d \'"\' e /- /- -/ -- -/ f').split(),
                         ['a', 'b', 'c', '"--"', 'd', "'\"'", 'e', 'f'])
        text = 'namespace A\nnoncomputable section\ntheorem x : T := y\nend\nnamespace B.C\ntheorem _root_.z : T := y\nlemma w : T := y\nend B.C\nend A\n'
        self.assertEqual(list(full_names(text)), ['A.x', 'z', 'A.B.C.w'])


if __name__ == '__main__':
    unittest.main()
