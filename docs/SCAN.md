# Source scan

`proof-reducer scan` estimates how much of a project its targets don't use. It reads source text only, so it needs no Lean installation and no build. It never changes the project.

```sh
proof-reducer scan ./project --target Namespace.main
proof-reducer scan ./repository --subdir lean --comparator ComparatorChallenges --json unused.json
```

The first command keeps the theorems that you name. The second keeps every theorem listed in a folder of [Comparator](https://github.com/leanprover/comparator) challenge files. `--json` writes each likely unused declaration with its module, line count and step. Step 1 is a declaration that nothing mentions. Step 2 is one that only step 1 declarations mention, and so on.

## What it does

1. Follow imports from the targets' modules. Modules outside the package count as dependencies and aren't read.
2. Find each theorem, lemma, definition and abbreviation, and count where its name appears.
3. Mark a declaration as unused when only its own body mentions it. Repeat with those bodies ignored.

Names are matched by their last component. If two declarations end in `main`, a mention of either one keeps both. Declarations with attributes always count as used, and so do instances, structures and anything else that the scan doesn't read in full.

## How close it is

MarkoffModP has a [published extract](MARKOFFMODP.md) that Lean checked. With the same 14 targets and keep file, the scan gives:

| Declarations | Count | Code lines |
|---|---:|---:|
| Flagged by the scan | 1,257 | 24,733 |
| Removed by the checked extract | 1,276 | 24,546 |
| In both | 1,208 | 23,835 |

So 96% of the flagged declarations were also removed, and the scan found 95% of the removed ones. Line counts here cover theorems, lemmas, definitions and abbreviations. This is one project, so expect the figures to vary.

## Limits

- **It verifies nothing.** Use `proof-reducer trim` to remove code and have Lean check the result.
- Unused doesn't mean unwanted. A declaration can explain an argument, follow a paper or prove a result that you didn't list as a target.
- A macro or tactic that builds a name from parts can hide a use.
- A macro that opens a namespace can hide a target's full name. Pass the module with `--module` in that case.
