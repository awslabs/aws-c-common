# Changelog fragments

Each customer-visible pull request adds one JSON fragment to `.changes/preview/`.
A release rolls every fragment into a new section of [`CHANGELOG.md`](../CHANGELOG.md)
and deletes the fragments, in the same commit as the version bump.

## Pull request title

`<type>(<scope>)!: <summary>`, where `(<scope>)` and `!` are optional. GitHub's
Revert button title, `Revert "<original title>"`, is accepted as a `revert`.

| Type | Use for | Fragment | Release section |
|---|---|---|---|
| `feat` | a new capability | required | Features |
| `fix` | a bug fix | required | Fixes |
| `change` | a behavior change that is neither, such as a new default | required | Changes |
| `revert` | undoing a merged change | required | Reverts |
| `chore` | anything else: CI, tests, docs, refactoring, changelog corrections | none | not rendered |

## Fragment

`.changes/preview/<PR number>.json`, with exactly these fields:

```json
{
  "pr": 123,
  "type": "fix",
  "summary": "A customer-facing description of the change."
}
```

| Field | Value |
|---|---|
| `pr` | this pull request's number; must match the filename |
| `type` | the type in the pull request title |
| `summary` | one or two customer-facing sentences; Markdown is fine, links are not needed |

The pre-merge check enforces the title format and, for every type except `chore`,
exactly one new fragment at the pull request's own path with a matching type. It
refuses changes to any other fragment. A `chore` may change anything under
`.changes/`, which is how a wrong or reverted entry is corrected. When the fragment
is missing, the check comments a template on the pull request.

## Release

- Fragments render under `## [<version>] — <date>`, newest release first, one
  section per type. Entries from pull requests labelled `minor` render under
  "Possible Breaking Changes" instead.
- With `freeze-changelog`, every release outside the minor line being released
  moves to `.changes/<oldest>-<newest>.md`, linked under "Earlier releases".

## Finding a change

| You want | Look here |
|---|---|
| unreleased | `.changes/preview/*.json` on `main` |
| released | [`CHANGELOG.md`](../CHANGELOG.md), or `.changes/<oldest>-<newest>.md` for frozen releases |
| an exact tag | the GitHub release for that tag |
