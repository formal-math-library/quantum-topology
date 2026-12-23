import Canon.Lemmas.Braid.WordProblem
import Canon.Published.StringRewriting.Step

/-!
# The list of one-step rewritings of a word

For a finite list of rules the words that arise from a word by one rewriting step can be listed,
and `ListRewrite.rewrites` is such a list. The single-step reduction relation
`Published.StringRewriting.Step` has a set of rules that may be infinite.

## Main results

* `Published.Links.Rewrites.mem_rewrites_iff`: the list contains the words to which a word is
  reduced in a single step.
* `Published.Links.Rewrites.step_iff_exists_mem_rewrites`: the lists for finitely many of its rules
  determine the reduction relation of any string-rewriting system.
-/

namespace Published.Links.Rewrites

variable {α : Type*}

/-- A step `ListRewrite.Step` for a list of rules is a step `Published.StringRewriting.Step` for the
set of these rules. -/
theorem listStep_iff (R : List (List α × List α)) (u v : List α) :
    ListRewrite.Step R u v ↔ StringRewriting.Step {p | p ∈ R} u v :=
  Iff.rfl

variable [DecidableEq α]

/-- The list `ListRewrite.rewrites R u` contains the word `v` exactly when `u` is reduced to `v` in
a single step `Published.StringRewriting.Step` of the system whose rules are listed in `R`. -/
theorem mem_rewrites_iff (R : List (List α × List α)) (u v : List α) :
    v ∈ ListRewrite.rewrites R u ↔ StringRewriting.Step {p | p ∈ R} u v :=
  ListRewrite.mem_rewrites.trans (listStep_iff R u v)

/-- A string-rewriting system `R`, finite or infinite, reduces `u` to `v` in a single step exactly
when `v` is in the list `ListRewrite.rewrites L u` for some list `L` of rules of `R`. -/
theorem step_iff_exists_mem_rewrites (R : Set (List α × List α)) (u v : List α) :
    StringRewriting.Step R u v ↔
      ∃ L : List (List α × List α), (∀ p ∈ L, p ∈ R) ∧ v ∈ ListRewrite.rewrites L u := by
  simp only [mem_rewrites_iff]
  constructor
  · rintro ⟨s, hs, h⟩
    exact ⟨[s], by simpa using hs, s, by simp, h⟩
  · rintro ⟨L, hL, s, hs, h⟩
    exact ⟨s, hL s hs, h⟩

end Published.Links.Rewrites
