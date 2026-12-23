import Canon.Lemmas.FurtherTheory.StringLinkIntegral.Shuffle
import Canon.Published3.Combinatorics.Shuffle

/-!
# Two forms of shuffles

The shuffles `FurtherTheory.StringLinkIntegral.shuffles a b d` are bijections from two sets of `a`
and `b` places onto `d` places. The official shuffles `Published3.shuffles a b` are permutations of
`a + b` places, the two sets being the first `a` and the last `b` places.

## Main results

* `Published3.Links.Shuffles.mem_shuffles_iff`: for `d = a + b` they are the same shuffles.
* `Published3.Links.Shuffles.shuffles_eq_empty`: for other `d` there are none.
-/

namespace Published3.Links.Shuffles

open FurtherTheory

variable {a b d : ℕ}

/-- **The shuffles agree**: a bijection from two sets of places is a shuffle exactly when the
permutation that it gives, with the one set before the other, is an official shuffle. -/
theorem mem_shuffles_iff (e : Fin a ⊕ Fin b ≃ Fin (a + b)) :
    e ∈ StringLinkIntegral.shuffles a b (a + b) ↔
      finSumFinEquiv.symm.trans e ∈ shuffles a b := by
  rw [StringLinkIntegral.mem_shuffles, shuffles, Finset.mem_filter,
    and_iff_right (Finset.mem_univ _)]
  simp only [Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
  exact Iff.rfl

/-- There are no shuffles onto a number of places other than `a + b`. -/
theorem shuffles_eq_empty (h : a + b ≠ d) : StringLinkIntegral.shuffles a b d = ∅ :=
  Finset.eq_empty_of_forall_notMem fun e _ => h (by simpa using Fintype.card_congr e)

end Published3.Links.Shuffles
