/-
Slices with one generator have instanton homology modulo two.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Slice

/-!
# Slices with one generator

If all critical connections of a slice are equivalent, then its differential modulo two is zero, so
the slice has homology.

## Main results

* `FurtherProofs.Orbifold.ModTwoSlice.differential_eq_zero`
* `FurtherProofs.Orbifold.ModTwoSlice.not_isExact`
-/

namespace FurtherProofs.Orbifold.ModTwoSlice

variable {N : ModTwoSlice}

/-- The differential is zero if there is at most one generator. -/
theorem differential_eq_zero [Subsingleton N.Generator] : N.differential = 0 :=
  Matrix.ext fun s t => Subsingleton.elim s t ▸ N.differential_self s

/-- A slice with one generator has homology modulo two. -/
theorem not_isExact (h : Nat.card N.Generator = 1) : ¬ N.IsExact := by
  obtain ⟨_, ⟨s⟩⟩ := Nat.card_eq_one_iff_unique.1 h
  have h1 (c) : N.boundary c = 0 := by
    rw [boundary, Finsupp.linearCombination_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    ext u
    simp [differential_eq_zero]
  intro h2
  obtain ⟨c, hc⟩ := h2 (x := Finsupp.single s 1) (h1 _)
  exact Finsupp.single_ne_zero.2 one_ne_zero (hc.symm.trans (h1 c))

end FurtherProofs.Orbifold.ModTwoSlice
