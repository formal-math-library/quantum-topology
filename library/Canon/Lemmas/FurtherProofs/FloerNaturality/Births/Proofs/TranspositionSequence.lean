/-
Sequences in a group that satisfy the relations of neighbouring transpositions.
-/
import Mathlib.Algebra.Group.Commute.Hom
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.GroupTheory.ResiduallyFinite

/-!
# Sequences of transpositions in residually finite groups

The transpositions `(n, n + 1)` of the natural numbers are involutions, neighbours satisfy the braid
relation, and all others commute. In a residually finite group every sequence with these relations
is constant.

## Main results

* `FurtherProofs.FloerNaturality.IsTranspositionSequence.eq_succ`.
-/

namespace FurtherProofs.FloerNaturality

variable {G H : Type*} [Group G] [Group H]

/-- The sequence satisfies the relations of the transpositions `(n, n + 1)`. -/
structure IsTranspositionSequence (x : ℕ → G) : Prop where
  mul_self : ∀ n, x n * x n = 1
  braid : ∀ n, x n * x (n + 1) * x n = x (n + 1) * x n * x (n + 1)
  commute : ∀ ⦃i j⦄, i + 2 ≤ j → Commute (x i) (x j)

namespace IsTranspositionSequence

variable {x : ℕ → G}

/-- Homomorphisms keep the relations. -/
theorem map (h : IsTranspositionSequence x) (f : G →* H) :
    IsTranspositionSequence fun n => f (x n) where
  mul_self n := by rw [← map_mul, h.mul_self, map_one]
  braid n := by simp only [← map_mul, h.braid]
  commute _ _ hij := Commute.map (h.commute hij) f

/-- Neighbours that commute are equal. -/
theorem eq_of_commute (h : IsTranspositionSequence x) {n : ℕ} (hc : Commute (x n) (x (n + 1))) :
    x n = x (n + 1) := by
  have h1 := h.braid n
  rw [hc.eq, mul_assoc, h.mul_self, mul_one, ← hc.eq, mul_assoc, h.mul_self, mul_one] at h1
  exact h1.symm

/-- If two neighbours are equal, then all terms are. -/
theorem eq_of_eq_succ (h : IsTranspositionSequence x) {k : ℕ} (hk : x k = x (k + 1)) (n : ℕ) :
    x n = x (n + 1) := by
  have up : ∀ n, k ≤ n → x n = x (n + 1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact hk
    | succ n _ ih => exact h.eq_of_commute (ih ▸ h.commute le_rfl)
  rcases le_or_gt k n with hn | hn
  · exact up n hn
  · refine Nat.decreasingInduction (motive := fun m _ => x m = x (m + 1)) (n := k) ?_ hk hn.le
    intro m _ ih
    exact h.eq_of_commute (ih ▸ h.commute le_rfl)

/-- In a finite group such a sequence is constant. -/
theorem eq_succ_of_finite [Finite G] (h : IsTranspositionSequence x) (n : ℕ) :
    x n = x (n + 1) := by
  obtain ⟨i, j, hij, e⟩ := Finite.exists_ne_map_eq_of_infinite x
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm e.symm (by omega)
  exact h.eq_of_eq_succ (k := j) (h.eq_of_commute (by
    rw [← e]
    exact h.commute (by omega))) n

/-- **In a residually finite group a sequence with the relations of the transpositions
`(n, n + 1)` is constant.** -/
theorem eq_succ [Group.ResiduallyFinite G] (h : IsTranspositionSequence x) (n : ℕ) :
    x n = x (n + 1) := by
  by_contra hne
  obtain ⟨N, hN⟩ := Group.exists_finiteIndexNormalSubgroup_of_residuallyFinite _ _ hne
  exact hN ((h.map (QuotientGroup.mk' N.toSubgroup)).eq_succ_of_finite n)

end IsTranspositionSequence

end FurtherProofs.FloerNaturality
