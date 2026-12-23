import Canon.Lemmas.Braid.Dehornoy.Moves
import Canon.Lemmas.Braid.Perm
import Mathlib.GroupTheory.Coxeter.Matrix

/-!
# Generators of the braid group that commute

Two letters of Artin's presentation of the braid group are far apart when their indices differ by
at least two. These are the pairs of letters for which the presentation has a commuting relator, and
the pairs of different generators that commute in the braid group.

## Main results

* `Published.Links.FarGenerators.far_iff_commute`: two letters are far apart exactly when they are
  different and their generators commute.
* `Published.Links.FarGenerators.far_iff_coxeterMatrix`: the same condition in the Coxeter matrix.
-/

namespace Published.Links.FarGenerators

open Braid Braid.BraidGroup

/-- Two indices are far apart in the sense of `HandleReduction.Far` exactly when the Coxeter matrix
of type `A` has the entry `2` there. -/
theorem far_iff_coxeterMatrix {n : ℕ} {i j : Fin n} :
    HandleReduction.Far i j ↔ CoxeterMatrix.A n i j = 2 := by
  change _ ↔ (if i = j then 1 else if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then 3 else 2) = 2
  rw [HandleReduction.Far]
  split_ifs with h
  · simp [h]
  · omega
  · have := Fin.val_ne_of_ne h
    omega

/-- Generators of neighbouring letters do not commute: their permutations do not. -/
theorem not_commute_σ {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    ¬Commute (σ i : BraidGroup n) (σ j) := by
  intro hc
  have e := congrArg (fun β => toPerm n β ⟨i.val, by omega⟩) hc.eq
  have hj : (⟨i.val + 1, by omega⟩ : Fin n) = ⟨j.val, by omega⟩ := Fin.ext h
  simp only [map_mul, Equiv.Perm.mul_apply] at e
  rw [toPerm_σ_apply_of_ne j _ (by simp; omega) (by simp; omega), toPerm_σ_apply_left, hj,
    toPerm_σ_apply_left, Fin.ext_iff] at e
  simp at e

/-- The predicate `HandleReduction.Far` is the condition for the commuting relators of
`Braid.BraidGroup`: two letters are far apart exactly when they are different and their generators
commute in the braid group. -/
theorem far_iff_commute {n : ℕ} {i j : Fin (n - 1)} :
    HandleReduction.Far i j ↔ i ≠ j ∧ Commute (σ i : BraidGroup n) (σ j) := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨hne, h⟩ => ?_⟩
  · rintro rfl
    exact absurd h (by simp [HandleReduction.Far])
  · exact h.elim σ_comm σ_comm'
  · by_contra hf
    rw [HandleReduction.Far, not_or] at hf
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hij | hij
    · exact not_commute_σ (by omega) h
    · exact not_commute_σ (by omega) h.symm

end Published.Links.FarGenerators
