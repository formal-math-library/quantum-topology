/-
Vectors of the plane under matrices of determinant one.
-/
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Vectors of the plane under the special linear group

The group `SL(2, K)` acts transitively on the nonzero vectors of the plane over a field `K` and
preserves the determinant of two vectors.  These facts reduce a statement about horocycles, which
are given by vectors of the real plane, to the horocycle of the vector `(1, 0)`.
-/

namespace Published2.Penner

open Matrix
open scoped MatrixGroups

variable {K : Type*} [Field K]

/-- Every nonzero vector of the plane is the first column of a matrix of determinant `1`. -/
theorem exists_mulVec_one_zero_eq {v : Fin 2 → K} (hv : v ≠ 0) :
    ∃ g : SL(2, K), (g : Matrix (Fin 2) (Fin 2) K) *ᵥ ![1, 0] = v := by
  have h : IsCoprime (v 0) (v 1) := by
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := fun h1 => hv (funext fun i => by fin_cases i <;> assumption)
      exact ⟨0, (v 1)⁻¹, by field_simp; ring⟩
    · exact ⟨(v 0)⁻¹, 0, by field_simp; ring⟩
  obtain ⟨g, h0, h1⟩ := h.exists_SL2_col 0
  refine ⟨g, funext fun i => ?_⟩
  fin_cases i
  · simpa [mulVec_fin_two] using h0
  · simpa [mulVec_fin_two] using h1

/-- Three numbers are the determinants of the pairs of three vectors, the lambda lengths of the
sides of an ideal triangle, when the first is not zero. -/
theorem exists_det_eq {a : K} (ha : a ≠ 0) (b c : K) :
    ∃ u v w : Fin 2 → K, det (of ![u, v]) = a ∧ det (of ![u, w]) = b ∧ det (of ![v, w]) = c :=
  ⟨![1, 0], ![0, a], ![-(c / a), b], by simp [det_fin_two], by simp [det_fin_two], by
    rw [det_fin_two]
    simp [mul_div_cancel₀ _ ha]⟩

/-- A matrix of determinant `1` is onto. -/
theorem exists_mulVec_eq (g : SL(2, K)) (w : Fin 2 → K) :
    ∃ u, (g : Matrix (Fin 2) (Fin 2) K) *ᵥ u = w :=
  ⟨adjugate (g : Matrix (Fin 2) (Fin 2) K) *ᵥ w, by
    rw [mulVec_mulVec, mul_adjugate, g.det_coe, one_smul, one_mulVec]⟩

/-- A matrix of determinant `1` preserves the determinant of two vectors. -/
theorem det_mulVec_mulVec (g : SL(2, K)) (v w : Fin 2 → K) :
    det (of ![(g : Matrix (Fin 2) (Fin 2) K) *ᵥ v, (g : Matrix (Fin 2) (Fin 2) K) *ᵥ w]) =
      det (of ![v, w]) := by
  have h := g.det_coe
  rw [det_fin_two] at h
  rw [det_fin_two, det_fin_two, mulVec_fin_two, mulVec_fin_two]
  simp only [of_apply, cons_val_zero, cons_val_one]
  linear_combination (v 0 * w 1 - v 1 * w 0) * h

end Published2.Penner
