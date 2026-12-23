/-
Areas spanned by vectors of the plane, and frames of the plane.
-/
import Canon.Lemmas.GarsideBaxter.Anosov.CircleOrder
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Fuchsian.FrameDirection

/-!
# Areas in the plane

The area spanned by two vectors of the plane vanishes when they are proportional.  Two vectors that
span the area `1` are the columns of a matrix of `SL₂(ℝ)`, in whose frame every other matrix has
areas as its entries.

## Main statements

* `GarsideBaxter.HigherTeichmuller.exists_eq_smul_of_crossValue_eq_zero`
* `GarsideBaxter.HigherTeichmuller.ofColumns_conj`
-/

open Matrix
open scoped MatrixGroups

namespace GarsideBaxter.HigherTeichmuller

open Anosov

variable {v w : Fin 2 → ℝ}

/-- A non-zero vector as a pair of numbers. -/
theorem pair_ne_zero (hv : v ≠ 0) : (v 0, v 1) ≠ 0 := fun h => hv <| funext fun i => by
  fin_cases i
  exacts [congrArg Prod.fst h, congrArg Prod.snd h]

/-- Two vectors span opposite areas in the two orders. -/
theorem crossValue_swap (v w : Fin 2 → ℝ) : crossValue w v = -crossValue v w := by
  simp only [crossValue]
  ring

/-- Every non-zero vector spans the area `1` with another one. -/
theorem exists_crossValue_eq_one (hv : v ≠ 0) : ∃ w, crossValue v w = 1 := by
  have h := (sq_add_sq_pos hv).ne'
  refine ⟨![-v 1 / (v 0 ^ 2 + v 1 ^ 2), v 0 / (v 0 ^ 2 + v 1 ^ 2)], ?_⟩
  simp [crossValue]
  field_simp
  ring

/-- Vectors that span no area are proportional. -/
theorem exists_eq_smul_of_crossValue_eq_zero (hv : v ≠ 0) (h : crossValue v w = 0) :
    ∃ c : ℝ, w = c • v := by
  refine ⟨(v 0 * w 0 + v 1 * w 1) / (v 0 ^ 2 + v 1 ^ 2), funext fun i => ?_⟩
  simp only [crossValue] at h
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (sq_add_sq_pos hv).ne']
  fin_cases i
  · simp
    linear_combination -v 1 * h
  · simp
    linear_combination v 0 * h

/-- The matrix with given columns. -/
def ofColumns (v w : Fin 2 → ℝ) (h : crossValue v w = 1) : SL(2, ℝ) :=
  ⟨!![v 0, w 0; v 1, w 1], by rw [Matrix.det_fin_two_of, ← h, crossValue]; ring⟩

/-- A matrix in the frame of two vectors, by areas. -/
theorem ofColumns_conj (M : SL(2, ℝ)) (h : crossValue v w = 1) :
    (((ofColumns v w h)⁻¹ * M * ofColumns v w h : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![crossValue ((M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) w,
          crossValue ((M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w) w;
        crossValue v ((M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v),
          crossValue v ((M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w)] := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv, ofColumns, Matrix.adjugate_fin_two_of]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, vecMul, dotProduct, crossValue, mulVec] <;> ring

end GarsideBaxter.HigherTeichmuller
