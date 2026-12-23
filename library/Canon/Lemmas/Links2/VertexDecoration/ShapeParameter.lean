/-
Matrices of determinant one and shape parameters in terms of vectors of the plane.
-/
import Canon.Hyperbolic.ShapeParameter
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Vectors of the plane, matrices of determinant one and shape parameters

A matrix of `SL(2, ℂ)` is determined up to sign by the images, up to sign, of two linearly
independent vectors.  The shape parameter of four lines of the plane is a quotient of determinants
of vectors on these lines.
-/

open Matrix
open scoped MatrixGroups

namespace Published2.VertexDecoration

/-- The matrix with the rows `A v` and `A w`. -/
theorem of_mul_transpose (A : Matrix (Fin 2) (Fin 2) ℂ) (v w : Fin 2 → ℂ) :
    of ![v, w] * Aᵀ = of ![A *ᵥ v, A *ᵥ w] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two] <;> ring

/-- Two matrices of determinant one that agree, up to sign, on two linearly independent vectors are
equal up to sign. -/
theorem eq_or_eq_neg_of_mulVec {A B : SL(2, ℂ)} {v w : Fin 2 → ℂ}
    (hv : A.1 *ᵥ v = B.1 *ᵥ v ∨ A.1 *ᵥ v = -(B.1 *ᵥ v))
    (hw : A.1 *ᵥ w = B.1 *ᵥ w ∨ A.1 *ᵥ w = -(B.1 *ᵥ w)) (h : (of ![v, w]).det ≠ 0) :
    A = B ∨ A = -B := by
  have hd (C : SL(2, ℂ)) :
      (of ![C.1 *ᵥ v, C.1 *ᵥ w]).det = (of ![v, w]).det := by
    rw [← of_mul_transpose, det_mul, det_transpose, C.2, mul_one]
  have hc (C : Matrix (Fin 2) (Fin 2) ℂ) (h1 : A.1 *ᵥ v = C *ᵥ v) (h2 : A.1 *ᵥ w = C *ᵥ w) :
      A.1 = C :=
    transpose_injective (((isUnit_iff_isUnit_det _).2 h.isUnit).mul_left_cancel
      ((of_mul_transpose A.1 v w).trans (by rw [h1, h2, ← of_mul_transpose])))
  have hn (h0 : (of ![A.1 *ᵥ v, A.1 *ᵥ w]).det = -(of ![B.1 *ᵥ v, B.1 *ᵥ w]).det) : False := by
    rw [hd, hd] at h0
    exact h (self_eq_neg.1 h0)
  rcases hv with hv | hv <;> rcases hw with hw | hw
  · exact Or.inl (Subtype.ext (hc B.1 hv hw))
  · exact (hn (by rw [hv, hw, det_fin_two, det_fin_two]; simp; ring)).elim
  · exact (hn (by rw [hv, hw, det_fin_two, det_fin_two]; simp; ring)).elim
  · exact Or.inr (Subtype.ext (hc (-B.1) (by rw [neg_mulVec, hv]) (by rw [neg_mulVec, hw])))

/-- A vector is a multiple of the homogeneous coordinates of the point of its line. -/
theorem exists_mul_homogeneousCoord (v : Fin 2 → ℂ) (h : v ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧
      v 0 = c * (Hyperbolic.homogeneousCoord
        ((OnePoint.equivProjectivization ℂ).symm (.mk ℂ v h))).1 ∧
      v 1 = c * (Hyperbolic.homogeneousCoord
        ((OnePoint.equivProjectivization ℂ).symm (.mk ℂ v h))).2 := by
  rw [OnePoint.equivProjectivization_symm_apply_mk]
  by_cases h1 : v 1 = 0
  · refine ⟨v 0, fun h0 => h (funext fun i => ?_), by simp [h1, Hyperbolic.homogeneousCoord],
      by simp [h1, Hyperbolic.homogeneousCoord]⟩
    fin_cases i <;> assumption
  · refine ⟨v 1, h1, ?_, ?_⟩ <;> simp [h1, Hyperbolic.homogeneousCoord]

/-- The shape parameter of four lines of the plane as a quotient of determinants. -/
theorem shapeParameter_eq_div (v : Fin 4 → Fin 2 → ℂ) (h : ∀ i, v i ≠ 0) :
    Hyperbolic.shapeParameter
        (fun i => (OnePoint.equivProjectivization ℂ).symm (.mk ℂ (v i) (h i))) =
      (of ![v 0, v 2]).det * (of ![v 1, v 3]).det /
        ((of ![v 0, v 3]).det * (of ![v 1, v 2]).det) := by
  choose c hc h0 h1 using fun i => exists_mul_homogeneousCoord (v i) (h i)
  have hd (i j : Fin 4) : (of ![v i, v j]).det = c i * c j * Hyperbolic.idealBracket
      ((OnePoint.equivProjectivization ℂ).symm (.mk ℂ (v i) (h i)))
      ((OnePoint.equivProjectivization ℂ).symm (.mk ℂ (v j) (h j))) := by
    rw [det_fin_two, Hyperbolic.idealBracket]
    simp only [of_apply, cons_val_zero, cons_val_one]
    rw [h0 i, h1 i, h0 j, h1 j]
    ring
  rw [hd, hd, hd, hd, Hyperbolic.shapeParameter, ← mul_div_mul_left _ _
    (mul_ne_zero (mul_ne_zero (hc 0) (hc 1)) (mul_ne_zero (hc 2) (hc 3)))]
  congr 1 <;> ring

end Published2.VertexDecoration
