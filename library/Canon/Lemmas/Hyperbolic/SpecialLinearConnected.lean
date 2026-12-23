/-
The group SL(2, ℂ) is connected.
-/
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Instances.Matrix

/-!
# The group `SL(2, ℂ)` is connected

Every matrix of `SL(2, ℂ)` is an upper triangular matrix or a product of two upper triangular
matrices and a lower triangular one, and each triangular matrix is joined to the identity by a
continuous family of matrices.

* `Hyperbolic.preconnectedSpace_specialLinearGroup`: the group `SL(2, ℂ)` is connected.
-/

open Matrix Complex

namespace Hyperbolic

/-- A matrix of `SL(2, ℂ)` that is joined to the identity by a continuous family of matrices
parametrised by the complex numbers lies in the connected component of the identity. -/
theorem mem_connectedComponent_one_of_continuous {f : ℂ → SpecialLinearGroup (Fin 2) ℂ}
    (hf : Continuous f) (h0 : f 0 = 1) (x : ℂ) :
    f x ∈ connectedComponent (1 : SpecialLinearGroup (Fin 2) ℂ) :=
  (isPreconnected_range hf).subset_connectedComponent ⟨0, h0⟩ ⟨x, rfl⟩

/-- The upper triangular matrix with diagonal entries `exp z`, `exp (-z)` and upper right entry
`x`, as a matrix of `SL(2, ℂ)`. -/
noncomputable def upperTriangularSL (z x : ℂ) : SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![exp z, x; 0, exp (-z)], by
    rw [Matrix.det_fin_two_of, mul_zero, sub_zero, ← Complex.exp_add, add_neg_cancel,
      Complex.exp_zero]⟩

/-- The lower triangular matrix with diagonal entries `1` and lower left entry `x`. -/
def lowerTriangularSL (x : ℂ) : SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![1, 0; x, 1], by simp [Matrix.det_fin_two_of]⟩

/-- The upper triangular matrices depend continuously on their entries. -/
theorem continuous_upperTriangularSL : Continuous fun p : ℂ × ℂ => upperTriangularSL p.1 p.2 := by
  refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

/-- The lower triangular matrices depend continuously on their entry. -/
theorem continuous_lowerTriangularSL : Continuous lowerTriangularSL := by
  refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

/-- The group `SL(2, ℂ)` is connected: every matrix is a product of triangular matrices, each of
which is joined to the identity by a continuous family. -/
theorem preconnectedSpace_specialLinearGroup :
    PreconnectedSpace (SpecialLinearGroup (Fin 2) ℂ) := by
  have hU : ∀ z x : ℂ, upperTriangularSL z x ∈ Subgroup.connectedComponentOfOne
      (SpecialLinearGroup (Fin 2) ℂ) := fun z x => by
    have h : upperTriangularSL (1 * z) (1 * x) ∈
        connectedComponent (1 : SpecialLinearGroup (Fin 2) ℂ) :=
      mem_connectedComponent_one_of_continuous
        (f := fun t : ℂ => upperTriangularSL (t * z) (t * x))
        (continuous_upperTriangularSL.comp ((continuous_id.mul continuous_const).prodMk
          (continuous_id.mul continuous_const))) (by
          ext i j
          fin_cases i <;> fin_cases j <;> simp [upperTriangularSL]) 1
    rwa [one_mul, one_mul] at h
  have hL : ∀ x : ℂ, lowerTriangularSL x ∈ Subgroup.connectedComponentOfOne
      (SpecialLinearGroup (Fin 2) ℂ) := fun x =>
    mem_connectedComponent_one_of_continuous continuous_lowerTriangularSL (by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [lowerTriangularSL]) x
  have hall : ∀ A : SpecialLinearGroup (Fin 2) ℂ,
      A ∈ Subgroup.connectedComponentOfOne (SpecialLinearGroup (Fin 2) ℂ) := by
    intro A
    have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
      have := A.det_coe
      rwa [Matrix.det_fin_two] at this
    by_cases hc : A 1 0 = 0
    · -- upper triangular
      have ha : A 0 0 ≠ 0 := by
        intro h
        rw [h, hc] at hdet
        simp at hdet
      have hA : A = upperTriangularSL (Complex.log (A 0 0)) (A 0 1) := by
        ext i j
        fin_cases i <;> fin_cases j
        · simp [upperTriangularSL, Complex.exp_log ha]
        · simp [upperTriangularSL]
        · simp [upperTriangularSL, hc]
        · simp only [upperTriangularSL, Complex.exp_neg, Complex.exp_log ha]
          rw [hc, mul_zero, sub_zero] at hdet
          simp
          exact eq_inv_of_mul_eq_one_right hdet
      rw [hA]
      exact hU _ _
    · have hA : A = upperTriangularSL 0 ((A 0 0 - 1) / A 1 0) * lowerTriangularSL (A 1 0) *
          upperTriangularSL 0 ((A 1 1 - 1) / A 1 0) := by
        apply Subtype.ext
        rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul]
        show (A : Matrix (Fin 2) (Fin 2) ℂ) = !![exp 0, (A 0 0 - 1) / A 1 0; 0, exp (-0)] *
          !![1, 0; A 1 0, 1] * !![exp 0, (A 1 1 - 1) / A 1 0; 0, exp (-0)]
        rw [Matrix.mul_fin_two, Matrix.mul_fin_two, neg_zero, Complex.exp_zero]
        ext i j
        fin_cases i <;> fin_cases j
        · show A 0 0 = (1 * 1 + (A 0 0 - 1) / A 1 0 * A 1 0) * 1 +
            (1 * 0 + (A 0 0 - 1) / A 1 0 * 1) * 0
          field_simp
          ring
        · show A 0 1 = (1 * 1 + (A 0 0 - 1) / A 1 0 * A 1 0) * ((A 1 1 - 1) / A 1 0) +
            (1 * 0 + (A 0 0 - 1) / A 1 0 * 1) * 1
          field_simp
          linear_combination -hdet
        · show A 1 0 = (0 * 1 + 1 * A 1 0) * 1 + (0 * 0 + 1 * 1) * 0
          ring
        · show A 1 1 = (0 * 1 + 1 * A 1 0) * ((A 1 1 - 1) / A 1 0) + (0 * 0 + 1 * 1) * 1
          field_simp
          ring
      rw [hA]
      exact mul_mem (mul_mem (hU _ _) (hL _)) (hU _ _)
  refine ⟨?_⟩
  have h : connectedComponent (1 : SpecialLinearGroup (Fin 2) ℂ) = Set.univ :=
    Set.eq_univ_of_forall hall
  rw [← h]
  exact isPreconnected_connectedComponent

end Hyperbolic
