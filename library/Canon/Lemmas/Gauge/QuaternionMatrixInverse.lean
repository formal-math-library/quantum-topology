/-
Matrices of `SU(2)` as unit quaternions.
-/
import Canon.Lemmas.Gauge.QuaternionMatrix

/-!
# From matrices back to quaternions

* `Quaternion.ofMatrixCLM`: a continuous linear left inverse of `Quaternion.toMatrix`.
* `Quaternion.toMatrix_ofMatrixCLM`: on `SU(2)` it is also a right inverse, and its values there
  have norm one.
-/

open Matrix
open scoped Quaternion Matrix.Norms.L2Operator

noncomputable section

namespace Quaternion

/-- The quaternion read off the first row of a complex `2 × 2` matrix. -/
def ofMatrixCLM : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap
    { toFun := fun U => ⟨(U 0 0).re, (U 0 0).im, (U 0 1).re, (U 0 1).im⟩
      map_add' := fun U W => by ext <;> simp <;> rfl
      map_smul' := fun c U => by ext <;> simp <;> rfl }

/-- The parts of the quaternion of a matrix. -/
theorem ofMatrixCLM_parts (U : Matrix (Fin 2) (Fin 2) ℂ) :
    (ofMatrixCLM U).re = (U 0 0).re ∧ (ofMatrixCLM U).imI = (U 0 0).im ∧
      (ofMatrixCLM U).imJ = (U 0 1).re ∧ (ofMatrixCLM U).imK = (U 0 1).im :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Reading the matrix of a quaternion gives the quaternion back. -/
@[simp] theorem ofMatrixCLM_toMatrix (q : ℍ[ℝ]) : ofMatrixCLM (toMatrix q) = q := by
  ext <;> simp [ofMatrixCLM_parts, toMatrix_apply]

/-- An element of `SU(2)` is the matrix of the quaternion of its first row. -/
theorem toMatrix_ofMatrixCLM {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ specialUnitaryGroup (Fin 2) ℂ) : toMatrix (ofMatrixCLM U) = U := by
  obtain ⟨hu, hd⟩ := mem_specialUnitaryGroup_iff.1 hU
  have h1 : U * adjugate U = 1 := by rw [mul_adjugate, hd, one_smul]
  have h2 : star U = adjugate U :=
    left_inv_eq_right_inv (mem_unitaryGroup_iff'.1 hu) h1
  have h00 := congrFun (congrFun h2 0) 0
  have h10 := congrFun (congrFun h2 1) 0
  simp only [adjugate_fin_two, star_apply, of_apply, cons_val_zero, cons_val_one] at h00 h10
  ext i j
  fin_cases i <;> fin_cases j
  · simp [ofMatrixCLM_parts, toMatrix_apply]
  · simp [ofMatrixCLM_parts, toMatrix_apply]
  · apply Complex.ext
    · have := congrArg Complex.re h10
      simp [ofMatrixCLM_parts, toMatrix_apply] at this ⊢
      linarith
    · have := congrArg Complex.im h10
      simp [ofMatrixCLM_parts, toMatrix_apply] at this ⊢
      linarith
  · apply Complex.ext
    · have := congrArg Complex.re h00
      simp [ofMatrixCLM_parts, toMatrix_apply] at this ⊢
      linarith
    · have := congrArg Complex.im h00
      simp [ofMatrixCLM_parts, toMatrix_apply] at this ⊢
      linarith

/-- The quaternion of an element of `SU(2)` has norm one. -/
theorem norm_ofMatrixCLM {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ specialUnitaryGroup (Fin 2) ℂ) : ‖ofMatrixCLM U‖ = 1 := by
  have h := det_toMatrix (ofMatrixCLM U)
  rw [toMatrix_ofMatrixCLM hU, (mem_specialUnitaryGroup_iff.1 hU).2] at h
  have h1 : normSq (ofMatrixCLM U) = 1 := by exact_mod_cast h.symm
  rw [Quaternion.normSq_eq_norm_mul_self] at h1
  nlinarith [norm_nonneg (ofMatrixCLM U)]

/-- The inverse of a non-zero quaternion goes to the inverse of its matrix. -/
theorem ringInverse_toMatrix {q : ℍ[ℝ]} (hq : q ≠ 0) :
    Ring.inverse (toMatrix q) = toMatrix q⁻¹ := by
  have h1 : toMatrix q * toMatrix q⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hq, map_one]
  have h2 : toMatrix q⁻¹ * toMatrix q = 1 := by rw [← map_mul, inv_mul_cancel₀ hq, map_one]
  exact Ring.inverse_unit ⟨toMatrix q, toMatrix q⁻¹, h1, h2⟩

end Quaternion

end
