/-
The contraction of a Euclidean space onto its open unit ball preserves the orientation.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.Module.Determinant

/-!
# The contraction onto the unit ball preserves the orientation

## Main results

* `Published2.DiscEmbeddings.det_fderiv_univUnitBall_pos`: the Jacobian determinant of the
  diffeomorphism `x ↦ x / √(1 + ‖x‖²)` of a Euclidean space with its open unit ball is positive.
* `Published2.DiscEmbeddings.det_fderiv_univUnitBall_symm_pos`: so is that of its inverse.
-/

open Metric OpenPartialHomeomorph Set
open scoped ContDiff

namespace Published2.DiscEmbeddings

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem contDiffAt_univUnitBall_symm {w : E} (hw : w ∈ ball 0 1) :
    ContDiffAt ℝ ∞ (univUnitBall.symm : E → E) w :=
  contDiffOn_univUnitBall_symm.contDiffAt (isOpen_ball.mem_nhds hw)

theorem univUnitBall_mem_ball (p : E) : univUnitBall p ∈ ball (0 : E) 1 :=
  univUnitBall.map_source (mem_univ p)

/-- The determinants of the derivatives of the contraction and its inverse are inverse numbers. -/
theorem det_fderiv_symm_mul_det_fderiv (p : E) :
    LinearMap.det (fderiv ℝ (univUnitBall.symm : E → E) (univUnitBall p) : E →ₗ[ℝ] E) *
      LinearMap.det (fderiv ℝ (univUnitBall : E → E) p : E →ₗ[ℝ] E) = 1 := by
  have h1 := fderiv_comp p ((contDiffAt_univUnitBall_symm
    (univUnitBall_mem_ball p)).differentiableAt (by simp))
    ((contDiff_univUnitBall (n := 1)).differentiable one_ne_zero p)
  rw [show (univUnitBall.symm : E → E) ∘ univUnitBall = id from
    funext fun w => univUnitBall.left_inv (mem_univ w), fderiv_id] at h1
  rw [← LinearMap.det_comp, ← ContinuousLinearMap.toLinearMap_comp, ← h1]
  exact LinearMap.det_id

theorem fderiv_univUnitBall_zero :
    fderiv ℝ (univUnitBall : E → E) 0 = ContinuousLinearMap.id ℝ E := by
  have h1 : HasFDerivAt (fun x : E => (√(1 + ‖x‖ ^ 2))⁻¹)
      (fderiv ℝ (fun x : E => (√(1 + ‖x‖ ^ 2))⁻¹) 0) 0 :=
    ((((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun x => by positivity).inv
      fun x => by positivity).differentiable (n := ∞) (by simp) 0).hasFDerivAt
  refine ((h1.smul (hasFDerivAt_id (𝕜 := ℝ) (0 : E))).congr_fderiv ?_).fderiv
  ext v
  simp

/-- The contraction of a Euclidean space onto its open unit ball preserves the orientation. -/
theorem det_fderiv_univUnitBall_pos [FiniteDimensional ℝ E] (p : E) :
    0 < LinearMap.det (fderiv ℝ (univUnitBall : E → E) p : E →ₗ[ℝ] E) := by
  by_contra hle
  obtain ⟨w, hw⟩ := intermediate_value_univ p 0 (ContinuousLinearMap.continuous_det.comp
    ((contDiff_univUnitBall (E := E) (n := 1)).continuous_fderiv one_ne_zero))
    ⟨not_lt.1 hle, by
      change 0 ≤ LinearMap.det (fderiv ℝ (univUnitBall : E → E) 0 : E →ₗ[ℝ] E)
      rw [fderiv_univUnitBall_zero]
      exact LinearMap.det_id.ge.trans' zero_le_one⟩
  have h := det_fderiv_symm_mul_det_fderiv w
  rw [show LinearMap.det (fderiv ℝ (univUnitBall : E → E) w : E →ₗ[ℝ] E) = 0 from hw,
    mul_zero] at h
  exact zero_ne_one h

/-- The expansion of the open unit ball to the whole Euclidean space preserves the orientation. -/
theorem det_fderiv_univUnitBall_symm_pos [FiniteDimensional ℝ E] {w : E} (hw : w ∈ ball 0 1) :
    0 < LinearMap.det (fderiv ℝ (univUnitBall.symm : E → E) w : E →ₗ[ℝ] E) := by
  obtain ⟨p, rfl⟩ : ∃ p : E, univUnitBall p = w :=
    ⟨univUnitBall.symm w, univUnitBall.right_inv hw⟩
  have h := det_fderiv_symm_mul_det_fderiv p
  exact pos_of_mul_pos_left (h ▸ one_pos) (det_fderiv_univUnitBall_pos p).le

end Published2.DiscEmbeddings
