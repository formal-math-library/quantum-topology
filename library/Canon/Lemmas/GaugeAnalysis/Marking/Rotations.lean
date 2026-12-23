/-
The rotations of bifold bundles as a retract group.
-/
import Canon.InstantonFloer.Webs.BifoldConnection
import Canon.Lemmas.Gauge.CylinderDecay.RotationProjection
import Canon.Lemmas.Gauge.Patching.Cocycle
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The rotations of the fibre as a retract group

The rotations in which bifold bundles change frames are those of the fibre of `SO(3)` bundles, and
a neighbourhood of one retracts smoothly onto them.  So the patching of cocycles that tend with all
derivatives applies to bifold bundles.

## Main results

* `GaugeAnalysis.Marking.isRotation_iff_isRot`: the two notions of rotation agree.
* `GaugeAnalysis.Marking.exists_isRetractGroup_rotations`: the rotations form a retract group.
-/

open scoped RealInnerProductSpace ContDiff Topology Ring
open Set InstantonWeb Gauge.CylinderDecay

noncomputable section

namespace GaugeAnalysis.Marking

/-- The triple product of the images of the standard basis is the determinant. -/
theorem tripleProduct_eq_det (L : End3) : tripleProduct L = L.det := by
  rw [ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [tripleProduct, LinearMap.toMatrix_apply, PiLp.inner_apply, br_apply_apply,
    Fin.sum_univ_three]
  ring

/-- A rotation of the frames of a bifold bundle is a rotation of the fibre, and conversely. -/
theorem isRotation_iff_isRot {h : End3} : IsRotation h ↔ IsRot h := by
  refine ⟨fun ⟨hs, hd⟩ => ?_, fun hh => ⟨hh.star_mul_self, ?_⟩⟩
  · refine isRot_of_isometry (fun v w => ?_) (by rw [tripleProduct_eq_det, hd]; exact one_pos)
    rw [← ContinuousLinearMap.adjoint_inner_left h, ← ContinuousLinearMap.star_eq_adjoint,
      show star h (h v) = (star h * h) v from rfl, hs]
    rfl
  · rw [← tripleProduct_eq_det, tripleProduct, ← hh.map_br, hh.inner_map]
    simp [PiLp.inner_apply, br_apply_apply]

/-- A rotation is invertible, with the adjoint as its inverse. -/
theorem inverse_eq_star {h : End3} (hh : IsRotation h) : h⁻¹ʳ = star h := by
  have hr := isRotation_iff_isRot.1 hh
  exact Ring.inverse_unit ⟨h, star h, hr.self_mul_star, hr.star_mul_self⟩

/-- The rotations form a group of invertible elements onto which a neighbourhood of one retracts
smoothly. -/
theorem exists_isRetractGroup_rotations :
    ∃ (N : Set End3) (r : End3 → End3), GaugePatching.IsRetractGroup {h | IsRotation h} N r := by
  obtain ⟨η, hη, r, hr⟩ := exists_rot_projection
  refine ⟨Metric.ball 1 (η / 2), fun M => r M * star (r 1), ?_⟩
  have h1 : IsRot (1 : End3) := IsRot.id
  have hball : ∀ M ∈ Metric.ball (1 : End3) (η / 2), ‖M - 1‖ < η := fun M hM => by
    rw [mem_ball_iff_norm] at hM
    linarith
  obtain ⟨hr1, -, heq1⟩ := hr 1 1 h1 (by simpa using hη)
  refine
    { isUnit := fun a ha => ⟨⟨a, star a, (isRotation_iff_isRot.1 ha).self_mul_star,
        (isRotation_iff_isRot.1 ha).star_mul_self⟩, rfl⟩
      one_mem := isRotation_iff_isRot.2 h1
      mul_mem := fun a ha b hb =>
        isRotation_iff_isRot.2 ((isRotation_iff_isRot.1 ha).mul (isRotation_iff_isRot.1 hb))
      inverse_mem := fun a ha => by
        rw [inverse_eq_star ha]
        exact isRotation_iff_isRot.2 (isRotation_iff_isRot.1 ha).star_isRot
      isOpen := Metric.isOpen_ball
      one_mem_nhd := Metric.mem_ball_self (half_pos hη)
      contDiffOn := fun M hM =>
        ((hr 1 M h1 (hball M hM)).2.1.mul contDiffAt_const).contDiffWithinAt
      mapsTo := fun M hM => isRotation_iff_isRot.2
        ((hr 1 M h1 (hball M hM)).1.mul hr1.star_isRot)
      eq_self := fun a ha _ => ?_ }
  have h := heq1 a 1 (isRotation_iff_isRot.1 ha) h1
  rw [mul_one, mul_one] at h
  show r a * star (r 1) = a
  rw [h, mul_one, mul_assoc, hr1.self_mul_star, mul_one]

end GaugeAnalysis.Marking

end
