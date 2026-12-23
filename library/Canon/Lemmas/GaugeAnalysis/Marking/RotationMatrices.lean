import Canon.InstantonFloer.Webs.BifoldConnection
import Canon.Lemmas.Gauge.CylinderDecay.BracketMap
import Canon.Lemmas.Gauge.CylinderDecay.SurjectiveFrames

/-!
# Rotations of frames are rotations of the fibre

* `GaugeAnalysis.Marking.tripleProduct_eq_det`: the triple product of the images of the standard basis
  is the determinant.
* `GaugeAnalysis.Marking.isRotation_iff_isRot`: a rotation of the frames of a bifold bundle is a
  rotation of the fibre, and conversely.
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

end GaugeAnalysis.Marking

end
