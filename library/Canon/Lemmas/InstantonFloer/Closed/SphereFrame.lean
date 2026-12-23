/-
The quaternion frame of the three-sphere as a model.
-/
import Canon.InstantonFloer.Closed.Connection
import Canon.Lemmas.Manifold.QuaternionFrameSmooth

/-!
# The quaternion frame of the three-sphere as a model
-/

open scoped Manifold ContDiff
open Set Metric Module

noncomputable section

namespace InstantonFloer.Closed

/-- The quaternion frame of the three-sphere. -/
def sphereModel : OrientedFrame (Manifold.sphereOrientation 3) where
  toFun i p := Manifold.quatFrame p (EuclideanSpace.single i (1 : ℝ))
  isFrame := Manifold.isLocalFrameOn_quatFrame
  positive p := by
    rw [← Manifold.quatFrame_orientation p]
    have hbe : ((Manifold.isLocalFrameOn_quatFrame.toBasisAt (mem_univ p)).reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)) =
        ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).map (Manifold.quatFrame p) := by
      refine DFunLike.ext _ _ fun i => ?_
      simp [IsLocalFrameOn.toBasisAt_coe]
    rw [hbe, Basis.orientation_map, Basis.orientation_reindex]
    rfl

end InstantonFloer.Closed
