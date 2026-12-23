import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Skein.CubeChart
import Canon.Manifold.Orientation.Euclidean
import Canon.RibbonGraph.SpaceOrientation

/-!
# Space as a chart of Euclidean 3-space and of the 3-sphere

Ribbon diagrams are drawn in `ℝ × ℝ × ℝ`, with the standard orientation
`RibbonGraphB.spaceOrientation`.  This file compares it with the standard orientations of
Euclidean 3-space and of the 3-sphere.

* `FurtherProofs.DInvariant.RibbonGraphB.preserves_ofCoords3`: the identification
  `FurtherProofs.DInvariant.Skein.ofCoords3` of `ℝ × ℝ × ℝ` with `EuclideanSpace ℝ (Fin 3)`
  preserves orientation. -/

open scoped Manifold ContDiff

open Module Metric

noncomputable section

namespace FurtherProofs.DInvariant.RibbonGraphB

open _root_.RibbonGraphB

open FurtherProofs.DInvariant.Skein (ofCoords3 ofCoords3_apply)

/-- The identification of `ℝ × ℝ × ℝ` with Euclidean 3-space carries the standard orientation
of space to the standard orientation of Euclidean 3-space. -/
theorem preserves_ofCoords3 :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).Preserves
      (Manifold.Orientation.euclidean 3) ofCoords3 := by
  intro x
  have hfun : (fun i => mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ofCoords3 x
      ((Basis.ofEquivFun spaceCoord) i)) =
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis := by
    funext i
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv, Basis.coe_ofEquivFun]
    show ofCoords3 (spaceCoord.symm _) = _
    rw [ofCoords3_apply]
    ext j
    fin_cases i <;> fin_cases j <;> simp [spaceCoord]
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3) finrank_space
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)) (Basis.ofEquivFun spaceCoord)
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis rfl
    (Basis.orientation_reindex _ _).symm ?_
  refine lt_of_lt_of_eq one_pos ?_
  exact ((Basis.det_self (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis).symm.trans
    (congrArg (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det hfun.symm))

end FurtherProofs.DInvariant.RibbonGraphB
