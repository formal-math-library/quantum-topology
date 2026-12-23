/-
Closures of knot exteriors are connected.
-/
import Canon.Lemmas.Knot.ExteriorPathConnected
import Canon.Lemmas.Surface.TypeCompact
import Canon.Sutured.KnotClosure
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.Connected.Basic

/-!
# Closures are connected

The product over the auxiliary surface is connected and meets the sutured manifold in the annuli.
So a closure is connected if each component of the sutured manifold meets an annulus, as it does in
the exterior of a knot.

## Main results

* `InstantonKnot.connectedSpace_knotClosure_of_pathConnectedSpace`: closures of knot exteriors.
-/

open scoped Manifold ContDiff
open Set Sutured

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **Closures of knot exteriors are connected**, if the 3-manifold is. -/
theorem connectedSpace_knotClosure_of_pathConnectedSpace {Z : Type*} [TopologicalSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z] [T2Space Z]
    [PathConnectedSpace Z] {K : Knot.Link (𝓡 3) Z 1} {oZ : Manifold.Orientation (𝓡 3) Z}
    (G : KnotClosure K oZ) : ConnectedSpace G.Y := by
  obtain ⟨T, hj, -, -, hT, hn, -⟩ := G.isKnotExterior
  have : PathConnectedSpace K.complement := isPathConnected_iff_pathConnectedSpace.1
    (Knot.Tube.coe_complement_knot K ▸ T.isPathConnected_compl_range 0)
  have := T.pathConnectedSpace_exterior
  have h : ConnectedSpace ↥(range G.inclusion) := hT ▸ inferInstance
  have : ConnectedSpace G.M := hj.toHomeomorph.symm.surjective.connectedSpace
    hj.toHomeomorph.symm.continuous
  refine connectedSpace_of_nonempty_inter G.closure fun x =>
    ⟨G.sutures.collar ⟨0, hn ▸ Nat.two_pos⟩ (1, 0), ?_, mem_iUnion.2 ⟨_, mem_image_of_mem _ ?_⟩⟩
  · rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact mem_univ _
  · show (0 : ℝ) ∈ Icc (-1 : ℝ) 1
    norm_num

/-- Closures of the exteriors of knots of the 3-sphere are connected. -/
theorem connectedSpace_knotClosure
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (G : KnotClosure K) :
    ConnectedSpace G.Y :=
  have := isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere
    (Module.lt_rank_of_lt_finrank (by simp)) (0 : EuclideanSpace ℝ (Fin 4)) zero_le_one)
  connectedSpace_knotClosure_of_pathConnectedSpace G

end FurtherProofs.InstantonKnot

end
