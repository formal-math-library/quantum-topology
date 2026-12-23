/-
Admissible diagrams of a knot are joined by admissible moves.
-/
import Canon.Bridge.Proofs.Heegaard.SmallModel
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotJoined
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotSide.Bend
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.SideClass
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.SmallUnknotSingly
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Proofs.BendStabilises
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Proofs.KnotDiagramSide
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Proofs.NodeSystems
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Proofs.PlacedExists

/-!
# Diagrams of a knot are connected

A diagram of a knot in a closed oriented manifold of any universe is a diagram of the image knot
in a small model.  There it is placed at a side of the knot, and any two sides are joined by
moves and bends.

## Main results

* `FloerAnalysis.MOV.exists_smallModel`.
* `FloerAnalysis.MOV.areJoined_of_isKnotPlaced_sides`.
* `FloerAnalysis.MOV.areJoined_of_isKnotDiagramOf`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MOV

open _root_.FloerAnalysis _root_.FloerAnalysis.MOV
open Canon

universe u

/-- A closed oriented manifold has a model in the lowest universe with the same orientation. -/
theorem exists_smallModel {Y : Type u} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (o : Manifold.Orientation (𝓡 3) Y) :
    ∃ (M : Canon.ClosedOrientedManifold 3) (Φ : Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M.carrier),
      o.Preserves (Manifold.Orientation.ofOther M.orientation) Φ := by
  obtain ⟨N, ⟨Ψ⟩⟩ := Bridge.exists_closedOrientedManifold_diffeomorph o
  obtain ⟨o', ho', -⟩ := Manifold.Orientation.existsUnique_preserves_of_isLocalDiffeomorph
    (n := ∞) (by simp) o Ψ.symm.isLocalDiffeomorph Ψ.symm.surjective
    fun x y hxy => ⟨id, Ψ.symm.injective hxy, Filter.Eventually.of_forall fun _ => rfl,
      mdifferentiableAt_id, o.preservesAt_id x⟩
  exact ⟨⟨N.carrier, o'.toOther⟩, Ψ.symm, ho'⟩

/-- Admissible diagrams placed at sides of a knot in a connected manifold are joined by admissible
moves. -/
theorem areJoined_of_isKnotPlaced_sides {M : Canon.ClosedOrientedManifold 3}
    [ConnectedSpace M.carrier] (L : Knot.Link (𝓡 3) M.carrier 1) {D D' : PointedDiagram}
    {z : Set D.Surface} {z' : Set D'.Surface} {U U' : Set M.carrier}
    {e : D.Surface → M.carrier} {e' : D'.Surface → M.carrier}
    (hU : IsKnotSide (L.toCircle 0) U) (he : IsKnotPlaced D z (L.toCircle 0) U e)
    (hU' : IsKnotSide (L.toCircle 0) U') (he' : IsKnotPlaced D' z' (L.toCircle 0) U' e')
    (hD : D.IsAdmissible) (hD' : D'.IsAdmissible) : D.AreJoinedByAdmissibleMoves z D' z' := by
  have hL : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (L.toCircle 0) :=
    L.isSmoothEmbedding_toCircle 0
  exact areJoined_of_isKnotSide hasJoinedSystems hL.isEmbedding (fun hU hb => hU.of_isBendOff hL hb)
    (fun hU hb => exists_isKnotPlaced_stabilisation hL.isEmbedding hU hb)
    (fun hU hb => exists_isKnotPlaced_of_isBendOff hL.isEmbedding hU (hU.of_isBendOff hL hb) hb)
    (eqvGen_isSideStep hL ⟨U, hU⟩ ⟨U', hU'⟩) he he' hD hD'

/-- Admissible diagrams of a knot in a connected closed oriented manifold are joined by admissible
moves. -/
theorem areJoined_of_isKnotDiagramOf {Y : Type u} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ConnectedSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (o : Manifold.Orientation (𝓡 3) Y) (K : Knot.Link (𝓡 3) Y 1) {D D' : PointedDiagram}
    {z : Fin D.k → D.Surface} {z' : Fin D'.k → D'.Surface} (hk : D.k = 1) (hk' : D'.k = 1)
    (h : D.IsKnotDiagramOf o z K) (h' : D'.IsKnotDiagramOf o z' K) (hD : D.IsAdmissible)
    (hD' : D'.IsAdmissible) : D.AreJoinedByAdmissibleMoves (range z) D' (range z') := by
  obtain ⟨M, Φ, hΦ⟩ := exists_smallModel o
  have : ConnectedSpace M.carrier := Φ.surjective.connectedSpace Φ.continuous
  let L : Knot.Link (𝓡 3) M.carrier 1 := K.map Φ Φ.contMDiff Φ.injective fun x =>
    ((Φ.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).injective
  obtain ⟨U, e, hU, he⟩ :=
    exists_isKnotSide_isKnotPlaced L D z hk (h.map_diffeomorph Φ hΦ fun t => rfl)
  obtain ⟨U', e', hU', he'⟩ :=
    exists_isKnotSide_isKnotPlaced L D' z' hk' (h'.map_diffeomorph Φ hΦ fun t => rfl)
  exact areJoined_of_isKnotPlaced_sides L hU he hU' he' hD hD'

end FurtherProofs.RationalSurgery.FloerAnalysis.MOV

end
