/-
Lemmas only: arc placed diagrams as reference diagrams of a knot.
-/
import Canon.Lemmas.FloerAnalysis.BP.Proofs.ArcPlacedKnotSides
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotConnected
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.TubeGrading
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.Proofs.KnotDiagrams

/-!
# Arc placed diagrams as references

A diagram with one pair of basepoints that is placed at a knot, with arcs of the knot off the
circles, is joined by moves to all diagrams of the knot.

## Main results

* `FurtherNotions.LinkKnotFloer.isReference_of_isArcPlaced`.
-/

open Set FloerAnalysis FloerAnalysis.BP
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.LinkKnotFloer

/-- **An arc placed diagram** that is filtered is a reference diagram of the knot. -/
theorem isReference_of_isArcPlaced {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y]
    [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1}
    {E : PointedDiagram} {p : E.Surface} {V : Set Y} {e : E.Surface → Y}
    (hE : IsArcPlaced (M := ⟨Y, o.toOther⟩) E {p} (K.toCircle 0) V e) (hk : E.k = 1)
    (hF : IsFiltered ⟨E, {p}⟩) : IsReference o K E p := by
  refine ⟨hF, fun D z hkD hK hD => ?_⟩
  let M : Canon.ClosedOrientedManifold 3 := ⟨Y, o.toOther⟩
  have : ConnectedSpace M.carrier := ‹ConnectedSpace Y›
  obtain ⟨U, u, hU, hu⟩ := arcPlacedKnotSides M K E {p} V e hE hk
  obtain ⟨U', u', hU', hu'⟩ := MOV.exists_isKnotSide_isKnotPlaced (M := M) K D (fun _ => z) hkD
    hK
  have : Nonempty (Fin D.k) := ⟨⟨0, by omega⟩⟩
  rw [range_const] at hu'
  exact MOV.areJoined_of_isKnotPlaced_sides (M := M) K hU hu hU' hu' hF.1 hD

end FurtherNotions.LinkKnotFloer

end
