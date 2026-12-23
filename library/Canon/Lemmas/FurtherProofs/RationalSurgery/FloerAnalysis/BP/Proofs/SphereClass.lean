/-
The class of arc placed diagrams for a knot in the three-sphere.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.BP.Proofs.SphereInduction
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Proofs.KnotConnected

/-!
# Arc placed diagrams as the class of a knot

The knot is carried into a small model of the three-sphere.  The arc placed diagrams of the image
contain the diagrams of the knot, and with one basepoint they are placed at knot sides, which are
joined by moves and bends.

## Main results

* `FloerAnalysis.BP.exists_isClassOfKnot`.
-/

open Set Relation
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.BP

open _root_.FloerAnalysis _root_.FloerAnalysis.BP
open Canon MOV

/-- Every diagram of a knot is arc placed. -/
def DiagramsArcPlaced : Prop :=
  ∀ (M : Canon.ClosedOrientedManifold 3) [ConnectedSpace M.carrier]
    (L : Knot.Link (𝓡 3) M.carrier 1)
    (D : PointedDiagram) (z : Fin D.k → D.Surface),
      D.IsKnotDiagramOf (Manifold.Orientation.ofOther M.orientation) z L →
        ∃ U e, IsArcPlaced D (range z) (L.toCircle 0) U e

/-- An arc placed diagram with one basepoint is placed at a knot side. -/
def ArcPlacedKnotSides : Prop :=
  ∀ (M : Canon.ClosedOrientedManifold 3) [ConnectedSpace M.carrier]
    (L : Knot.Link (𝓡 3) M.carrier 1)
    (D : PointedDiagram) (z : Set D.Surface) (U : Set M.carrier) (e : D.Surface → M.carrier),
      IsArcPlaced D z (L.toCircle 0) U e → D.k = 1 →
        ∃ V e', IsKnotSide (L.toCircle 0) V ∧ IsKnotPlaced D z (L.toCircle 0) V e'

/-- The arc placed diagrams of a knot in a small model of the three-sphere are a class of the
knot, once knot diagrams are arc placed and arc placed diagrams with one basepoint are at knot
sides. -/
theorem exists_isClassOfKnot (hentry : DiagramsArcPlaced) (hside : ArcPlacedKnotSides)
    (K : Knot.Link (𝓡 3) ThreeSphere 1) :
    ∃ (M : Canon.ClosedOrientedManifold 3) (L : Knot.Link (𝓡 3) M.carrier 1),
      SimplyConnectedSpace M.carrier ∧
      IsClassOfKnot (fun D z => ∃ U e, IsArcPlaced D z (L.toCircle 0) U e) K := by
  have : SimplyConnectedSpace ThreeSphere :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨M, Φ, hΦ⟩ := exists_smallModel (Manifold.sphereOrientation 3)
  have : SimplyConnectedSpace M.carrier :=
    Φ.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
  let L : Knot.Link (𝓡 3) M.carrier 1 := K.map Φ Φ.contMDiff Φ.injective fun x =>
    ((Φ.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).injective
  refine ⟨M, L, inferInstance, ⟨fun D z h => hentry M L D z (h.map_diffeomorph Φ hΦ fun t => rfl),
    fun D z ⟨U, e, h⟩ hR hk D' z' hk' h' hD' => ?_⟩⟩
  obtain ⟨V, f, hV, hf⟩ := hside M L D _ U e h hk
  obtain ⟨U', e', hp⟩ := hentry M L D' z' (h'.map_diffeomorph Φ hΦ fun t => rfl)
  obtain ⟨V', f', hV', hf'⟩ := hside M L D' _ U' e' hp hk'
  exact moves_of_areJoined (areJoined_of_isKnotPlaced_sides L hV hf hV' hf' hR.isAdmissible hD')

end FurtherProofs.RationalSurgery.FloerAnalysis.BP

end
