/-
Existence of admissible diagrams of knots and three-manifolds, and the moves that connect them,
proved.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Diag.Proofs.AdmissibleDiagramExists
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Diag.Proofs.AdmissibleKnotExists
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Proofs.KnotConnected

/-!
# Moves connect pointed diagrams

Two admissible diagrams of a knot are placed at sides of the knot, which are joined by flows and
bends; a singly pointed diagram is a diagram of a small unknot.

## Main results

* `FloerAnalysis.moves_connect_pointed_diagrams_proved`.
-/

open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis

/-- Admissible doubly pointed diagrams of a null-homologous knot, and admissible singly pointed
diagrams of a three-manifold, exist and are joined by admissible moves.

Route: Ozsváth–Szabó, Knot invariants p. 16 cite standard Morse theory.  Its place is taken by
`MOV.eqvGen_isSideStep` (sides of a knot are joined by flows and bends), a diagram being placed
at a side, `MOV.hasJoinedSystems` (systems of one side are joined by handleslides and isotopies
off the basepoints) and `MOV.exists_isKnotPlaced_stabilisation` (a bend stabilises).  The
admissibility by winding of Holomorphic disks, Lemma 5.4, is
`Diag.exists_isKnotDiagramOf_isAdmissible` for existence and
`MOV.exists_isSmoothCircleIsotopy_admissible` between two moves.  Departures: a singly pointed
diagram is a diagram of a small unknot, so that case follows from the knot case
(`areJoinedByAdmissibleMoves_of_isDiagramOf`); the work is done in a small model
of the manifold (`MOV.exists_smallModel`). -/
theorem moves_connect_pointed_diagrams_proved {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ConnectedSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] (o : Manifold.Orientation (𝓡 3) Y) :
    (∀ K : Knot.Link (𝓡 3) Y 1, K.IsNullHomologous →
      (∃ (D : PointedDiagram) (z : Fin D.k → D.Surface),
        D.k = 1 ∧ D.IsKnotDiagramOf o z K ∧ D.IsAdmissible) ∧
      ∀ (D D' : PointedDiagram) (z : Fin D.k → D.Surface) (z' : Fin D'.k → D'.Surface),
        D.k = 1 → D'.k = 1 → D.IsKnotDiagramOf o z K → D'.IsKnotDiagramOf o z' K →
          D.IsAdmissible → D'.IsAdmissible →
            D.AreJoinedByAdmissibleMoves (Set.range z) D' (Set.range z')) ∧
    (∃ D : PointedDiagram, D.k = 1 ∧ D.IsDiagramOf o ∧ D.IsAdmissible) ∧
    ∀ D D' : PointedDiagram, D.k = 1 → D'.k = 1 → D.IsDiagramOf o → D'.IsDiagramOf o →
      D.IsAdmissible → D'.IsAdmissible → D.AreJoinedByAdmissibleMoves ∅ D' ∅ := by
  refine ⟨fun K hK => ⟨Diag.exists_isKnotDiagramOf_isAdmissible o K hK,
    fun D D' z z' hk hk' h h' hD hD' =>
      MOV.areJoined_of_isKnotDiagramOf o K hk hk' h h' hD hD'⟩, ?_,
    areJoinedByAdmissibleMoves_of_isDiagramOf o
      fun K _ D D' z z' hk hk' h h' hD hD' =>
      MOV.areJoined_of_isKnotDiagramOf o K hk hk' h h' hD hD'⟩
  obtain ⟨D, hk, hA, hd, -⟩ := Diag.exists_isDiagramOf_isAdmissible o
  exact ⟨D, hk, hd, hA⟩

end FurtherProofs.RationalSurgery.FloerAnalysis
