/-
Every null-homologous knot has an admissible doubly pointed diagram.
-/
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.PositiveGenusKnotFlow
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Diag.Proofs.KnotDiagramExists

/-!
# Admissible doubly pointed diagrams exist

Every null-homologous knot in a closed connected oriented three-manifold is carried by a flow of
positive genus, whose nice diagram is an admissible doubly pointed diagram of the knot.  In the
three-sphere the diagram comes with the data from which τ is read.

## Main results

* `FloerAnalysis.Diag.exists_isKnotDiagramOf_isAdmissible`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Diag

open _root_.FloerAnalysis _root_.FloerAnalysis.Diag
open Canon

/-- **Admissible doubly pointed diagrams exist.** A null-homologous knot in a closed connected
oriented three-manifold has a doubly pointed diagram, with at least one circle of each kind,
which is admissible. -/
theorem exists_isKnotDiagramOf_isAdmissible {M : Type*} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) (K : Knot.Link (𝓡 3) M 1)
    (hK : K.IsNullHomologous) :
    ∃ (D : PointedDiagram) (z : Fin D.k → D.Surface),
      D.k = 1 ∧ D.IsKnotDiagramOf o z K ∧ D.IsAdmissible := by
  obtain ⟨N, ⟨Φ⟩⟩ := Bridge.exists_closedOrientedManifold_diffeomorph o
  have : ConnectedSpace N.carrier :=
    Φ.toHomeomorph.symm.surjective.connectedSpace Φ.toHomeomorph.symm.continuous
  obtain ⟨F, hF, hg⟩ := exists_heegaardFlow_carriesKnot_genus_pos N
    ((K.mapDiffeo Φ.symm).isSmoothEmbedding_toCircle 0)
  obtain ⟨D, z, hk, -, hd, hA⟩ := exists_isKnotDiagramOf_of_carriesKnot o Φ K hK hF hg
  exact ⟨D, z, hk, hd, hA⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.Diag

end
