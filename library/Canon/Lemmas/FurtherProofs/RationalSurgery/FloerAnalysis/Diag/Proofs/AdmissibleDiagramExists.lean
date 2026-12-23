/-
Every closed oriented three-manifold has an admissible pointed diagram.
-/
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.ManifoldDiagramExists
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Heegaard.Stabilise

/-!
# Admissible pointed diagrams exist

A smooth Heegaard splitting, stabilised once, comes from a flow of positive genus, whose nice
diagram is an admissible singly pointed diagram with at least one circle of each kind.

## Main results

* `FloerAnalysis.Diag.exists_isDiagramOf_isAdmissible`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Diag

open _root_.FloerAnalysis _root_.FloerAnalysis.Diag
open Canon

/-- Every connected closed oriented manifold of the other part of the library has a flow of positive genus. -/
theorem exists_heegaardFlow_genus_pos (N : ClosedOrientedManifold 3) [ConnectedSpace N.carrier]
    (o : Manifold.Orientation (𝓡 3) N.carrier) :
    ∃ F : HeegaardFlow N, 0 < (F.zeros 1).card := by
  obtain ⟨g, H₁, H₂, h⟩ := Bridge.exists_isSmoothHeegaardSplitting o
  obtain ⟨K₁, K₂, hs⟩ := Bridge.exists_isStabilisation h
  obtain ⟨S, -, hS, -, -⟩ := Bridge.Stable.exists_node_of_isStabilisation h hs
  exact ⟨S.flow, by change 0 < S.genus; omega⟩

/-- **Admissible pointed diagrams exist.** A closed connected oriented smooth three-manifold has
a singly pointed diagram which is admissible and has data for nearly symmetric structures. -/
theorem exists_isDiagramOf_isAdmissible {M : Type*} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) :
    ∃ D : PointedDiagram,
      D.k = 1 ∧ D.IsAdmissible ∧ D.IsDiagramOf o ∧ Nonempty (AnalyticData D) := by
  obtain ⟨N, ⟨Φ⟩⟩ := Bridge.exists_closedOrientedManifold_diffeomorph o
  have : ConnectedSpace N.carrier :=
    Φ.toHomeomorph.symm.surjective.connectedSpace Φ.toHomeomorph.symm.continuous
  obtain ⟨F, hF⟩ := exists_heegaardFlow_genus_pos N (Manifold.Orientation.ofOther N.orientation)
  obtain ⟨D, hk, -, hD, hA⟩ := exists_isDiagramOf_of_flow o Φ F hF
  exact ⟨D, hk, hA, hD, nonempty_analyticData D⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.Diag

end
