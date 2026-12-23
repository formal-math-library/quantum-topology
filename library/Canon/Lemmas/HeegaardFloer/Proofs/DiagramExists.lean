/-
Diagrams of positive genus that compute the Floer homology of rational homology spheres.
-/
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.AdmissibleDiagramExists
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.AnalyticDiagramExists
import Canon.Lemmas.HeegaardFloer.Proofs.RationalGrading

/-!
# Diagrams of positive genus

A closed connected oriented three-manifold has a stabilised splitting, so it has an admissible
diagram with analytic data of positive genus.  For a rational homology sphere it is admissible for
every flavour and every `Spin^c` structure.

## Main results

* `FloerAnalysis.exists_analyticDiagram_genus_pos`: admissible diagrams of positive genus.
* `FloerAnalysis.RationalGrading.exists_diagram`: on a rational homology sphere they are
  admissible for everything.
-/

open HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis

/-- A closed connected oriented three-manifold has an admissible diagram with analytic data of
positive genus. -/
theorem exists_analyticDiagram_genus_pos {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) :
    ∃ D : AnalyticDiagram o, 0 < D.genus ∧ D.IsAdmissible := by
  obtain ⟨N, ⟨Φ⟩⟩ := Bridge.exists_closedOrientedManifold_diffeomorph o
  have : ConnectedSpace N.carrier :=
    Φ.toHomeomorph.symm.surjective.connectedSpace Φ.toHomeomorph.symm.continuous
  obtain ⟨F, hF⟩ := Diag.exists_heegaardFlow_genus_pos N
    (Manifold.Orientation.ofOther N.orientation)
  obtain ⟨g, X, _, _, _, _, _, _, oX, C, H₁, H₂, a, b, w, hg, h, -, hA⟩ :=
    Diag.exists_smoothDiagram_admissible_of_flow o Φ F
  obtain ⟨D, hDg, hD, -⟩ := h.exists_analyticDiagram hA
  exact ⟨D, by omega, hD⟩

/-- A rational homology sphere has a diagram of positive genus admissible for every flavour and
every `Spin^c` structure. -/
theorem RationalGrading.exists_diagram {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ConnectedSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] (o : Manifold.Orientation (𝓡 3) Y)
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y) :
    ∃ D : AnalyticDiagram o, 0 < D.genus ∧ ∀ f s, D.IsAdmissibleFor f s := by
  obtain ⟨D, hg, -⟩ := exists_analyticDiagram_genus_pos o
  exact ⟨D, hg, fun f s => RationalGrading.isAdmissibleFor hY D f s⟩

end FloerAnalysis

end
