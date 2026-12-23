/-
Diagrams admissible for a Spin^c structure in every flavour.
-/
import Canon.Lemmas.FloerAnalysis.BP.Proofs.ArcPlacedOfKnotDiagram
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.AdmissibleDiagramExists
import Canon.Lemmas.FloerAnalysis.Diagram.AnalyticAdmissible
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.MOV.Proofs.KnotConnected
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StageAnalytic
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StagesOfDiagrams
import Canon.Lemmas.HeegaardFloer.DiagramTransport
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# Strongly admissible diagrams exist

An admissible diagram of a closed connected oriented three-manifold is a stage at a side of its
model.  Winding makes the stage strongly admissible for a given `Spin^c` structure while it stays
admissible (Ozsváth and Szabó, Lemma 5.4), and there is an analytic diagram over it.

## Main results

* `FloerAnalysis.exists_analyticDiagram_isAdmissibleFor`: for every structure a diagram admissible
  for it in every flavour.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis

/-- **Diagrams admissible for a given structure exist** in every flavour. -/
theorem exists_analyticDiagram_isAdmissibleFor {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ConnectedSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] (o : Manifold.Orientation (𝓡 3) Y)
    (s : Manifold.VectorFieldClass (𝓡 3) Y) :
    ∃ D : AnalyticDiagram o, ∀ f, D.IsAdmissibleFor f s := by
  obtain ⟨M, Φ, hΦ⟩ := FurtherProofs.DInvariant.FloerAnalysis.MOV.exists_smallModel o
  have : ConnectedSpace M.carrier :=
    Φ.toHomeomorph.surjective.connectedSpace Φ.toHomeomorph.continuous
  obtain ⟨t, ht⟩ := exists_isCarriedBy Φ s
  obtain ⟨D₀, hk, -, ⟨H₁, H₂, ι, hD₀⟩, -⟩ :=
    Diag.exists_isDiagramOf_isAdmissible (Manifold.Orientation.ofOther M.orientation)
  have hc := hD₀.complexStructure
  obtain ⟨B, hB, -, -⟩ :=
    (MOV.Stage.hasPartners_isStronglyAdmissibleFor (Manifold.Orientation.ofOther M.orientation)
      t).exists_isotopic (MOV.Stage.ofDiagram hk hD₀)
      (BP.isSide_interior_fst hc.isHeegaardSplitting hc.contMDiff hc.isEmbedding
        hc.injective_mfderiv hc.range_eq)
  obtain ⟨D, -, hD, hs⟩ := MOV.Stage.exists_analyticDiagram_stronglyAdmissible hB
  refine ⟨pushforwardDiagram D Φ.symm hΦ.diffeomorph_symm, fun f =>
    isAdmissibleFor_pushforwardDiagram ⟨fun _ => hs,
      fun _ => AnalyticAdmissible.isWeaklyAdmissible_of_isAdmissible hD t⟩ Φ.symm
      hΦ.diffeomorph_symm ht.symm⟩

end FloerAnalysis

end
