/-
The identity of an embedded surface as a diffeomorphism of two diagrams on it.
-/
import Canon.Lemmas.FloerTheory.TriangleEdges.Proofs.OutputPair
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.StageVertex
import Canon.Lemmas.HeegaardFloer.Invariance.Proofs.StageSurface
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.MOV.Proofs.StagesOfDiagrams

/-!
# Two diagrams on one embedded surface

Two diagrams with analytic data that split the manifold into the same two parts have one embedded
surface, and its identity is an orientation preserving diffeomorphism of their Riemann surfaces.

## Main results

* `FurtherProofs.FloerNaturality.exists_marking`: the diffeomorphism.
-/

open Set Function HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {B D : AnalyticDiagram X.orientation}

/-- **The identity of the embedded surface** of two diagrams is a diffeomorphism. -/
theorem exists_marking (hd : 0 < B.genus + 1 - 1) (h₁ : D.lowerBody = B.lowerBody)
    (h₂ : D.upperBody = B.upperBody) :
    ∃ φ : B.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface,
      IsOrientationPreservingOn φ univ ∧ D.inclusion ∘ φ = B.inclusion := by
  have hB := B.isDiagram.complexStructure
  have hD := D.isDiagram.complexStructure
  have hr : range B.inclusion = range D.inclusion := by
    rw [hB.range_eq, hD.range_eq, h₁, h₂]
  let e : B.Surface ≃ₜ D.Surface := (hB.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr hr)).trans hD.isEmbedding.toHomeomorph.symm
  have hg : D.genus = B.genus := FloerTheory.TriangleEdges.genus_eq_of_homeomorph e
  have hd' : 0 < D.genus + 1 - 1 := by rwa [hg]
  have hside : MOV.IsSide (M := X.toClosed) (interior B.lowerBody) :=
    BP.isSide_interior_fst hB.isHeegaardSplitting hB.contMDiff hB.isEmbedding
      hB.injective_mfderiv hB.range_eq
  have hpB := FurtherProofs.DInvariant.FloerAnalysis.MOV.isPlaced_of_isComplexHeegaardDiagram
    (M := X.toClosed) (D := AnalyticBridge.pointed B hd) B.isDiagram
  have hpD := FurtherProofs.DInvariant.FloerAnalysis.MOV.isPlaced_of_isComplexHeegaardDiagram
    (M := X.toClosed) (D := AnalyticBridge.pointed D hd') D.isDiagram
  rw [h₁] at hpD
  obtain ⟨φ, hφ, he⟩ := MOV.exists_diffeomorph_of_isPlaced_isSide hside hpB hpD
  exact ⟨φ, hφ, funext he⟩

end FurtherProofs.FloerNaturality
