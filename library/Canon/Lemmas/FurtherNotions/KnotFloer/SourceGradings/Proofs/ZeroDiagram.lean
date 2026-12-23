/-
The Heegaard diagram of a diagram's lower circles and another attaching family.
-/
import Canon.HeegaardFloer.AbsoluteGrading
import Canon.Lemmas.FloerTheory.GradingAgreement.Proofs.DualStep
import Canon.Lemmas.FloerTheory.GradingAgreement.Proofs.Realisation
import Canon.Lemmas.FloerAnalysis.CONT.Transport.Diagram
import Canon.Lemmas.Manifold3.DiagramTransport

/-!
# The diagram of the lower circles with another family

The lower circles of a diagram and an attaching family across them are the two systems of a
Heegaard diagram of some closed connected three-manifold, with the surface, the orientation, the
lower circles and the basepoint of the first diagram.  It is admissible when the pair is.

See more: Ozsváth and Szabó (2003) on the absolute grading, Section 2.

## Main results

* `FurtherNotions.KnotFloer.exists_admissible_sameLowerHalf`: the diagram.
-/

open Set Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KnotFloer

open HeegaardFloer FloerAnalysis FloerTheory.GradingAgreement

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

omit [CompactSpace Y] in
/-- **The diagram of the lower circles with an attaching family across them**: it keeps the lower
half of the diagram, its upper circles are those of the family, and it is admissible when the pair
of families is. -/
theorem exists_admissible_sameLowerHalf (D : AnalyticDiagram o)
    {c : Fin (D.genus + 1 - 1) → Circle → D.Surface} (hc : IsAttachingFamily c D.basepoint)
    (ht : IsTransversePair D.lower c)
    (ha : IsAdmissibleDiagram univ D.lower c {D.basepoint}) :
    ∃ (Y₀ : Type) (_ : TopologicalSpace Y₀) (_ : T2Space Y₀) (_ : CompactSpace Y₀)
      (_ : ConnectedSpace Y₀) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₀)
      (_ : IsManifold (𝓡 3) ∞ Y₀) (o₀ : Manifold.Orientation (𝓡 3) Y₀) (D₀ : AnalyticDiagram o₀)
      (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D₀.Surface),
      HasSameLowerHalf D D₀ e ∧
        range (fun i => range (e ∘ c i)) = range (range ∘ D₀.upper) ∧ D₀.IsAdmissible := by
  obtain ⟨hS, hl, -, -⟩ := isAttachingFamily_diagram D
  obtain ⟨Y₀, _, _, _, _, _, _, o₀, D₀, ⟨-, e, he, hlow, hup, hz⟩, -⟩ :=
    exists_realisation hS hl hc ht (Or.inl rfl)
  refine ⟨Y₀, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, o₀, D₀, e, ⟨fun x => by simpa using he x, hlow, hz⟩, hup, ?_⟩
  have hι := D₀.isDiagram.complexStructure
  have h := IsAdmissibleDiagram.image (hι.isEmbedding.comp e.toHomeomorph.isEmbedding) ha
  rw [IsAdmissibleDiagram, circleSet_comp, circleSet_comp, image_comp, image_comp, image_comp,
    image_comp, Diffeomorph.coe_toHomeomorph, ← Transport.circleSet_eq_image hlow,
    ← Transport.circleSet_eq_image hup, image_singleton, hz, image_singleton, image_univ,
    (show Function.Surjective e from e.surjective).range_eq, image_univ, hι.range_eq] at h
  rw [AnalyticDiagram.IsAdmissible, IsAdmissibleDiagram, circleSet_comp, circleSet_comp]
  exact h

end FurtherNotions.KnotFloer

end
