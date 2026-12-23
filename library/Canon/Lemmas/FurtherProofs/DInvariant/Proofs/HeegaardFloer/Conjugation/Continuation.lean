import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram
import Mathlib.Tactic.Have
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Conjugation carries continuation moves to continuation moves

When the data of nearly symmetric structures of a conjugate diagram are the images of those of
the diagram, the conjugate of a regular family over the strip in an open set about the complex
structure is one of the same kind, between the conjugate paths, with the same counts.  So at such
conjugates the map of a continuation move is carried by `η` to the map of a continuation move.
-/

open Set

open scoped Manifold ContDiff

open HeegaardFloer

noncomputable section

namespace FurtherProofs.DInvariant.HeegaardFloer

namespace IsConjugateDiagram

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {D D' : AnalyticDiagram o}

/-- The circles of a diagram are closed and those of one family are disjoint. -/
theorem isClosed_and_disjoint (D : AnalyticDiagram o) :
    (∀ i, IsClosed ((range ∘ D.lower) i)) ∧ (∀ i, IsClosed ((range ∘ D.upper) i)) ∧
      (Pairwise fun i j => Disjoint ((range ∘ D.lower) i) ((range ∘ D.lower) j)) ∧
      Pairwise fun i j => Disjoint ((range ∘ D.upper) i) ((range ∘ D.upper) j) := by
  have hι := D.isDiagram.complexStructure.isEmbedding
  have hclosed : ∀ c : Circle → D.Surface, Continuous (D.inclusion ∘ c) →
      IsClosed (range c) := fun c hc => (isCompact_range (hι.continuous_iff.2 hc)).isClosed
  have hdisj : ∀ c c' : Circle → D.Surface,
      Disjoint (range (D.inclusion ∘ c)) (range (D.inclusion ∘ c')) →
        Disjoint (range c) (range c') := fun c c' hcc => by
    rw [range_comp, range_comp] at hcc
    exact (disjoint_image_iff hι.injective).1 hcc
  exact ⟨fun i => hclosed _ (D.isDiagram.lower_isSmoothEmbedding i).contMDiff.continuous,
    fun i => hclosed _ (D.isDiagram.upper_isSmoothEmbedding i).contMDiff.continuous,
    fun i j hij => hdisj _ _ (D.isDiagram.isPointed.lower_disjoint hij),
    fun i j hij => hdisj _ _ (D.isDiagram.isPointed.upper_disjoint hij)⟩

end IsConjugateDiagram

end FurtherProofs.DInvariant.HeegaardFloer
