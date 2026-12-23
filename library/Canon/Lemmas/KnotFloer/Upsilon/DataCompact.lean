/-
The surface of the data of Υ is compact.
-/
import Canon.KnotFloer.Upsilon
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.TypeCompact

/-!
# The data of Υ

The surface of a Heegaard diagram of a knot is a closed surface, so it is compact.

## Main results

* `KnotFloer.IsUpsilon.IsData.compactSpace`: the surface of data for `Υ` is compact.
-/

open scoped Manifold ContDiff

open HeegaardFloer

namespace KnotFloer.IsUpsilon

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The surface of data for `Υ` is compact. -/
theorem IsData.compactSpace {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d : ℕ} {a b : Fin d → Set S} {w z : S} {B : Set S}
    {V : Set (SymmetricProductSpace S d)}
    {η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    (h : IsUpsilon.IsData a b w z B V η K) : CompactSpace S := by
  obtain ⟨⟨_, _, _, _, ι, -, hc, -⟩, -⟩ := h
  exact (hc.complexStructure.isHeegaardSplitting.isOfType_inter.of_homeomorph
    ((hc.complexStructure.isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr hc.complexStructure.range_eq)).symm)).compactSpace

end KnotFloer.IsUpsilon
