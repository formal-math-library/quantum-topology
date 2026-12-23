/-
String links as smooth embeddings of intervals.
-/
import Canon.Knot.DiscStringLink.Milnor
import Canon.Lemmas.Manifold.IntervalEmbedding

/-!
# String links are embeddings of intervals

A string link is an embedding of several intervals in the cylinder over the disc, with fixed ends at
the bottom and at the top.

## Main results

* `DiscStringLink.isSmoothStringLink_iff_isSmoothEmbedding`: the strings are disjoint smooth
  embeddings of the unit interval.
-/

open Function Set unitInterval
open scoped Manifold ContDiff

namespace DiscStringLink

/-- **String links are smooth embeddings of intervals** in the cylinder over the disc: the strings
are smooth embeddings of the unit interval with disjoint images, run from the points `p i` of the
bottom to those of the top, and are in the interior of the cylinder between their ends. -/
theorem isSmoothStringLink_iff_isSmoothEmbedding {n : ℕ} {p : Fin n → ℂ} {L : Fin n → ℝ → ℂ × ℝ} :
    IsSmoothStringLink p L ↔
      (∀ i, Manifold.IsSmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, ℂ × ℝ) ∞ fun s : I => L i s) ∧
        Pairwise (Disjoint on fun i => L i '' I) ∧ (∀ i, L i 0 = (p i, 0) ∧ L i 1 = (p i, 1)) ∧
        ∀ i, ∀ s ∈ Ioo (0 : ℝ) 1, L i s ∈ Metric.ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
  simp only [Manifold.isSmoothEmbedding_Icc_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨fun i => ⟨h1 i, fun s hs t ht h => (h5 i i s hs t ht h).2, h2 i⟩, fun i j hij => ?_,
      h3, h4⟩
    rw [onFun, disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, h⟩
    exact hij (h5 i j s hs t ht h.symm).1
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun i => (h1 i).1, fun i => (h1 i).2.2, h3, h4, fun i j s hs t ht h => ?_⟩
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (h2 hij) ⟨s, hs, rfl⟩ ⟨t, ht, h.symm⟩
    exact ⟨rfl, (h1 i).2.1 hs ht h⟩

end DiscStringLink
