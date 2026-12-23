/-
Self-indexing pairs are Heegaard flows.
-/
import Canon.Lemmas.Links3.HeegaardDiagram.FlowMorse
import Canon.Published2.Morse.HeegaardFlow

/-!
# Self-indexing pairs are Heegaard flows

The self-indexing functions with one minimum and one maximum, and their gradient-like fields, which
give the Heegaard diagrams of flows.

## Main results

* `Published3.HeegaardDiagram.isGradientLike_of_pair`: the field is gradient-like.
* `Published3.HeegaardDiagram.isHeegaardFlow_of_pair`: on a closed manifold the function and the
  field are a Heegaard flow.
-/

open Set Manifold
open scoped Manifold ContDiff
open Export.IsDiagramOfFlow

namespace Published3.HeegaardDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {f : M → ℝ} {v : ∀ q : M, TangentSpace (𝓡 3) q} {g : ℕ} {a₀ b₀ : M}
  {a b : Fin g → M}

/-- The field of a self-indexing pair is gradient-like, and the function is self-indexing. -/
theorem isGradientLike_of_pair (h : IsSelfIndexingPair f v a₀ b₀ a b) :
    Published2.Morse.IsGradientLike (𝓡 3) f v ∧ Published2.Morse.IsSelfIndexing (𝓡 3) f := by
  refine ⟨⟨h.1, h.2.1, fun x hx => h.2.2.2.2.2.2.2.2 x fun hm =>
    hx ((isCriticalPoint_iff_of_pair h).2 hm), fun p hp => ?_⟩,
    ⟨h.1, fun p hp => ?_, fun p hp => eq_morseIndexB_of_pair h hp⟩⟩
  · obtain ⟨k, hk, hz⟩ := exists_hasMorseZero_of_pair h hp
    have hf := eq_of_hasMorseZero hz
    obtain ⟨φ, h1, h2, h3, h4⟩ := hz
    have hc : Published2.Morse.IsCentredChart (𝓡 3) p φ :=
      ⟨contMDiffOn_of_mem_maximalAtlas h1, contMDiffOn_symm_of_mem_maximalAtlas h1, h2, h3⟩
    refine ⟨3, k, φ, ⟨hc, hk, fun x hx => ?_⟩, ⟨hc, hk, fun x hx => (h4 x hx).2.trans ?_⟩⟩
    · rw [hf, (h4 x hx).1]
      exact congrArg ((k : ℝ) + ·) (Finset.sum_congr rfl fun i _ => by split <;> ring)
    · refine PiLp.ext fun i => ?_
      change (if (i : ℕ) < k then (-1 : ℝ) else 1) * φ x i = if (i : ℕ) < k then -φ x i else φ x i
      split <;> ring
  · obtain ⟨k, hk, hz⟩ := exists_hasMorseZero_of_pair h hp
    exact (morseIndexB_eq_of_hasMorseZero hz hk).1

/-- A self-indexing pair on a closed three-manifold is a Heegaard flow. -/
theorem isHeegaardFlow_of_pair [CompactSpace M] [T2Space M]
    (h : IsSelfIndexingPair f v a₀ b₀ a b) : Published2.Morse.IsHeegaardFlow f v := by
  obtain ⟨h0, -, -, h3⟩ := setOf_isCriticalPoint_of_pair h
  refine ⟨(isGradientLike_of_pair h).2, (isGradientLike_of_pair h).1, ?_⟩
  rintro k (rfl | rfl)
  exacts [⟨a₀, h0.superset rfl, fun q hq => h0.subset hq⟩,
    ⟨b₀, h3.superset rfl, fun q hq => h3.subset hq⟩]

end Published3.HeegaardDiagram
