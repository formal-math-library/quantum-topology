/-
Families over the strip whose strips between given generators are cut out transversally.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.LowContinuation.Proofs.TransverseStrip

/-!
# Families over the strip for a set of generators

The continuation map on a set of generators of a diagram needs only the strips between these
generators to be cut out transversally.

## Main definition

* `FurtherProofs.FloerNaturality.IsLowStripFamily A S J J' T K`: the family `K` from `J` to `J'`
  is of this kind, for the data `A` and the generators in `S`.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- A family over the strip from `J` to `J'` whose strips between the generators in `S` are cut out
transversally. -/
structure IsLowStripFamily {D : PointedDiagram} (A : AnalyticData D) (S : Set D.Generator)
    (J J' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) (T : ℝ)
    (K : StripFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) : Prop where
  isStripFamily : IsStripFamily (range ∘ D.lower) (range ∘ D.upper) A.marked A.nearDiagonal A.metric
    univ J J' T K
  transverse : ∀ x ∈ S, ∀ y ∈ S,
    ∀ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
      ∀ u ∈ continuationModuli 𝓘(ℝ, Fin D.d → ℂ) K (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ, IsTransverseStrip K φ u

end FurtherProofs.FloerNaturality

end
