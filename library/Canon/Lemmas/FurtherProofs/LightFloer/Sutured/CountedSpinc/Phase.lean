/-
Lemmas of `Phase`, with lighter imports.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandLens

/-!
# The phase of a domain

The lemmas of `Sutured.CountedSpinc.Phase` that the proofs of the Floer groups use.

## Main results

* `Sutured.CountedSpinc.IsBandFamily'`
-/

open Set Filter Topology Function Metric FloerAnalysis FloerAnalysis.Isotopy HeegaardFloer

open scoped Manifold ContDiff Real

noncomputable section

namespace Sutured.CountedSpinc

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}

/-- Positively oriented bands with disjoint images about the curves of a family. -/
structure IsBandFamily' (c : Fin d → Circle → S) (G : Fin d → ℝ × ℝ → S) : Prop where
  /-- The bands. -/
  isBand : ∀ k, IsBand (G k)
  /-- Their cores are the curves. -/
  core : ∀ k s, G k (s, 0) = c k (Circle.exp s)
  /-- They are positive. -/
  positive : ∀ k, IsPositiveAt (G k) 0
  /-- They are disjoint. -/
  eq_of_apply_eq : ∀ k l (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → G k p = G l q → k = l

end Sutured.CountedSpinc
