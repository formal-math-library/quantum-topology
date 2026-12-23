/-
A map to the circle whose class is split along a surface.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Laws

/-!
# Split classes

The class of a map to the circle is the sum of that of a surface with a collar and half of those of
two maps with smaller fibres.  So a function that is bounded by the complexity takes its bound on
the surface if it takes it on the map.

## Main definition

* `FurtherProofs.InstantonKnot.IsClassSplitting`
-/

noncomputable section

open Set Topology Complex
open scoped Manifold ContDiff

namespace FurtherProofs.InstantonKnot

open PropertyP

/-- The square of `E` has the class of the square of `θ`, which turns once between `1 / 2` and `1`
across the collar `u`, and of two maps `σ` with connected fibres, which are smaller than that of `E`
by the surface of the collar.  All these maps are constant next to the middle of the collar.  The
closed curve `c` is odd on all of them. -/
structure IsClassSplitting {S N : Type} [TopologicalSpace S] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] (u : S × ℝ → N) (E θ : N → ℂ) (σ : ℤˣ → N → ℂ)
    (c : ℝ → N) : Prop where
  isCircleMap : IsCircleMap θ
  exists_turn : ∃ μ : ℝ → ℝ, ContDiff ℝ ∞ μ ∧ (∀ t ≤ 1 / 2, μ t = 0) ∧ (∀ t ≥ 1, μ t = 1) ∧
    ∀ s t, θ (u (s, t)) = exp (2 * Real.pi * μ t * I)
  eq_one : ∀ y ∉ range u, θ y = 1
  isConnectedFibre : ∀ i, IsConnectedFibre (σ i)
  complexity_eq : ∀ i, complexity (σ i) =
    complexity E + AlgebraicTopology.eulerCharacteristic S
  exists_value : ∀ i, ∃ z ≠ 1, ∀ s, ∀ᶠ x in 𝓝 (s, (0 : ℝ)), σ i (u x) = z
  exists_eq_mul : ∃ (f : N → ℝ) (a : ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
    (∀ s, ∀ᶠ x in 𝓝 (s, (0 : ℝ)), f (u x) = a) ∧
      ∀ x, E x ^ 2 = θ x ^ 2 * (σ 1 x * σ (-1) x) * exp (f x * I)
  isClosedCurve : IsClosedCurve univ c
  hasDegree_turn : HasDegree θ c 1
  hasDegree : HasDegree E c 1
  hasDegree_smaller : ∀ i : ℤˣ, HasDegree (σ i) c i

end FurtherProofs.InstantonKnot

end
