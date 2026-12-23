/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.Twisting
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The degree of frames over a torus

Let `F s t` be frames of a twisting over a torus with coordinates `s` and `t`, over points that do
not depend on `s`.  So `F s t = F 0 t θ` with unitary operators `θ s t`, unique up to scalars, and
the line bundle of these scalars has a degree.

## Main definitions

* `KTheory.CompactOperatorBundle.HasFrameDegree`: this degree.
-/

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G X H P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)

/-- The frames `F s t` have **degree `m`** relative to the frames `F 0 t`: they differ by unitary
operators `θ s t`, continuous at each vector, with `θ (s + a) (t + b) = exp (2 π i m s b) θ s t`
for integers `a` and `b`. -/
def HasFrameDegree (F : ℝ → ℝ → P) (m : ℤ) : Prop :=
  ∃ θ : ℝ → ℝ → unitary (H →L[ℂ] H),
    (∀ v, Continuous fun q : ℝ × ℝ => (θ q.1 q.2 : H →L[ℂ] H) v) ∧
    (∀ s t, F s t = τ.act (F 0 t) (θ s t)) ∧
    ∀ s t (a b : ℤ), (θ (s + a) (t + b) : H →L[ℂ] H) =
      (Circle.exp (2 * Real.pi * (m * s * b)) : ℂ) • (θ s t : H →L[ℂ] H)

end KTheory.CompactOperatorBundle
