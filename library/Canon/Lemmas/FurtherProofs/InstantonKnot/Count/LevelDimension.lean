/-
The dimension of solutions on a level of a condition.
-/
import Canon.Lemmas.FloerAnalysis.CR.FredholmOperations
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.LevelNumber
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.ConditionOperator

/-!
# Dimensions and conditions

A real condition is one more equation.  So it lowers the dimension of the solutions by one.

## Main result

* `FurtherProofs.InstantonKnot.Problem.HasDimension.level`
-/

open scoped Manifold ContDiff
open Manifold MeasureTheory Module

namespace FurtherProofs.InstantonKnot.Problem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup D]
  [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] {𝒯 : Theory T V D} {Λ Φ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {P : Problem 𝒯 Λ Φ}
  {z : Λ × (M → V)} {d : ℤ}

/-- **A condition lowers the dimension** by one. -/
theorem HasDimension.level (h : P.HasDimension z d) (hz : 𝒯.IsField z.2) {u : Λ → (M → V) → ℝ}
    (hu : 𝒯.IsCondition u) (a : ℝ) : (P.level u a).HasDimension z (d - 1) := by
  obtain ⟨L, hL, hF, rfl⟩ := h
  obtain ⟨k, hk, hku⟩ := hu.exists_contDiff hz
  have h1 := hL.level hku (hk.differentiable two_ne_zero (z.1, 0)) a
  obtain ⟨h2, h3⟩ := PropertyP.isFredholm_prod hF (fderiv ℝ k (z.1, 0))
  obtain ⟨h4, h5⟩ := FloerAnalysis.isFredholm_equiv_comp h2 (.refl ℝ _)
    (ContinuousLinearEquiv.prodAssoc ℝ (Lp D 2 T.volume) Φ ℝ)
  refine ⟨_, h1, h4, h5.trans (h3.trans ?_)⟩
  rw [finrank_self, Nat.cast_one]

end FurtherProofs.InstantonKnot.Problem
