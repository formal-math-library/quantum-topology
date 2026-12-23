/-
Operators over a cylinder whose terms converge in both directions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Operator
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.TimeOperator

/-!
# Operators over a cylinder with limits

A path of bounded operators on the square integrable sections over the slice gives a term of order
zero over the cylinder.  Operators of first order with one symbol are classified by the limits of
these paths.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricBundle.lineOperator F F' γ L L' b`: the operator with the
  symbol `γ` and the slice term `b`.
* `FurtherProofs.InstantonKnot.MetricBundle.lineOperators F F' γ L L' β₀ β₁`: the operators with
  the limits `β₀` and `β₁`.
-/

open scoped ContDiff Topology BoundedContinuousFunction
open Set Filter Manifold MeasureTheory UniformSpace

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {Ψ : T.End J}
  {V V' W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] (F : MetricBundle Ψ.frame V) (F' : MetricBundle Ψ.frame.cylinder V')
  (γ : Fin (n + 1) → V' →L[ℝ] W) (L : V' →L[ℝ] V) (L' : V →L[ℝ] W)

/-- The operator over a cylinder with the symbol `γ` and the slice term `b`.  The maps `L` and `L'`
compare the values over the cylinder with those over the slice. -/
def lineOperator (b : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)) :
    F'.jets →L[ℝ] Lp W 2 Ψ.frame.cylinder.volume :=
  F'.diracOperator γ (L'.compLpL 2 _ ∘L F.sliceTerm b ∘L L.compLpL 2 _)

/-- The operators whose slice terms converge to `β₁` towards the end and to `β₀` in the other
direction. -/
def lineOperators (β₀ β₁ : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)) :
    Set (F'.jets →L[ℝ] Lp W 2 Ψ.frame.cylinder.volume) :=
  {K | ∃ b : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F),
    Tendsto (fun t => b (Ψ.sign * t)) atBot (𝓝 β₀) ∧
      Tendsto (fun t => b (Ψ.sign * t)) atTop (𝓝 β₁) ∧ K = F.lineOperator F' γ L L' b}

end FurtherProofs.InstantonKnot.MetricBundle
