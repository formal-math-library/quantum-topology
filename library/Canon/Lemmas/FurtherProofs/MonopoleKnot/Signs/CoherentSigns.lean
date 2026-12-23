/-
Coherent signs of the linearised monopole equations over a manifold with ends.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.LimitOperators

/-!
# Coherent signs of the linearised monopole equations

Over a four-manifold with ends the linearised monopole equations have signs for all metrics and all
limits at the ends.  They are coherent if they do not jump when the metric moves, and if they
multiply with the signs over the cylinders over the ends when a limit is changed.

## Main definition

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.AreCoherent W χ σ₀ σ`: the signs `σ` are coherent.
-/

open scoped Manifold ContDiff
open Filter Function Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Ends

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {N : κ → SliceDatum} {ε : κ → ℝ}

/-- The signs `σ x G` of the linearised equations with the limits `x` do not jump when the metric
`G` moves.  They multiply with the signs `σ₀` over the cylinders over the ends, up to the factors
`χ`. -/
structure AreCoherent (W : S.Ends N ε) (χ : (∀ k, (N k).Label) → ∀ k, (N k).Label → ℤ)
    (σ₀ : ∀ k, (N k).Label → (N k).Label →
      BorderFunction (N k).spinc.pairs.jets (Lp PairSpace 2 (N k).metric.cylinder.volume))
    (σ : (∀ k, (N k).Label) → T.Metric → BorderFunction S.pairs.jets (Lp PairSpace 2 T.volume)) :
    Prop where
  orientsMoving (x : ∀ k, (N k).Label) : OrientsMoving S.metricOperator (W.operators x) (σ x)
  multiplies (x : ∀ k, (N k).Label) (k : κ) (t : (N k).Label) (G : T.Metric) :
    Multiplies atTop (W.pieces k) (χ x k t) (W.operators (update x k t) G) (σ (update x k t) G)
      (W.operators x G) (σ x G) ((N k).lines (ε k) (W.sign_mul_self k) (x k).term t.term)
      (σ₀ k (x k) t)

end FurtherProofs.MonopoleKnot.SpincBundle.Ends
