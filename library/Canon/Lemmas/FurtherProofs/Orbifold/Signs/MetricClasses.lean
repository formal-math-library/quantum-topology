/-
The linearised equations with given limits at the ends of an orbifold, for all metrics.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.MetricSymbol
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.EndLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.AllMetrics
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LimitTerm

/-!
# The linearised equations with given limits for all metrics

For each metric on a four-orbifold with ends, and for given limits at the ends, there is a class of
operators with the symbol of the linearised equations and with these limits.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.metricOperator`: the principal part for a metric.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.labelClass`: the operators with given limits.
-/

open scoped Manifold ContDiff BoundedContinuousFunction
open Set Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open FurtherProofs.InstantonKnot (ImaginaryForm continuous_metricSymbol endClass)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} (F : QuaternionBundle T)

/-- The principal part of the linearised equations for the metric `G`. -/
def metricOperator (G : T.Metric) :
    F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume :=
  F.imaginaryForms.metricOperator continuous_metricSymbol G

variable {F} [I.Boundaryless] [T2Space M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Fintype κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {v : ∀ k, (N k).UnitForm}

/-- **The operators with given limits** at the ends for the metric `G`. -/
def Ends.labelClass (W : F.Ends N ε) (x : ∀ k, SliceDatum.Label (v k)) (G : T.Metric) :
    Set (F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume) :=
  endClass atTop W.pieces (F.metricOperator G) fun k => (N k).line (.const ℝ (x k).term)

end FurtherProofs.Orbifold.QuaternionBundle
