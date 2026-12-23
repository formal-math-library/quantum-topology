/-
The metrics of a family.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.AllMetrics
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Family

/-!
# The metrics of a family

The metrics of a family of perturbations on a four-manifold with ends are equal to the first metric
off a compact set, and they depend continuously on the parameter.

## Main definition

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.IsCylindrical.metricAt`: the metric for a
  parameter.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Family.IsCylindrical

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*}
  {N : κ → SliceDatum} {ε : κ → ℝ} {W : S.Ends N ε} {Λ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] {P : S.Family Λ} (hP : P.IsCylindrical W)

/-- The metric for the parameter `l`. -/
def metricAt (l : Λ) : T.Metric where
  toStretch := P.metric l
  posDef := hP.posDef l
  exists_isCompact := ⟨P.core, P.isCompact_core, fun _ => P.metric_eq_one l⟩

theorem continuous_metricAt [FiniteDimensional ℝ Λ] : Continuous hP.metricAt :=
  MetricFrame.IsSmoothFamily.continuous_metric P.isSmoothFamily_metric P.isCompact_core
    fun l _ => P.metric_eq_one l

end FurtherProofs.MonopoleKnot.SpincBundle.Family.IsCylindrical
