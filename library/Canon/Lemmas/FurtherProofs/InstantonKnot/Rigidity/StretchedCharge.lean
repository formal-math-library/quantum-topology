/-
The density of the charge depends on the metric by a factor.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Turn
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Basic

/-!
# The density of the charge for another metric

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.chargeDensity_stretch`: the density of the charge
  for another metric.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

section Stretch

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}

/-- **The density of the charge for another metric.** -/
theorem QuaternionBundle.chargeDensity_stretch (F : QuaternionBundle T) (G : T.Stretch)
    {A : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {x : M} (hA : F.forms.IsSmoothAt A x) :
    (F.stretch G).chargeDensity (G.components A) x =
      (G.toFun x).det * F.chargeDensity A x := by
  have h := sum_inner_turn (G.toFun x) (F := fun a b => F.curvature A a b x)
    (fun i j => F.curvature_swap A j i x) fun i j => F.curvature_stretch G hA i j
  rw [chargeDensity, h, chargeDensity, mul_neg]

end Stretch

end FurtherProofs.InstantonKnot
