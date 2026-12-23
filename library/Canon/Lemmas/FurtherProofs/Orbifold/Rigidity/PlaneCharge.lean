/-
The density of the charge over an orbifold for another metric.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Turn
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Basic

/-!
# The charge for another metric on an orbifold

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.chargeDensity_stretch`: the density.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.InstantonKnot (sum_inner_turn)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] {T : MetricFrame I M 4}

/-- **The density of the charge for another metric.** -/
theorem QuaternionBundle.chargeDensity_stretch (F : QuaternionBundle T) (G : T.Stretch)
    {A : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {x : M} (hA : F.forms.IsSmoothAt A x) :
    (F.stretch G).chargeDensity (G.components A) x =
      (G.toFun x).det * F.chargeDensity A x := by
  have h := sum_inner_turn (G.toFun x) (F := fun a b => F.curvature A a b x)
    (fun i j => F.curvature_swap A j i x) fun i j => F.curvature_stretch G hA i j
  rw [chargeDensity, h, chargeDensity, mul_neg]

end FurtherProofs.Orbifold
