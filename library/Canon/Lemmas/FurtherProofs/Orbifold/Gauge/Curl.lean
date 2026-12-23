/-
The curl of one-forms with values in a bundle over an orbifold of dimension three.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Curl
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FormsParallel

/-!
# The curl over orbifolds

On an oriented Riemannian orbifold of dimension three the exterior derivative of a one-form is a
one-form again, with the components `∇ (i + 1) a (i + 2) - ∇ (i + 2) a (i + 1)`.

## Main definition

* `FurtherProofs.Orbifold.MetricBundle.curl`: the curl.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.isParallel_curlForm`: taking the antisymmetric part is
  parallel.
* `FurtherProofs.Orbifold.MetricBundle.isSmooth_curl`: the curl of a smooth form is smooth.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

open InstantonKnot (curlForm curlForm_apply)
open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X 3} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (F : MetricBundle T V)

/-- **The antisymmetric part is parallel.** -/
theorem isParallel_curlForm : IsParallel F.forms.forms F.forms curlForm :=
  F.cover.isParallel_curlForm

/-- The curl of a one-form. -/
def curl (a : X → PiLp 2 fun _ : Fin 3 => V) (x : X) : PiLp 2 fun _ : Fin 3 => V :=
  WithLp.toLp 2 fun i => F.extDeriv a (i + 1) (i + 2) x

theorem curl_apply (a : X → PiLp 2 fun _ : Fin 3 => V) (x : X) (i : Fin 3) :
    F.curl a x i = F.extDeriv a (i + 1) (i + 2) x := rfl

theorem curl_eq (a : X → PiLp 2 fun _ : Fin 3 => V) (x : X) :
    F.curl a x = curlForm (F.forms.gradient a x) := by
  ext i
  rw [curl_apply, extDeriv, curlForm_apply, gradient_apply, gradient_apply]

variable {F}

/-- The curl of a smooth form is smooth. -/
theorem isSmooth_curl [I.Boundaryless] {a : X → PiLp 2 fun _ : Fin 3 => V}
    (ha : F.forms.IsSmooth a) : F.forms.IsSmooth (F.curl a) := by
  rw [funext (F.curl_eq a)]
  exact F.isParallel_curlForm.isSmooth (isSmooth_gradient ha)

end FurtherProofs.Orbifold.MetricBundle
