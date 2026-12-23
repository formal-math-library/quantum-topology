/-
Covariant derivatives of sections over orbifolds which are smooth at a point.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Forms
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Gradient

/-!
# Covariant derivatives at a point over orbifolds

The covariant derivative of a section at a point depends on the section near the point only, and it
is smooth where the section is smooth.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.deriv_congr_of_eventuallyEq`,
  `FurtherProofs.Orbifold.MetricBundle.IsSmoothAt.gradient`.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {F : MetricBundle T V} {f g : X → V} {x : X}

/-- The covariant derivative at a point depends on the section near the point. -/
theorem deriv_congr_of_eventuallyEq (h : f =ᶠ[𝓝 x] g) (i : Fin n) :
    F.deriv i f x = F.deriv i g x :=
  InstantonKnot.MetricBundle.deriv_congr_of_eventuallyEq 
    (eventually_lift (p := fun y => f y = g y) h) i

variable [FiniteDimensional ℝ V] [I.Boundaryless]

/-- Near a point of differentiability the covariant derivative is that on the manifold. -/
theorem IsDiffAt.gradient_eventuallyEq {y : Cover I X} (hf : F.IsDiffAt f (proj y)) :
    F.gradient f ∘ proj =ᶠ[𝓝 y] F.cover.gradient (f ∘ proj) := by
  filter_upwards [eventually_all.2 hf.deriv_eventuallyEq] with z hz
  exact PiLp.ext hz

/-- **The covariant derivative is smooth where the section is smooth.** -/
theorem IsSmoothAt.gradient (hf : F.IsSmoothAt f x) : F.forms.IsSmoothAt (F.gradient f) x :=
  (InstantonKnot.MetricBundle.IsSmoothAt.gradient hf).congr_of_eventuallyEq
    (IsDiffAt.gradient_eventuallyEq (by rw [proj_lift]; exact hf.isDiffAt))

end FurtherProofs.Orbifold.MetricBundle
