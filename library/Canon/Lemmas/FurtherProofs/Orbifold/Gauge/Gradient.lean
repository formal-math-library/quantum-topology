/-
The covariant derivative of a section over an orbifold as a form.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Gradient
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Deriv

/-!
# The covariant derivative of a section over an orbifold

The covariant derivatives of a section along the vectors of the frame together are a form with
values in the bundle.

## Main definitions

* `FurtherProofs.Orbifold.MetricBundle.gradient F w`: the covariant derivative of `w`.
* `FurtherProofs.Orbifold.MetricFrame.tensorDeriv T V θ`: the product of the derivative of a
  function with a vector.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsSmooth.gradient_comp_proj`: the covariant derivative on
  the manifold over the orbifold.
* `FurtherProofs.Orbifold.MetricBundle.gradient_smul`: the Leibniz rule.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- What holds near a point of the orbifold holds near the chosen point over it. -/
theorem OrbifoldSpace.eventually_lift {x : X} {p : X → Prop} (h : ∀ᶠ y in 𝓝 x, p y) :
    ∀ᶠ y in 𝓝 (lift x : Cover I X), p (proj y) :=
  continuous_proj.continuousAt.eventually (by rwa [proj_lift])

/-- The product of the derivative of a function with a vector. -/
def MetricFrame.tensorDeriv (T : MetricFrame I X n) (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (θ : X → ℝ) (x : X) : V →L[ℝ] PiLp 2 fun _ : Fin n => V :=
  T.cover.tensorDeriv V (θ ∘ proj) (lift x)

@[simp]
theorem MetricFrame.tensorDeriv_apply (T : MetricFrame I X n) (θ : X → ℝ) (x : X) (p : V)
    (i : Fin n) : T.tensorDeriv V θ x p i = T.frameDeriv i θ x • p :=
  T.cover.tensorDeriv_apply _ _ _ _

theorem MetricFrame.tensorDeriv_eq_zero (T : MetricFrame I X n) {θ : X → ℝ} {x : X} {c : ℝ}
    (h : θ =ᶠ[𝓝 x] fun _ => c) : T.tensorDeriv V θ x = 0 :=
  T.cover.tensorDeriv_eq_zero (eventually_lift h)

theorem MetricFrame.norm_tensorDeriv_le (T : MetricFrame I X n) {θ : X → ℝ} {x : X} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ i, |T.frameDeriv i θ x| ≤ C) : ‖T.tensorDeriv V θ x‖ ≤ √n * C :=
  T.cover.norm_tensorDeriv_le hC h

namespace MetricBundle

variable {T : MetricFrame I X n} {F : MetricBundle T V} {w v : X → V} {x : X} {θ : X → ℝ}

/-- The covariant derivative of a section. -/
def gradient (F : MetricBundle T V) (w : X → V) (x : X) : PiLp 2 fun _ : Fin n => V :=
  F.cover.gradient (w ∘ proj) (lift x)

@[simp]
theorem gradient_apply (F : MetricBundle T V) (w : X → V) (x : X) (i : Fin n) :
    F.gradient w x i = F.deriv i w x := rfl

theorem gradient_add (hw : F.IsDiffAt w x) (hv : F.IsDiffAt v x) :
    F.gradient (fun y => w y + v y) x = F.gradient w x + F.gradient v x := by
  ext i : 1
  exact deriv_add hw hv

/-- The covariant derivative vanishes outside the support. -/
theorem gradient_eq_zero_of_notMem_tsupport (hx : x ∉ tsupport w) : F.gradient w x = 0 :=
  InstantonKnot.MetricBundle.gradient_eq_zero_of_notMem_tsupport
    (notMem_tsupport_iff_eventuallyEq.2 (eventually_lift (notMem_tsupport_iff_eventuallyEq.1 hx)))

theorem hasCompactSupport_gradient (hc : HasCompactSupport w) : HasCompactSupport (F.gradient w) :=
  HasCompactSupport.intro' hc (isClosed_tsupport w) fun _ => gradient_eq_zero_of_notMem_tsupport

variable [FiniteDimensional ℝ V]

/-- **The covariant derivative on the manifold over the orbifold.** -/
theorem IsSmooth.gradient_comp_proj [I.Boundaryless] (hw : F.IsSmooth w) :
    F.gradient w ∘ proj = F.cover.gradient (w ∘ proj) :=
  funext fun y => PiLp.ext fun i => congrFun (hw.deriv_comp_proj i) y

/-- **The Leibniz rule.** -/
theorem gradient_smul (hθ : IsDiffFunctionAt I θ x) (hw : F.IsDiffAt w x) :
    F.gradient (fun y => θ y • w y) x = θ x • F.gradient w x + T.tensorDeriv V θ x (w x) := by
  ext i : 1
  rw [PiLp.add_apply, T.tensorDeriv_apply, add_comm]
  exact deriv_smul hθ hw

theorem gradient_const_smul (hw : F.IsDiffAt w x) (c : ℝ) :
    F.gradient (fun y => c • w y) x = c • F.gradient w x := by
  ext i : 1
  exact deriv_const_smul hw c

/-- The covariant derivative of a smooth section is measurable. -/
theorem IsSmooth.stronglyMeasurable_gradient [MeasurableSpace X] [BorelSpace X]
    (hw : F.IsSmooth w) : StronglyMeasurable (F.gradient w) :=
  (InstantonKnot.MetricBundle.IsSmooth.stronglyMeasurable_gradient hw).comp_measurable
    measurable_lift

end MetricBundle

end FurtherProofs.Orbifold
