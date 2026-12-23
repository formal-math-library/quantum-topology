/-
The covariant derivative of a section as a form.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Measurable
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# The covariant derivative of a section

The covariant derivatives of a section along the vectors of the frame together are a form with
values in the bundle.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricBundle.gradient F w`: the covariant derivative of `w`.
* `FurtherProofs.InstantonKnot.MetricFrame.tensorDeriv T V θ`: the product of the derivative of a
  function with a vector.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.gradient_smul`: the Leibniz rule.
-/

open scoped Manifold ContDiff ENNReal Topology
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The product of the derivative of a function with a vector. -/
def MetricFrame.tensorDeriv (T : MetricFrame I M n) (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (θ : M → ℝ) (x : M) : V →L[ℝ] PiLp 2 fun _ : Fin n => V :=
  ∑ i, frameDeriv T.frame i θ x • ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => V).symm :
    (Fin n → V) →L[ℝ] PiLp 2 fun _ : Fin n => V) ∘L ContinuousLinearMap.single ℝ _ i

@[simp]
theorem MetricFrame.tensorDeriv_apply (T : MetricFrame I M n) (θ : M → ℝ) (x : M) (p : V)
    (i : Fin n) : T.tensorDeriv V θ x p i = frameDeriv T.frame i θ x • p := by
  simp [tensorDeriv, Pi.single_apply]

theorem MetricFrame.tensorDeriv_eq_zero (T : MetricFrame I M n) {θ : M → ℝ} {x : M} {c : ℝ}
    (h : θ =ᶠ[𝓝 x] fun _ => c) : T.tensorDeriv V θ x = 0 := by
  ext p i : 2
  rw [T.tensorDeriv_apply]
  unfold frameDeriv
  rw [h.mfderiv_eq, mfderiv_const]
  exact zero_smul _ _

theorem MetricFrame.norm_tensorDeriv_le (T : MetricFrame I M n) {θ : M → ℝ} {x : M} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ i, |frameDeriv T.frame i θ x| ≤ C) : ‖T.tensorDeriv V θ x‖ ≤ √n * C := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => ?_
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, mul_pow, Real.sq_sqrt n.cast_nonneg]
  refine (Finset.sum_le_card_nsmul _ _ (C ^ 2 * ‖p‖ ^ 2) fun i _ => ?_).trans_eq
    (by simp [mul_assoc])
  rw [T.tensorDeriv_apply, norm_smul, mul_pow]
  gcongr
  exact h i

namespace MetricBundle

variable {T : MetricFrame I M n} {F : MetricBundle T V} {w v : M → V} {x : M} {θ : M → ℝ}

/-- The covariant derivative of a section. -/
def gradient (F : MetricBundle T V) (w : M → V) (x : M) : PiLp 2 fun _ : Fin n => V :=
  WithLp.toLp 2 fun i => F.deriv i w x

@[simp]
theorem gradient_apply (F : MetricBundle T V) (w : M → V) (x : M) (i : Fin n) :
    F.gradient w x i = F.deriv i w x := rfl

theorem gradient_add (hw : F.IsDiffAt w x) (hv : F.IsDiffAt v x) :
    F.gradient (fun y => w y + v y) x = F.gradient w x + F.gradient v x := by
  ext i : 1
  exact deriv_add hw hv

/-- The covariant derivative vanishes outside the support. -/
theorem gradient_eq_zero_of_notMem_tsupport (hx : x ∉ tsupport w) : F.gradient w x = 0 := by
  ext i : 1
  exact deriv_eq_zero_of_notMem_tsupport i hx

theorem hasCompactSupport_gradient (hc : HasCompactSupport w) : HasCompactSupport (F.gradient w) :=
  HasCompactSupport.intro' hc (isClosed_tsupport w) fun _ => gradient_eq_zero_of_notMem_tsupport

variable [FiniteDimensional ℝ V]

/-- **The Leibniz rule.** -/
theorem gradient_smul (hθ : MDifferentiableAt I 𝓘(ℝ) θ x) (hw : F.IsDiffAt w x) :
    F.gradient (fun y => θ y • w y) x = θ x • F.gradient w x + T.tensorDeriv V θ x (w x) := by
  ext i : 1
  rw [PiLp.add_apply, T.tensorDeriv_apply, add_comm]
  exact deriv_smul hθ hw

theorem gradient_const_smul (hw : F.IsDiffAt w x) (c : ℝ) :
    F.gradient (fun y => c • w y) x = c • F.gradient w x := by
  ext i : 1
  exact deriv_const_smul hw c

variable [FiniteDimensional ℝ E] [MeasurableSpace M] [BorelSpace M]

/-- The covariant derivative of a smooth section is measurable. -/
theorem IsSmooth.stronglyMeasurable_gradient (hw : F.IsSmooth w) :
    StronglyMeasurable (F.gradient w) := by
  borelize V
  exact (PiLp.continuous_toLp 2 _).comp_stronglyMeasurable
    (measurable_pi_iff.2 fun i => (hw.stronglyMeasurable_deriv i).measurable).stronglyMeasurable

/-- The covariant derivative of a smooth section with compact support is in every Lebesgue space. -/
theorem IsSmooth.memLp_gradient [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M]
    [T2Space M] (hw : F.IsSmooth w) (hc : HasCompactSupport w) (p : ℝ≥0∞) :
    MemLp (F.gradient w) p T.volume :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => V).symm.toContinuousLinearMap.comp_memLp'
    (memLp_pi_iff.2 fun i => hw.memLp_deriv p hc i)

end MetricBundle

end FurtherProofs.InstantonKnot
