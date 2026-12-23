/-
Masses and defects of quadratic differentials under a holomorphic change of variable.
-/
import Canon.Lemmas.Kleinian.PoincareSeries.LocalDefect
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Complex

/-!
# Change of variable for quadratic differentials

A holomorphic injection `T` pulls the quadratic differential `f` back to `(f ∘ T) * T'²`.  The
mass of `f` on an image and, for an invariant `ψ`, the integral of its defect against `ψ` are
those of the pullback on the preimage.

## Main results

* `Kleinian.PoincareSeries.setIntegral_image`: change of variable in the plane.
* `Kleinian.PoincareSeries.mass_image`, `Kleinian.PoincareSeries.setIntegral_defect_image`.
-/

open MeasureTheory Set
open scoped ComplexConjugate

noncomputable section

namespace Kleinian.PoincareSeries

variable {T f g ψ : ℂ → ℂ} {U s : Set ℂ}

/-- The pullback of the quadratic differential `f` by `T`. -/
def pullback (T f : ℂ → ℂ) (z : ℂ) : ℂ :=
  f (T z) * deriv T z ^ 2

/-- A holomorphic injection multiplies area by the square of its derivative. -/
theorem setIntegral_image (hU : IsOpen U) (hT : DifferentiableOn ℂ T U) (hinj : InjOn T U)
    (hs : MeasurableSet s) (hsU : s ⊆ U) (h : ℂ → ℝ) :
    ∫ z in T '' s, h z = ∫ z in s, Complex.normSq (deriv T z) * h (T z) := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs
    (f' := fun z => (ContinuousLinearMap.toSpanSingleton ℂ (deriv T z)).restrictScalars ℝ)
    (fun z hz => ((hT.differentiableAt (hU.mem_nhds (hsU hz))).hasDerivAt.hasFDerivAt.restrictScalars
      ℝ).hasFDerivWithinAt) (hinj.mono hsU) h]
  refine setIntegral_congr_fun hs fun z _ => ?_
  simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars, LinearMap.det_ring,
    Algebra.norm_complex_apply, abs_of_nonneg (Complex.normSq_nonneg _)]

/-- The mass on an image is the mass of the pullback. -/
theorem mass_image (hU : IsOpen U) (hT : DifferentiableOn ℂ T U) (hinj : InjOn T U)
    (hs : MeasurableSet s) (hsU : s ⊆ U) (hfg : ∀ z ∈ U, pullback T f z = g z) :
    mass f (T '' s) = mass g s := by
  rw [mass, mass, setIntegral_image hU hT hinj hs hsU]
  refine setIntegral_congr_fun hs fun z hz => ?_
  rw [← hfg z (hsU hz), pullback, norm_mul, norm_pow, Complex.normSq_eq_norm_sq, mul_comm]

/-- The defect of a pullback against an invariant differential. -/
theorem normSq_mul_defect {z : ℂ} (hf : pullback T f z = g z) (hψ : pullback T ψ z = ψ z) :
    Complex.normSq (deriv T z) * defect ψ f (T z) = defect ψ g z := by
  rcases eq_or_ne (deriv T z) 0 with h | h
  · simp [pullback, h] at hf
    simp [defect, h, ← hf]
  simp only [pullback] at hf hψ
  have hre : ∀ (r : ℝ) (w : ℂ), r * w.re = ((r : ℂ) * w).re := fun r w => by simp
  unfold defect
  rw [mul_sub, hre]
  congr 1
  · rw [← hf, norm_mul, norm_pow, Complex.normSq_eq_norm_sq, mul_comm]
  · congr 1
    rw [← hf]
    rw [← hψ]
    rw [norm_mul, norm_pow, Complex.normSq_eq_norm_sq]
    push_cast
    simp only [map_div₀, map_mul, map_pow, Complex.conj_ofReal]
    have hn : (‖deriv T z‖ : ℂ) ≠ 0 := by simpa using h
    have hc : (deriv T z) * conj (deriv T z) = (‖deriv T z‖ : ℂ) ^ 2 := Complex.mul_conj' _
    rcases eq_or_ne (ψ (T z)) 0 with h0 | h0
    · simp [h0]
    · have hm : (‖ψ (T z)‖ : ℂ) ≠ 0 := by simpa using h0
      field_simp
      linear_combination (-(f (T z)) * conj (ψ (T z)) *
        (deriv T z * conj (deriv T z) + (‖deriv T z‖ : ℂ) ^ 2)) * hc

/-- The integral of the defect on an image. -/
theorem setIntegral_defect_image (hU : IsOpen U) (hT : DifferentiableOn ℂ T U) (hinj : InjOn T U)
    (hs : MeasurableSet s) (hsU : s ⊆ U) (hfg : ∀ z ∈ U, pullback T f z = g z)
    (hψ : ∀ z ∈ U, pullback T ψ z = ψ z) :
    ∫ z in T '' s, defect ψ f z = ∫ z in s, defect ψ g z := by
  rw [setIntegral_image hU hT hinj hs hsU]
  exact setIntegral_congr_fun hs fun z hz => normSq_mul_defect (hfg z (hsU hz)) (hψ z (hsU hz))

/-- Integrability on an image follows from integrability of the pullback. -/
theorem integrableOn_norm_image (hU : IsOpen U) (hT : DifferentiableOn ℂ T U) (hinj : InjOn T U)
    (hs : MeasurableSet s) (hsU : s ⊆ U) (hfg : ∀ z ∈ U, pullback T f z = g z)
    (hg : IntegrableOn (fun z => ‖g z‖) s) : IntegrableOn (fun z => ‖f z‖) (T '' s) := by
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs
    (f' := fun z => (ContinuousLinearMap.toSpanSingleton ℂ (deriv T z)).restrictScalars ℝ)
    (fun z hz => ((hT.differentiableAt (hU.mem_nhds (hsU hz))).hasDerivAt.hasFDerivAt.restrictScalars
      ℝ).hasFDerivWithinAt) (hinj.mono hsU)]
  refine hg.congr_fun (fun z hz => ?_) hs
  simp [← hfg z (hsU hz), pullback, ContinuousLinearMap.det, LinearMap.det_restrictScalars,
    LinearMap.det_ring, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq, mul_comm]

end Kleinian.PoincareSeries
