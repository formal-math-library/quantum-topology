/-
Real linear automorphisms of the plane and the angle of the image of the circle.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Linear maps of the plane as `z ↦ a (z + k z̄)`

An injective real linear map of the plane is, up to a conjugation of the argument, of the form
`z ↦ a (z + k z̄)` with `a ≠ 0` and `‖k‖ < 1`.  A logarithm of its values on the unit circle is
then given in closed form: its imaginary part increases, and by a full turn in a period.

## Main definitions

* `HandleCalculus.Cerf.circleLog a k s`: a logarithm of `a (e^{is} + k e^{-is})`.

## Main results

* `HandleCalculus.Cerf.exists_conj_form`: the form up to conjugation.
* `HandleCalculus.Cerf.exp_circleLog`, `circleLog_add_period`, `deriv_circleLog_im_pos`,
  `strictMono_circleLog_im`.
-/

noncomputable section

open Complex Set Function
open scoped ContDiff ComplexConjugate Real

namespace HandleCalculus.Cerf

/-- A real linear map of the plane in complex coordinates. -/
theorem linearMap_complex_form (L : ℂ →L[ℝ] ℂ) (z : ℂ) :
    L z = (L 1 - I * L I) / 2 * z + (L 1 + I * L I) / 2 * conj z := by
  conv_lhs => rw [← Complex.re_add_im z,
    show (z.re : ℂ) + z.im * I = z.re • (1 : ℂ) + z.im • I by simp [Complex.real_smul]]
  rw [map_add, map_smul, map_smul]
  apply Complex.ext <;> simp [Complex.real_smul] <;> ring

/-- An injective linear map of the plane is `z ↦ a (z + k z̄)` with `‖k‖ < 1`, after conjugating
the argument if it reverses the orientation. -/
theorem exists_conj_form (L : ℂ →L[ℝ] ℂ) (hL : Injective L) :
    ∃ σ : ℂ ≃L[ℝ] ℂ, ((σ : ℂ → ℂ) = id ∨ (σ : ℂ → ℂ) = conj) ∧
      ∃ a k : ℂ, a ≠ 0 ∧ ‖k‖ < 1 ∧ ∀ z, L (σ z) = a * (z + k * conj z) := by
  set a := (L 1 - I * L I) / 2
  set b := (L 1 + I * L I) / 2
  have hform : ∀ z, L z = a * z + b * conj z := linearMap_complex_form L
  have hne : ‖a‖ ≠ ‖b‖ := fun hab => by
    obtain ⟨z, hz, h0⟩ : ∃ z : ℂ, z ≠ 0 ∧ a * z + b * conj z = 0 := by
      by_cases ha : a = 0
      · have hb : b = 0 := by rwa [ha, norm_zero, eq_comm, norm_eq_zero] at hab
        exact ⟨1, one_ne_zero, by simp [ha, hb]⟩
      · obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-b / a) two_pos
        have hz1 : ‖z‖ = 1 := by
          have h2 : ‖z‖ ^ 2 = 1 := by
            rw [← norm_pow, hz, norm_div, norm_neg, hab, div_self]
            rw [← hab]; exact norm_ne_zero_iff.2 ha
          exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).1 h2
        have hz0 : z ≠ 0 := fun h => by simp [h] at hz1
        refine ⟨z, hz0, ?_⟩
        have hzc : z * conj z = 1 := by rw [Complex.mul_conj, ← Complex.sq_norm, hz1]; simp
        have e : a * z ^ 2 = -b := by rw [hz, mul_div_cancel₀ _ ha]
        refine (mul_right_injective₀ hz0).eq_iff.1 ?_
        linear_combination e + b * hzc
    exact hz (hL (by rw [hform z, h0, map_zero]))
  have key : ∀ a b : ℂ, ‖b‖ < ‖a‖ → a ≠ 0 ∧ ‖b / a‖ < 1 ∧
      ∀ z, a * z + b * conj z = a * (z + b / a * conj z) := fun a b h => by
    have ha : a ≠ 0 := fun h0 => (norm_nonneg b).not_gt (by rwa [h0, norm_zero] at h)
    refine ⟨ha, by rwa [norm_div, div_lt_one (norm_pos_iff.2 ha)], fun z => ?_⟩
    field_simp
  rcases hne.lt_or_gt with hlt | hlt
  · obtain ⟨h1, h2, h3⟩ := key b a hlt
    refine ⟨Complex.conjCLE, .inr rfl, b, a / b, h1, h2, fun z => ?_⟩
    rw [show (Complex.conjCLE : ℂ → ℂ) z = conj z from rfl, hform, Complex.conj_conj, ← h3,
      add_comm]
  · obtain ⟨h1, h2, h3⟩ := key a b hlt
    exact ⟨ContinuousLinearEquiv.refl ℝ ℂ, .inl rfl, a, b / a, h1, h2, fun z =>
      (hform z).trans (h3 z)⟩

/-- A logarithm of `a (e^{is} + k e^{-is})`. -/
def circleLog (a k : ℂ) (s : ℝ) : ℂ :=
  s * I + log a + log (1 + k * exp (-(2 * s * I)))

variable {a k : ℂ}

/-- The small term. -/
theorem norm_small_term (k : ℂ) (s : ℝ) : ‖k * exp (-(2 * s * I))‖ = ‖k‖ := by
  rw [norm_mul, show -(2 * (s : ℂ) * I) = ((-(2 * s) : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- The argument of the last logarithm stays in the right half plane. -/
theorem one_add_mem_slitPlane (hk : ‖k‖ < 1) (s : ℝ) :
    1 + k * exp (-(2 * s * I)) ∈ slitPlane := by
  refine Or.inl ?_
  have h := Complex.abs_re_le_norm (k * exp (-(2 * s * I)))
  rw [norm_small_term] at h
  rw [add_re, one_re]
  linarith [neg_abs_le (k * exp (-(2 * s * I))).re]

/-- The logarithm is one of the value on the circle. -/
theorem exp_circleLog (ha : a ≠ 0) (hk : ‖k‖ < 1) (s : ℝ) :
    exp (circleLog a k s) = a * ((Circle.exp s : ℂ) + k * conj (Circle.exp s : ℂ)) := by
  have hconj : conj (Circle.exp s : ℂ) = exp (-(s * I)) := by
    rw [Circle.coe_exp, ← Complex.exp_conj]
    congr 1
    simp [mul_comm]
  rw [circleLog, exp_add, exp_add, exp_log ha,
    exp_log (slitPlane_ne_zero (one_add_mem_slitPlane hk s)), hconj, Circle.coe_exp]
  have e : exp (s * I) * exp (-(2 * s * I)) = exp (-(s * I)) := by
    rw [← exp_add]; ring_nf
  linear_combination a * k * e

/-- A period adds a turn. -/
theorem circleLog_add_period (a k : ℂ) (s : ℝ) :
    circleLog a k (s + 2 * π) = circleLog a k s + 2 * π * I := by
  have e : exp (-(2 * ((s + 2 * π : ℝ) : ℂ) * I)) = exp (-(2 * s * I)) := by
    rw [show -(2 * ((s + 2 * π : ℝ) : ℂ) * I) = -(2 * (s : ℂ) * I) - (2 : ℕ) * (2 * π * I) by
      push_cast; ring, exp_sub, exp_nat_mul, exp_two_pi_mul_I, one_pow, div_one]
  rw [circleLog, circleLog, e]
  push_cast
  ring

/-- Only the constant is left without the conjugate term. -/
theorem circleLog_zero (a : ℂ) (s : ℝ) : circleLog a 0 s = s * I + log a := by
  simp [circleLog]

/-- The logarithm is smooth in the parameters. -/
theorem contDiffAt_circleLog {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : E → ℂ}
    {S : E → ℝ} {z : E} (hK : ContDiffAt ℝ ∞ K z) (hS : ContDiffAt ℝ ∞ S z) (hk : ‖K z‖ < 1) :
    ContDiffAt ℝ ∞ (fun y => circleLog a (K y) (S y)) z := by
  have hs : ContDiffAt ℝ ∞ (fun y => (S y : ℂ)) z := ofRealCLM.contDiff.contDiffAt.comp z hS
  have h1 : ContDiffAt ℝ ∞ (fun y => 1 + K y * exp (-(2 * (S y : ℂ) * I))) z :=
    contDiffAt_const.add (hK.mul (((contDiffAt_const.mul hs).mul contDiffAt_const).neg.cexp))
  exact ((hs.mul contDiffAt_const).add contDiffAt_const).add
    (ContDiffAt.comp (g := log) z
      ((contDiffAt_log (one_add_mem_slitPlane hk _)).restrict_scalars ℝ) h1)

/-- The angle increases at a positive rate. -/
theorem deriv_circleLog_im_pos (a : ℂ) (hk : ‖k‖ < 1) (s : ℝ) :
    ∃ d, 0 < d ∧ HasDerivAt (fun t => (circleLog a k t).im) d s := by
  set q := k * exp (-(2 * s * I))
  have hq : 1 + q ∈ slitPlane := one_add_mem_slitPlane hk s
  have h1 : HasDerivAt (fun t : ℝ => (1 : ℂ) + k * exp (-(2 * t * I))) (q * (-(2 * I))) s := by
    have h0 : HasDerivAt (fun t : ℝ => -(2 * (t : ℂ) * I)) (-(2 * I)) s := by
      have := ((hasDerivAt_id s).ofReal_comp.const_mul (2 : ℂ)).mul_const I
      simpa using this.fun_neg
    have := (h0.cexp.const_mul k).const_add 1
    simpa [q, mul_assoc] using this
  have h2 : HasDerivAt (fun t : ℝ => circleLog a k t) (I + q * (-(2 * I)) / (1 + q)) s := by
    have h0 := ((hasDerivAt_id s).ofReal_comp.mul_const I).add_const (log a)
    simpa [circleLog] using h0.fun_add (h1.clog_real hq)
  refine ⟨(I + q * (-(2 * I)) / (1 + q)).im, ?_, imCLM.hasFDerivAt.comp_hasDerivAt s h2⟩
  have hn : (0 : ℝ) < Complex.normSq (1 + q) := Complex.normSq_pos.2 (slitPlane_ne_zero hq)
  have hlt : q.re ^ 2 + q.im ^ 2 < 1 := by
    have h := norm_small_term k s
    rw [show q.re ^ 2 + q.im ^ 2 = ‖q‖ ^ 2 by rw [Complex.sq_norm, Complex.normSq_apply]; ring, h]
    exact pow_lt_one₀ (norm_nonneg k) hk two_ne_zero
  simp only [add_im, I_im, div_im, mul_re, mul_im, neg_re, neg_im, re_ofNat, im_ofNat, I_re,
    add_re, one_re, one_im, zero_add]
  field_simp
  rw [Complex.normSq_apply, add_re, add_im, one_re, one_im]
  nlinarith

/-- The angle increases strictly. -/
theorem strictMono_circleLog_im (a : ℂ) (hk : ‖k‖ < 1) :
    StrictMono fun t => (circleLog a k t).im :=
  strictMono_of_hasDerivAt_pos
    (f' := fun s => (deriv_circleLog_im_pos a hk s).choose)
    (fun s => (deriv_circleLog_im_pos a hk s).choose_spec.2)
    fun s => (deriv_circleLog_im_pos a hk s).choose_spec.1

end HandleCalculus.Cerf

end
