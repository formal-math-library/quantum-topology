/-
The log-sine integral in terms of the Lobachevsky function.
-/
import Canon.Lemmas.Hyperbolic.Lobachevsky.Concavity
import Canon.Lemmas.Links.SixJ.PhaseFunction

/-!
# The log-sine integral and the Lobachevsky function

For real arguments the log-sine integral is the Lobachevsky function in another normalisation.
Along a vertical line the real part of an antiderivative of `log sin (π v)` is, up to elementary
terms, a sum of three values of the Lobachevsky function, like the volume of an ideal tetrahedron.

* `Published.SixJ.logSineIntegral_eq_neg_lobachevsky`
* `Published.SixJ.re_sub_re_of_hasDerivAt`
-/

open Set

open scoped Real

namespace Published.SixJ

/-- For real numbers between `0` and `1` the log-sine integral is the Lobachevsky function in
another normalisation. -/
theorem logSineIntegral_eq_neg_lobachevsky {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : logSineIntegral x =
    ((-Hyperbolic.lobachevsky (π * x) / π - x * Real.log 2 : ℝ) : ℂ) := by
  rw [logSineIntegral_ofReal h0 h1, Hyperbolic.lobachevsky_eq]
  congr 1
  field_simp
  ring

/-- The argument `θ` of `sin (π (x + i y))` satisfies
`cos (π x + θ) = exp (-2 π y) * cos (π x - θ)`. -/
theorem cos_add_arg_sin {x : ℝ} (h0 : 0 < x) (h1 : x < 1 / 2) (y : ℝ) :
    0 < Real.cos (π * x + Complex.arg (Complex.sin (π * (x + y * Complex.I)))) ∧
    0 < Real.cos (π * x - Complex.arg (Complex.sin (π * (x + y * Complex.I)))) ∧
    Real.cos (π * x + Complex.arg (Complex.sin (π * (x + y * Complex.I)))) =
      Real.exp (-(2 * π * y)) *
        Real.cos (π * x - Complex.arg (Complex.sin (π * (x + y * Complex.I)))) := by
  set s := Complex.sin (π * (x + y * Complex.I)) with hs
  have hsin : 0 < Real.sin (π * x) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hcos : 0 < Real.cos (π * x) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have e : s = ((Real.sin (π * x) * Real.cosh (π * y) : ℝ) : ℂ) +
      ((Real.cos (π * x) * Real.sinh (π * y) : ℝ) : ℂ) * Complex.I := by
    rw [hs, mul_add, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.sin_add_mul_I]
    push_cast
    rfl
  have hre : s.re = Real.sin (π * x) * Real.cosh (π * y) := by
    rw [e, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
      add_zero]
  have him : s.im = Real.cos (π * x) * Real.sinh (π * y) := by
    rw [e, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one,
      zero_add]
  have hre0 : 0 < s.re := by rw [hre]; positivity
  have hn : 0 < ‖s‖ := norm_pos_iff.2 fun h => by simp [h] at hre0
  have hc : ‖s‖ * Real.cos s.arg = s.re := Complex.norm_mul_cos_arg s
  have hs' : ‖s‖ * Real.sin s.arg = s.im := Complex.norm_mul_sin_arg s
  have h₁ : ‖s‖ * Real.cos (π * x + s.arg) =
      Real.sin (π * x) * Real.cos (π * x) * Real.exp (-(π * y)) := by
    rw [Real.cos_add, ← Real.cosh_sub_sinh]
    linear_combination Real.cos (π * x) * hc - Real.sin (π * x) * hs' +
      Real.cos (π * x) * hre - Real.sin (π * x) * him
  have h₂ : ‖s‖ * Real.cos (π * x - s.arg) =
      Real.sin (π * x) * Real.cos (π * x) * Real.exp (π * y) := by
    rw [Real.cos_sub, ← Real.cosh_add_sinh]
    linear_combination Real.cos (π * x) * hc + Real.sin (π * x) * hs' +
      Real.cos (π * x) * hre + Real.sin (π * x) * him
  refine ⟨pos_of_mul_pos_right (h₁ ▸ by positivity) hn.le,
    pos_of_mul_pos_right (h₂ ▸ by positivity) hn.le, mul_left_cancel₀ hn.ne' ?_⟩
  rw [h₁, mul_left_comm, h₂, mul_left_comm, ← Real.exp_add]
  ring_nf

/-- An antiderivative of `log sin (π v)` along a vertical line: its real part is, up to elementary
terms, a sum of three values of the Lobachevsky function. -/
theorem re_sub_re_of_hasDerivAt {F : ℂ → ℂ} {x : ℝ} (h0 : 0 < x) (h1 : x < 1 / 2)
    (hF : ∀ v : ℂ, v.re = x → HasDerivAt F (Complex.log (Complex.sin (π * v))) v) {y α : ℝ}
    (hα : Complex.arg (Complex.sin (π * (x + y * Complex.I))) = α) :
    (F (x + y * Complex.I)).re = (F x).re - y * α -
      (Hyperbolic.lobachevsky (π / 2 - π * x - α) + Hyperbolic.lobachevsky (π / 2 - π * x + α) -
        2 * Hyperbolic.lobachevsky (π / 2 - π * x)) / (2 * π) := by
  let θ : ℝ → ℝ := fun y => Complex.arg (Complex.sin (π * (x + y * Complex.I)))
  let f : ℝ → ℝ := fun y => (F (x + y * Complex.I)).re + y * θ y +
    (Hyperbolic.lobachevsky (π / 2 - π * x - θ y) +
      Hyperbolic.lobachevsky (π / 2 - π * x + θ y)) / (2 * π)
  have hlin (y : ℝ) : HasDerivAt (fun u : ℂ => (x + u * Complex.I : ℂ)) Complex.I y := by
    simpa using ((hasDerivAt_id (y : ℂ)).mul_const Complex.I).const_add (x : ℂ)
  have hre (y : ℝ) : (x + y * Complex.I : ℂ).re = x := by simp
  have hF' (y : ℝ) : HasDerivAt (fun y : ℝ => (F (x + y * Complex.I)).re) (-θ y) y := by
    have h := ((hF _ (hre y)).comp (y : ℂ) (hlin y)).comp_ofReal
    refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y h).congr_deriv ?_
    rw [Complex.reCLM_apply, Complex.mul_I_re, Complex.log_im]
  have hθ (y : ℝ) : ∃ θ', HasDerivAt θ θ' y := by
    have hpos : 0 < (Complex.sin (π * (x + y * Complex.I))).re :=
      re_sin_pos (by rwa [hre]) (by rw [hre]; linarith)
    have h := ((((hlin y).const_mul (π : ℂ)).csin).clog (Or.inl hpos)).comp_ofReal
    exact ⟨_, (Complex.imCLM.hasFDerivAt.comp_hasDerivAt y h).congr_of_eventuallyEq
      (.of_forall fun _ => (Complex.log_im _).symm)⟩
  have hf (y : ℝ) : HasDerivAt f 0 y := by
    obtain ⟨θ', hθ'⟩ := hθ y
    obtain ⟨hp, hm, he⟩ := cos_add_arg_sin h0 h1 y
    have s₁ : Real.sin (π / 2 - π * x - θ y) = Real.cos (π * x + θ y) := by
      rw [sub_sub, Real.sin_pi_div_two_sub]
    have s₂ : Real.sin (π / 2 - π * x + θ y) = Real.cos (π * x - θ y) := by
      rw [show π / 2 - π * x + θ y = π / 2 - (π * x - θ y) by ring, Real.sin_pi_div_two_sub]
    have d₁ := (Hyperbolic.hasDerivAt_lobachevsky_log (s₁ ▸ hp.ne')).comp y
      (hθ'.const_sub (π / 2 - π * x))
    have d₂ := (Hyperbolic.hasDerivAt_lobachevsky_log (s₂ ▸ hm.ne')).comp y
      (hθ'.const_add (π / 2 - π * x))
    refine (((hF' y).add ((hasDerivAt_id y).mul hθ')).add
      ((d₁.add d₂).div_const (2 * π))).congr_deriv ?_
    have hl : Real.log (2 * Real.sin (π / 2 - π * x - θ y)) =
        Real.log (2 * Real.sin (π / 2 - π * x + θ y)) - 2 * π * y := by
      rw [s₁, s₂, he, mul_left_comm, Real.log_mul (Real.exp_pos _).ne' (by positivity),
        Real.log_exp]
      ring
    rw [hl, id]
    field_simp
    ring
  have hc := is_const_of_deriv_eq_zero (fun y => (hf y).differentiableAt)
    (fun y => (hf y).deriv) y 0
  have h0' : θ 0 = 0 := by
    have : Complex.sin (π * (x + (0 : ℝ) * Complex.I)) = (Real.sin (π * x) : ℝ) := by simp
    have hs : 0 ≤ Real.sin (π * x) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
    simp only [θ]
    rw [this, Complex.arg_ofReal_of_nonneg hs]
  have e0 : (x + (0 : ℝ) * Complex.I : ℂ) = x := by simp
  simp only [f, h0', e0, show θ y = α from hα] at hc
  rw [sub_zero, add_zero] at hc
  linear_combination hc

end Published.SixJ
