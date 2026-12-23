import Canon.Lemmas.ExtendedBloch.Reflection
import Mathlib.Analysis.Complex.Convex

/-!
# Inversion of the Rogers dilogarithm

In the upper half-plane `L(z) + L(1 / z) = (π i / 2) log z` on the principal branches. Both sides
have the same derivative, and at `exp (π i / 3)`, whose inverse is its complement to one, the formula
is the reflection formula.

## Main results

* `FurtherTheory.FlattenedBlochGroup.hasDerivAt_principal`
* `FurtherTheory.FlattenedBlochGroup.principal_add_principal_inv`
-/

noncomputable section

open Complex RogersSheets Set
open scoped Real

namespace FurtherTheory.FlattenedBlochGroup

/-- In the upper half-plane the principal logarithms of `z`, `1 / (1 - z)` and `1 - 1 / z` add up to
`π i`. -/
theorem log_one_sub_inv {z : ℂ} (hz : 0 < z.im) :
    log (1 - z⁻¹) = log (1 - z) - log z + π * I := by
  have h₀ : z ≠ 0 := fun h => by simp [h] at hz
  have h₁ : 1 - z ≠ 0 := fun h => by simp [sub_eq_zero.1 h ▸ one_im] at hz
  have a₀ : 0 < arg z := (arg_nonneg_iff.2 hz.le).lt_of_ne' fun h => by
    rw [arg_eq_zero_iff] at h
    exact hz.ne' h.2
  have a₁ : arg (1 - z) < 0 := arg_neg_iff.2 (by simpa using hz)
  have he : exp (log (1 - z) - log z + π * I) = 1 - z⁻¹ := by
    rw [exp_add, exp_sub, exp_log h₁, exp_log h₀, exp_pi_mul_I]
    field_simp
    ring
  rw [← he, log_exp] <;> simp only [add_im, sub_im, log_im, mul_im, ofReal_re, ofReal_im, I_im,
    I_re, mul_one, mul_zero, add_zero]
  · linarith [neg_pi_lt_arg (1 - z), arg_le_pi z]
  · linarith

/-- The derivative of the Rogers dilogarithm off the two cuts. -/
theorem hasDerivAt_principal {z : ℂ} (hz : z ∈ slitPlane) (hz' : 1 - z ∈ slitPlane) :
    HasDerivAt principal (-(log (1 - z) / z + log z / (1 - z)) / 2) z := by
  have hs : HasDerivAt (fun u : ℂ => 1 - u) (-1) z := by
    simpa using (hasDerivAt_id z).const_sub 1
  have hd := hasDerivAt_dilog_of_one_sub_mem_slitPlane (slitPlane_ne_zero hz) hz'
  refine ((hd.add (((hasDerivAt_log hz).mul (hs.clog hz')).div_const 2)).sub_const
    ((π : ℂ) ^ 2 / 6)).congr_deriv ?_
  have := slitPlane_ne_zero hz
  have := slitPlane_ne_zero hz'
  field_simp
  ring

/-- The inversion formula `L(z) + L(1 / z) = (π i / 2) log z` in the upper half-plane. -/
theorem principal_add_principal_inv {z : ℂ} (hz : 0 < z.im) :
    principal z + principal z⁻¹ = π * I / 2 * log z := by
  set S := {z : ℂ | 0 < z.im}
  set f : ℂ → ℂ := fun w => principal w + principal w⁻¹ - π * I / 2 * log w with hf
  have hderiv : ∀ w ∈ S, HasDerivAt f 0 w := by
    intro w (hw : 0 < w.im)
    have h₀ : w ≠ 0 := fun h => by simp [h] at hw
    have hi : (w⁻¹).im < 0 := by
      rw [inv_im]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos hw) (normSq_pos.2 h₀)
    have m₀ : w ∈ slitPlane := Or.inr hw.ne'
    have m₁ : 1 - w ∈ slitPlane := Or.inr (by simpa using hw.ne')
    have m₂ : w⁻¹ ∈ slitPlane := Or.inr hi.ne
    have m₃ : 1 - w⁻¹ ∈ slitPlane := Or.inr (by simpa using hi.ne)
    refine (((hasDerivAt_principal m₀ m₁).add ((hasDerivAt_principal m₂ m₃).comp w
      (hasDerivAt_inv h₀))).sub ((hasDerivAt_log m₀).const_mul (π * I / 2))).congr_deriv ?_
    have h₁ := slitPlane_ne_zero m₁
    have h₃ : w - 1 ≠ 0 := fun h => h₁ (by linear_combination -h)
    rw [log_one_sub_inv hw, log_inv _ (slitPlane_arg_ne_pi m₀)]
    field_simp
    ring
  have e : exp (π * I / 3) = exp ((π / 3 : ℝ) * I) := congrArg exp (by push_cast; ring)
  have hω : exp (π * I / 3) ∈ S := by
    show 0 < (exp (π * I / 3)).im
    rw [e, exp_ofReal_mul_I_im, Real.sin_pi_div_three]
    positivity
  have hinv : (exp (π * I / 3))⁻¹ = 1 - exp (π * I / 3) := by
    have h := two_cos ((π / 3 : ℝ) : ℂ)
    rw [← ofReal_cos, Real.cos_pi_div_three, neg_mul, exp_neg, ← e] at h
    push_cast at h
    linear_combination -h
  have h := (isOpen_lt continuous_const continuous_im).is_const_of_deriv_eq_zero
    (convex_halfSpace_im_gt 0).isPreconnected
    (fun y hy => (hderiv y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (hderiv y hy).deriv) hz hω
  have h₁ := principal_add_principal_one_sub (z := exp (π * I / 3)) (Or.inr hω.ne')
    (Or.inr (by simpa using hω.ne'))
  have hl : log (exp (π * I / 3)) = π * I / 3 := log_exp (by simp; linarith [Real.pi_pos])
    (by simp; linarith [Real.pi_pos])
  simp only [hf, hinv, h₁, hl] at h
  linear_combination h - (π : ℂ) ^ 2 / 6 * I_sq

end FurtherTheory.FlattenedBlochGroup

end
