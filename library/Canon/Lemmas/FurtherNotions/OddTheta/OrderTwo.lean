/-
Entire functions with the periods of the square of a theta function.
-/
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.AddCircle

/-!
# Theta functions of order two

The square of a theta function of the square lattice has the period `1`, and a shift by `i`
multiplies it by an exponential.  The entire functions with these properties form a plane: two
Fourier coefficients determine them.

## Main results

* `FurtherNotions.IsOrderTwo.eq_const_mul`: those that vanish at `0` are the multiples of one.
-/

noncomputable section

open scoped Real

namespace FurtherNotions

/-- The entire function `h` has the periods of the square of a theta function. -/
structure IsOrderTwo (h : ℂ → ℂ) : Prop where
  /-- It is entire. -/
  differentiable : Differentiable ℂ h
  /-- It has the period `1`. -/
  add_one : ∀ z, h (z + 1) = h z
  /-- The shift by `i` multiplies it by an exponential. -/
  add_I : ∀ z, h (z + Complex.I) = Complex.exp (-2 * π * Complex.I * (Complex.I + 2 * z)) * h z

/-- A continuous function of period one whose Fourier coefficients vanish is zero. -/
private theorem eq_zero_of_forall_integral {f : ℝ → ℂ} (hf : Continuous f)
    (h1 : Function.Periodic f 1)
    (h0 : ∀ n : ℤ, ∫ x in (0 : ℝ)..1, Complex.exp (-(2 * π * Complex.I * n * x)) * f x = 0) :
    f = 0 := by
  let F : C(AddCircle (1 : ℝ), ℂ) := ⟨h1.lift, continuous_coinduced_dom.2 hf⟩
  have hF : fourierCoeff F = 0 := by
    funext n
    refine (fourierCoeff_eq_intervalIntegral F n 0).trans ?_
    rw [zero_add, one_div_one, one_smul, Pi.zero_apply, ← h0 n]
    refine intervalIntegral.integral_congr fun x _ => ?_
    have h2 : F (x : AddCircle (1 : ℝ)) = f x := rfl
    simp only [h2, fourier_coe_apply, smul_eq_mul]
    congr 2
    push_cast
    ring
  funext x
  have h2 := has_pointwise_sum_fourier_series_of_summable (f := F) (hF ▸ summable_zero) x
  rw [hF] at h2
  exact h2.unique (by simp)

namespace IsOrderTwo

/-- The Fourier coefficient of `h` at `n`. -/
def coeff (h : ℂ → ℂ) (n : ℤ) : ℂ :=
  ∫ x in (0 : ℝ)..1, Complex.exp (-(2 * π * Complex.I * n * x)) * h x

variable {h f g : ℂ → ℂ}

/-- The coefficient can be taken on every horizontal line. -/
theorem integral_line (hh : IsOrderTwo h) (n : ℤ) (y : ℝ) : ∫ x in (0 : ℝ)..1,
    Complex.exp (-(2 * π * Complex.I * n * (x + y * Complex.I))) * h (x + y * Complex.I) =
      coeff h n := by
  have hd := hh.differentiable
  have h1 : ∀ z, Complex.exp (-(2 * π * Complex.I * n * (z + 1))) * h (z + 1) =
      Complex.exp (-(2 * π * Complex.I * n * z)) * h z := fun z => by
    have h3 : -(2 * π * Complex.I * n * (z + 1)) =
        -(2 * π * Complex.I * n * z) + (-n : ℤ) * (2 * π * Complex.I) := by
      push_cast
      ring
    rw [hh.add_one, h3, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have h2 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (fun z => Complex.exp (-(2 * π * Complex.I * n * z)) * h z) 0 (1 + y * Complex.I)
    (by fun_prop : Differentiable ℂ _).differentiableOn
  have h3 (t : ℝ) := h1 (t * Complex.I)
  simp only [add_comm _ (1 : ℂ)] at h3
  simp [h3] at h2
  exact (sub_eq_zero.1 h2).symm

/-- A coefficient determines the next but one. -/
theorem coeff_eq (hh : IsOrderTwo h) (n : ℤ) :
    coeff h n = Complex.exp (2 * π * (n + 1)) * coeff h (n + 2) := by
  rw [← hh.integral_line n 1, coeff, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [Complex.ofReal_one, one_mul, hh.add_I, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  linear_combination -(2 * π * n + 2 * π) * Complex.I_sq

/-- The function is zero if two coefficients are. -/
theorem eq_zero (hh : IsOrderTwo h) (h0 : coeff h 0 = 0) (h1 : coeff h 1 = 0) : h = 0 := by
  have h2 (n : ℤ) : coeff h n = 0 ∧ coeff h (n + 1) = 0 := by
    induction n with
    | zero => exact ⟨h0, h1⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have h3 := hh.coeff_eq n
      rw [ih.1, eq_comm, mul_eq_zero, or_iff_right (Complex.exp_ne_zero _)] at h3
      rwa [add_assoc, one_add_one_eq_two]
    | pred n ih =>
      refine ⟨?_, by rw [sub_add_cancel]; exact ih.1⟩
      rw [hh.coeff_eq, show -(n : ℤ) - 1 + 2 = -n + 1 by ring, ih.2, mul_zero]
  funext z
  have h5 := eq_zero_of_forall_integral (f := fun x => h (x + z.im * Complex.I))
    (hh.differentiable.continuous.comp (by fun_prop)) (fun x => ?_) fun n => ?_
  · simpa using congrFun h5 z.re
  · push_cast
    rw [add_right_comm, hh.add_one]
  · have h6 := (hh.integral_line n z.im).trans (h2 n).1
    have h7 (x : ℝ) : Complex.exp (-(2 * π * Complex.I * n * (x + z.im * Complex.I))) =
        Complex.exp (2 * π * n * z.im) * Complex.exp (-(2 * π * Complex.I * n * x)) := by
      rw [← Complex.exp_add]
      congr 1
      linear_combination -(2 * π * n * z.im) * Complex.I_sq
    simp only [h7, mul_assoc (Complex.exp _), intervalIntegral.integral_const_mul] at h6
    exact (mul_eq_zero.1 h6).resolve_left (Complex.exp_ne_zero _)

/-- Sums and multiples have the periods too. -/
theorem linear (hh : IsOrderTwo h) (hf : IsOrderTwo f) (hg : IsOrderTwo g) (a b c : ℂ) :
    IsOrderTwo fun z => a * h z + b * f z + c * g z where
  differentiable := by
    have h1 := hh.differentiable
    have h2 := hf.differentiable
    have h3 := hg.differentiable
    fun_prop
  add_one z := by rw [hh.add_one, hf.add_one, hg.add_one]
  add_I z := by
    rw [hh.add_I, hf.add_I, hg.add_I]
    ring

/-- The coefficients of a sum of multiples. -/
theorem coeff_linear (hh : IsOrderTwo h) (hf : IsOrderTwo f) (hg : IsOrderTwo g) (a b c : ℂ)
    (n : ℤ) : coeff (fun z => a * h z + b * f z + c * g z) n =
      a * coeff h n + b * coeff f n + c * coeff g n := by
  have h1 {k : ℂ → ℂ} (hk : IsOrderTwo k) : IntervalIntegrable
      (fun x : ℝ => Complex.exp (-(2 * π * Complex.I * n * x)) * k x) MeasureTheory.volume 0 1 := by
    have := hk.differentiable.continuous
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  simp only [coeff, ← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_add ((h1 hh).const_mul a) ((h1 hf).const_mul b),
    ← intervalIntegral.integral_add (((h1 hh).const_mul a).add ((h1 hf).const_mul b))
      ((h1 hg).const_mul c)]
  refine intervalIntegral.integral_congr fun x _ => ?_
  ring

/-- **The functions of order two that vanish at `0`** are multiples of one, as there is a function
that does not. -/
theorem eq_const_mul (hh : IsOrderTwo h) (hf : IsOrderTwo f) (hg : IsOrderTwo g) (h0 : h 0 = 0)
    (f0 : f 0 = 0) (f1 : f ≠ 0) (g0 : g 0 ≠ 0) : ∃ c : ℂ, ∀ z, h z = c * f z := by
  have h1 : ∀ a b c, a * coeff h 0 + b * coeff f 0 + c * coeff g 0 = 0 →
      a * coeff h 1 + b * coeff f 1 + c * coeff g 1 = 0 → ∀ z, a * h z + b * f z + c * g z = 0 :=
    fun a b c h1 h2 z => congrFun ((hh.linear hf hg a b c).eq_zero
      ((hh.coeff_linear hf hg a b c 0).trans h1) ((hh.coeff_linear hf hg a b c 1).trans h2)) z
  have h2 : coeff h 0 * coeff f 1 - coeff h 1 * coeff f 0 = 0 := by
    have h2 := h1 (coeff f 0 * coeff g 1 - coeff f 1 * coeff g 0)
      (coeff g 0 * coeff h 1 - coeff g 1 * coeff h 0)
      (coeff h 0 * coeff f 1 - coeff h 1 * coeff f 0) (by ring) (by ring) 0
    rw [h0, f0, mul_zero, mul_zero, zero_add, zero_add] at h2
    exact (mul_eq_zero.1 h2).resolve_right g0
  have h3 : coeff f 0 ≠ 0 ∨ coeff f 1 ≠ 0 := by
    by_contra! h3
    exact f1 (hf.eq_zero h3.1 h3.2)
  obtain h3 | h3 := h3
  · refine ⟨coeff h 0 / coeff f 0, fun z => ?_⟩
    have h4 := h1 (coeff f 0) (-coeff h 0) 0 (by ring) (by linear_combination -h2) z
    field_simp
    linear_combination h4
  · refine ⟨coeff h 1 / coeff f 1, fun z => ?_⟩
    have h4 := h1 (coeff f 1) (-coeff h 1) 0 (by linear_combination h2) (by ring) z
    field_simp
    linear_combination h4

end IsOrderTwo

end FurtherNotions

end
