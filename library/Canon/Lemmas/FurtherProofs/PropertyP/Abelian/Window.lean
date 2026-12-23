/-
A window for the angles of two maps to the circle.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# A window for angles

A smooth function of an angle, with support between `-2 π` and `2 π`, whose values at the angles of
one number have the sum one.

## Main definitions

* `FurtherProofs.PropertyP.tent`: the function.

## Main results

* `FurtherProofs.PropertyP.abs_cos_le_norm_tent`: a twisted sum vanishes only for the twist `-1`.
* `FurtherProofs.PropertyP.exists_cos_bound`: products of cosines which do not vanish together.
-/

open scoped ContDiff
open Set Complex

noncomputable section

namespace FurtherProofs.PropertyP

/-- A smooth function with support between `-2 π` and `2 π`. -/
def tent (p : ℝ) : ℝ :=
  Real.smoothTransition (1 + p / (2 * Real.pi)) * Real.smoothTransition (1 - p / (2 * Real.pi))

theorem contDiff_tent : ContDiff ℝ ∞ tent :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem abs_lt_of_tent_ne_zero {p : ℝ} (hp : tent p ≠ 0) : |p| < 2 * Real.pi := by
  have h := Real.two_pi_pos
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hp
  have h3 : 0 < 1 + p / (2 * Real.pi) := not_le.1 fun h3 =>
    h1 (Real.smoothTransition.zero_of_nonpos h3)
  have h4 : 0 < 1 - p / (2 * Real.pi) := not_le.1 fun h3 =>
    h2 (Real.smoothTransition.zero_of_nonpos h3)
  have h5 : p / (2 * Real.pi) * (2 * Real.pi) = p := div_mul_cancel₀ p h.ne'
  rw [abs_lt]
  constructor <;> nlinarith

/-- The smooth transition is odd about its middle. -/
theorem smoothTransition_add (x : ℝ) :
    Real.smoothTransition x + Real.smoothTransition (1 - x) = 1 := by
  have h := Real.smoothTransition.pos_denom x
  rw [Real.smoothTransition, Real.smoothTransition, sub_sub_cancel,
    add_comm (expNegInvGlue (1 - x)), ← add_div, div_self h.ne']

theorem tent_add {p : ℝ} (hp : p ∈ Icc 0 (2 * Real.pi)) : tent p + tent (p - 2 * Real.pi) = 1 := by
  have h := Real.two_pi_pos
  have h1 : 0 ≤ p / (2 * Real.pi) := div_nonneg hp.1 h.le
  have h2 : p / (2 * Real.pi) ≤ 1 := (div_le_one h).2 hp.2
  have h3 : (p - 2 * Real.pi) / (2 * Real.pi) = p / (2 * Real.pi) - 1 := by
    rw [sub_div, div_self h.ne']
  rw [tent, tent, h3, Real.smoothTransition.one_of_one_le (by linarith), one_mul,
    Real.smoothTransition.one_of_one_le (x := 1 - (_ - 1)) (by linarith), mul_one,
    add_sub_cancel, add_comm, smoothTransition_add]

theorem tent_nonneg (p : ℝ) : 0 ≤ tent p :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

/-- **A twisted sum of the window** vanishes only for the twist `-1`. -/
theorem abs_cos_le_norm_tent {p : ℝ} (hp : p ∈ Icc 0 (2 * Real.pi)) (t : ℝ) :
    |Real.cos (Real.pi * t)| ≤
      ‖(tent p : ℂ) + tent (p - 2 * Real.pi) * exp ((2 * Real.pi * t : ℝ) * I)‖ := by
  have h1 := tent_add hp
  have h2 := tent_nonneg p
  have h3 := tent_nonneg (p - 2 * Real.pi)
  generalize tent p = s at *
  generalize tent (p - 2 * Real.pi) = r at *
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |> abs_le.2
  rw [← normSq_eq_norm_sq, exp_mul_I, normSq_apply]
  simp only [← ofReal_cos, ← ofReal_sin, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re,
    I_im]
  have h4 : Real.cos (2 * Real.pi * t) = 2 * Real.cos (Real.pi * t) ^ 2 - 1 := by
    rw [mul_assoc, Real.cos_two_mul]
  have h5 := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  obtain rfl : s = 1 - r := by linarith
  generalize Real.cos (2 * Real.pi * t) = C at *
  generalize Real.sin (2 * Real.pi * t) = S at *
  have h6 : C ≤ 1 := by nlinarith [sq_nonneg S]
  nlinarith [mul_nonneg h3 h2, mul_nonneg (sub_nonneg.2 h6) (sq_nonneg (1 - 2 * r))]

theorem abs_cos_add_int (x : ℝ) (n : ℤ) :
    |Real.cos (Real.pi * (x + n))| = |Real.cos (Real.pi * x)| := by
  rw [mul_add, mul_comm Real.pi (n : ℝ), Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg,
    abs_one, one_zpow, one_mul]

theorem exists_int_of_cos_eq_zero {x : ℝ} (h : |Real.cos (Real.pi * x)| = 0) :
    ∃ k : ℤ, 2 * x = 2 * k + 1 := by
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 (abs_eq_zero.1 h)
  exact ⟨k, by
    have h1 : Real.pi * (2 * x) = Real.pi * (2 * k + 1) := by linarith
    exact mul_left_cancel₀ Real.pi_ne_zero h1⟩

/-- Three products of cosines do not vanish together. -/
theorem exists_cos_bound : ∃ δ > 0, ∀ s t : ℝ,
    δ ≤ |Real.cos (Real.pi * t)| * |Real.cos (Real.pi * (2 * s + t))| ∨
    δ ≤ |Real.cos (Real.pi * s)| * |Real.cos (Real.pi * (2 * t + s))| ∨
    δ ≤ |Real.cos (Real.pi * (s - t))| * |Real.cos (Real.pi * (s + t))| := by
  let F : ℝ × ℝ → ℝ := fun z =>
    |Real.cos (Real.pi * z.2)| * |Real.cos (Real.pi * (2 * z.1 + z.2))| +
    |Real.cos (Real.pi * z.1)| * |Real.cos (Real.pi * (2 * z.2 + z.1))| +
    |Real.cos (Real.pi * (z.1 - z.2))| * |Real.cos (Real.pi * (z.1 + z.2))|
  have hF : Continuous F := by fun_prop
  have hper : ∀ (s t : ℝ) (m n : ℤ), F (s + m, t + n) = F (s, t) := fun s t m n => by
    have h1 := abs_cos_add_int t n
    have h2 := abs_cos_add_int (2 * s + t) (2 * m + n)
    have h3 := abs_cos_add_int s m
    have h4 := abs_cos_add_int (2 * t + s) (2 * n + m)
    have h5 := abs_cos_add_int (s - t) (m - n)
    have h6 := abs_cos_add_int (s + t) (m + n)
    push_cast at h2 h4 h5 h6
    simp only [F]
    rw [h1, h3, ← h2, ← h4, ← h5, ← h6]
    ring_nf
  have hpos : ∀ z, 0 < F z := fun z => by
    by_contra! h
    have h1 := mul_nonneg (abs_nonneg (Real.cos (Real.pi * z.2)))
      (abs_nonneg (Real.cos (Real.pi * (2 * z.1 + z.2))))
    have h2 := mul_nonneg (abs_nonneg (Real.cos (Real.pi * z.1)))
      (abs_nonneg (Real.cos (Real.pi * (2 * z.2 + z.1))))
    have h3 := mul_nonneg (abs_nonneg (Real.cos (Real.pi * (z.1 - z.2))))
      (abs_nonneg (Real.cos (Real.pi * (z.1 + z.2))))
    have h4 : |Real.cos (Real.pi * z.2)| * |Real.cos (Real.pi * (2 * z.1 + z.2))| = 0 := by
      simp only [F] at h
      linarith
    have h5 : |Real.cos (Real.pi * z.1)| * |Real.cos (Real.pi * (2 * z.2 + z.1))| = 0 := by
      simp only [F] at h
      linarith
    have h6 : |Real.cos (Real.pi * (z.1 - z.2))| * |Real.cos (Real.pi * (z.1 + z.2))| = 0 := by
      simp only [F] at h
      linarith
    have key : ∀ a b : ℤ, (2 * a : ℝ) = 2 * b + 1 → False := fun a b h => by
      have h1 : 2 * a = 2 * b + 1 := by exact_mod_cast h
      omega
    rcases mul_eq_zero.1 h4 with h4 | h4 <;> rcases mul_eq_zero.1 h5 with h5 | h5 <;>
      rcases mul_eq_zero.1 h6 with h6 | h6 <;> obtain ⟨k, hk⟩ := exists_int_of_cos_eq_zero h4 <;>
      obtain ⟨m, hm⟩ := exists_int_of_cos_eq_zero h5 <;>
      obtain ⟨n, hn⟩ := exists_int_of_cos_eq_zero h6
    · exact key (m - k) n (by push_cast; linarith)
    · exact key (m + k + 1) n (by push_cast; linarith)
    · exact key (m - 3 * k - 1) n (by push_cast; linarith)
    · exact key (m - k) n (by push_cast; linarith)
    · exact key (3 * m - k + 1) n (by push_cast; linarith)
    · exact key (k - m) n (by push_cast; linarith)
    · exact key (k - m) n (by push_cast; linarith)
    · exact key (k + m + 1) (3 * n + 1) (by push_cast; linarith)
  obtain ⟨δ, hδ, h⟩ := (isCompact_Icc (a := (0 : ℝ × ℝ)) (b := 1)).exists_forall_le'
    hF.continuousOn fun z _ => hpos z
  refine ⟨δ / 3, by positivity, fun s t => ?_⟩
  have h1 : δ ≤ F (s, t) := by
    rw [← hper s t (-⌊s⌋) (-⌊t⌋)]
    push_cast
    rw [← sub_eq_add_neg, ← sub_eq_add_neg]
    exact h (Int.fract s, Int.fract t) ⟨⟨Int.fract_nonneg s, Int.fract_nonneg t⟩,
      (Int.fract_lt_one s).le, (Int.fract_lt_one t).le⟩
  by_contra! h2
  simp only [F] at h1
  linarith [h2.1, h2.2.1, h2.2.2]

end FurtherProofs.PropertyP
