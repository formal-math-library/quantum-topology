/-
Two closed plane curves on the unit circle of the complex numbers: the round circle and the
figure-eight curve.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The round circle and the figure-eight curve

Elementary facts about two closed curves `Circle → ℝ × ℝ`, for use in examples of knot diagrams:

* `ShadowCurve.round z = (Re z, Im z)`, the unit circle, an injective curve;
* `ShadowCurve.eight z = (Im z, Re z * Im z)`, the figure-eight curve
  `t ↦ (sin t, sin t cos t)`, which passes through the origin twice, at the parameters `0` and `π`,
  with the perpendicular velocities `(1, 1)` and `(-1, 1)`, and has no other multiple point.
-/

namespace ShadowCurve

open scoped ContDiff

open Real

/-- The points `1 = e^{0}` and `-1 = e^{iπ}` of the unit circle are distinct. -/
theorem exp_zero_ne_exp_pi : Circle.exp 0 ≠ Circle.exp π := by
  intro h
  have h' := congrArg (fun z : Circle => (z : ℂ).re) h
  simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, cos_zero, cos_pi] at h'
  norm_num at h'

/-- A point of the unit circle with vanishing imaginary part is `1` or `-1`. -/
theorem eq_exp_zero_or_exp_pi {z : Circle} (h : (z : ℂ).im = 0) :
    z = Circle.exp 0 ∨ z = Circle.exp π := by
  have hn := Circle.normSq_coe z
  rw [Complex.normSq_apply, h, mul_zero, add_zero] at hn
  have hre : (z : ℂ).re = 1 ∨ (z : ℂ).re = -1 := by
    have : ((z : ℂ).re - 1) * ((z : ℂ).re + 1) = 0 := by linear_combination hn
    rcases mul_eq_zero.1 this with h1 | h1
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases hre with h1 | h1
  · refine Or.inl (Circle.ext (Complex.ext ?_ ?_))
    · rw [h1, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, cos_zero]
    · rw [h, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, sin_zero]
  · refine Or.inr (Circle.ext (Complex.ext ?_ ?_))
    · rw [h1, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, cos_pi]
    · rw [h, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, sin_pi]

/-! ### The round circle -/

/-- The unit circle of the plane, `z ↦ (Re z, Im z)`. -/
def round (z : Circle) : ℝ × ℝ := ((z : ℂ).re, (z : ℂ).im)

theorem round_exp (t : ℝ) : round (Circle.exp t) = (cos t, sin t) := by
  simp only [round, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem round_injective : Function.Injective round := fun _ _ h =>
  Circle.ext (Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

theorem hasDerivAt_round (t : ℝ) :
    HasDerivAt (fun t => round (Circle.exp t)) (-sin t, cos t) t := by
  rw [show (fun t => round (Circle.exp t)) = fun t => (cos t, sin t) from funext round_exp]
  exact (hasDerivAt_cos t).prodMk (hasDerivAt_sin t)

theorem deriv_round (t : ℝ) : deriv (fun t => round (Circle.exp t)) t = (-sin t, cos t) :=
  (hasDerivAt_round t).deriv

theorem contDiff_round : ContDiff ℝ ∞ fun t => round (Circle.exp t) := by
  rw [show (fun t => round (Circle.exp t)) = fun t => (cos t, sin t) from funext round_exp]
  fun_prop

theorem deriv_round_ne_zero (t : ℝ) : deriv (fun t => round (Circle.exp t)) t ≠ 0 := by
  rw [deriv_round]
  intro h
  have h0 := congrArg Prod.fst h
  have h1 := congrArg Prod.snd h
  simp only [Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h0 h1
  have := sin_sq_add_cos_sq t
  rw [h0, h1] at this
  norm_num at this

theorem round_double (z w v : Circle) (h₁ : round z = round w) (_ : round z = round v) :
    z = w ∨ z = v ∨ w = v :=
  Or.inl (round_injective h₁)

theorem round_transversal (t s : ℝ) (hts : Circle.exp t ≠ Circle.exp s)
    (h : round (Circle.exp t) = round (Circle.exp s)) :
    (deriv (fun t => round (Circle.exp t)) t).1 * (deriv (fun t => round (Circle.exp t)) s).2 -
      (deriv (fun t => round (Circle.exp t)) t).2 *
        (deriv (fun t => round (Circle.exp t)) s).1 ≠ 0 :=
  absurd (round_injective h) hts

/-! ### The figure-eight curve -/

/-- The figure-eight curve `z ↦ (Im z, Re z * Im z)`, that is `t ↦ (sin t, sin t cos t)`. -/
def eight (z : Circle) : ℝ × ℝ := ((z : ℂ).im, (z : ℂ).re * (z : ℂ).im)

theorem eight_exp (t : ℝ) : eight (Circle.exp t) = (sin t, cos t * sin t) := by
  simp only [eight, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem hasDerivAt_eight (t : ℝ) :
    HasDerivAt (fun t => eight (Circle.exp t)) (cos t, cos t * cos t - sin t * sin t) t := by
  rw [show (fun t => eight (Circle.exp t)) = fun t => (sin t, cos t * sin t) from funext eight_exp]
  refine ((hasDerivAt_sin t).prodMk ((hasDerivAt_cos t).mul (hasDerivAt_sin t))).congr_deriv ?_
  simp only [Prod.mk.injEq, true_and]
  ring

theorem deriv_eight (t : ℝ) :
    deriv (fun t => eight (Circle.exp t)) t = (cos t, cos t * cos t - sin t * sin t) :=
  (hasDerivAt_eight t).deriv

theorem contDiff_eight : ContDiff ℝ ∞ fun t => eight (Circle.exp t) := by
  rw [show (fun t => eight (Circle.exp t)) = fun t => (sin t, cos t * sin t) from funext eight_exp]
  fun_prop

theorem deriv_eight_ne_zero (t : ℝ) : deriv (fun t => eight (Circle.exp t)) t ≠ 0 := by
  rw [deriv_eight]
  intro h
  have h0 := congrArg Prod.fst h
  have h1 := congrArg Prod.snd h
  simp only [Prod.fst_zero, Prod.snd_zero] at h0 h1
  have := sin_sq_add_cos_sq t
  rw [h0] at h1 this
  nlinarith

/-- The fibres of the figure-eight curve: two points have the same image exactly when they are
equal or both lie on the real axis (both are `1` or `-1`, which go to the origin). -/
theorem eight_eq_iff {z w : Circle} :
    eight z = eight w ↔ z = w ∨ ((z : ℂ).im = 0 ∧ (w : ℂ).im = 0) := by
  constructor
  · intro h
    have h0 : (z : ℂ).im = (w : ℂ).im := congrArg Prod.fst h
    have h1 : (z : ℂ).re * (z : ℂ).im = (w : ℂ).re * (w : ℂ).im := congrArg Prod.snd h
    by_cases hz : (z : ℂ).im = 0
    · exact Or.inr ⟨hz, h0 ▸ hz⟩
    · rw [← h0] at h1
      exact Or.inl (Circle.ext (Complex.ext (mul_right_cancel₀ hz h1) h0))
  · rintro (rfl | ⟨hz, hw⟩)
    · rfl
    · simp only [eight, hz, hw, mul_zero]

theorem eight_double (z w v : Circle) (h₁ : eight z = eight w) (h₂ : eight z = eight v) :
    z = w ∨ z = v ∨ w = v := by
  rcases eight_eq_iff.1 h₁ with h | ⟨hz, hw⟩
  · exact Or.inl h
  rcases eight_eq_iff.1 h₂ with h | ⟨-, hv⟩
  · exact Or.inr (Or.inl h)
  rcases eq_exp_zero_or_exp_pi hz with rfl | rfl <;>
    rcases eq_exp_zero_or_exp_pi hw with rfl | rfl <;>
    rcases eq_exp_zero_or_exp_pi hv with rfl | rfl <;> simp

theorem eight_transversal (t s : ℝ) (hts : Circle.exp t ≠ Circle.exp s)
    (h : eight (Circle.exp t) = eight (Circle.exp s)) :
    (deriv (fun t => eight (Circle.exp t)) t).1 * (deriv (fun t => eight (Circle.exp t)) s).2 -
      (deriv (fun t => eight (Circle.exp t)) t).2 *
        (deriv (fun t => eight (Circle.exp t)) s).1 ≠ 0 := by
  rcases eight_eq_iff.1 h with h' | ⟨ht, hs⟩
  · exact absurd h' hts
  simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at ht hs
  have hct : cos t * cos t = 1 := by nlinarith [sin_sq_add_cos_sq t]
  have hcs : cos s * cos s = 1 := by nlinarith [sin_sq_add_cos_sq s]
  have hne : cos t ≠ cos s := fun hc => hts (Circle.ext (Complex.ext
    (by simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, hc])
    (by simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, ht, hs])))
  rw [deriv_eight, deriv_eight]
  simp only [ht, hs, hct, hcs, mul_zero, sub_zero, mul_one, one_mul]
  exact sub_ne_zero.2 hne

theorem eight_exp_zero : eight (Circle.exp 0) = (0, 0) := by
  rw [eight_exp, sin_zero, mul_zero]

theorem eight_exp_pi : eight (Circle.exp π) = (0, 0) := by
  rw [eight_exp, sin_pi, mul_zero]

theorem deriv_eight_zero : deriv (fun t => eight (Circle.exp t)) 0 = (1, 1) := by
  rw [deriv_eight, cos_zero, sin_zero]
  norm_num

theorem deriv_eight_pi : deriv (fun t => eight (Circle.exp t)) π = (-1, 1) := by
  rw [deriv_eight, cos_pi, sin_pi]
  norm_num

/-- The points of the circle that the figure-eight curve sends where it sends another point are
`1` and `-1`. -/
theorem exists_ne_eight_eq_iff {z : Circle} :
    (∃ w, w ≠ z ∧ eight w = eight z) ↔ z = Circle.exp 0 ∨ z = Circle.exp π := by
  constructor
  · rintro ⟨w, hw, h⟩
    rcases eight_eq_iff.1 h with h' | ⟨-, hz⟩
    · exact absurd h' hw
    · exact eq_exp_zero_or_exp_pi hz
  · rintro (rfl | rfl)
    · exact ⟨Circle.exp π, exp_zero_ne_exp_pi.symm, eight_exp_pi.trans eight_exp_zero.symm⟩
    · exact ⟨Circle.exp 0, exp_zero_ne_exp_pi, eight_exp_zero.trans eight_exp_pi.symm⟩

/-- Of the two points over the origin, the choice of one, `c`, is a choice of one of every two
points with the same image. -/
theorem eight_over_iff {c : Circle} (hc : (c : ℂ).im = 0) (z w : Circle) (hzw : z ≠ w)
    (h : eight z = eight w) : z ∈ ({c} : Set Circle) ↔ w ∉ ({c} : Set Circle) := by
  rcases eight_eq_iff.1 h with h' | ⟨hz, hw⟩
  · exact absurd h' hzw
  simp only [Set.mem_singleton_iff]
  have h01 := exp_zero_ne_exp_pi
  rcases eq_exp_zero_or_exp_pi hz with rfl | rfl <;>
    rcases eq_exp_zero_or_exp_pi hw with rfl | rfl <;>
    rcases eq_exp_zero_or_exp_pi hc with rfl | rfl <;>
    first
      | exact absurd rfl hzw
      | exact ⟨fun _ => h01.symm, fun _ => rfl⟩
      | exact ⟨fun _ => h01, fun _ => rfl⟩
      | exact ⟨fun h0 => absurd h0 h01, fun h0 => absurd rfl h0⟩
      | exact ⟨fun h0 => absurd h0 h01.symm, fun h0 => absurd rfl h0⟩

theorem eight_over_subset {c : Circle} (hc : (c : ℂ).im = 0) (z : Circle)
    (hz : z ∈ ({c} : Set Circle)) : ∃ w, w ≠ z ∧ eight w = eight z := by
  rw [Set.mem_singleton_iff] at hz
  subst hz
  exact exists_ne_eight_eq_iff.2 (eq_exp_zero_or_exp_pi hc)

theorem im_exp_zero : ((Circle.exp 0 : Circle) : ℂ).im = 0 := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, sin_zero]

theorem im_exp_pi : ((Circle.exp π : Circle) : ℂ).im = 0 := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, sin_pi]

end ShadowCurve
