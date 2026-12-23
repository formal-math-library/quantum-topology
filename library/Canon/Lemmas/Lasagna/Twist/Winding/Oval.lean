/-
The oval of the plane picture, as a parametrised circle.
-/
import Canon.Lemmas.Lasagna.Twist.Winding.BandLevel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The oval of the band

At the time `0` the band has, besides the line, an oval about the point `1`.  There the bump is
`1 - y²`, so the oval is `8 y² = x (√7 - 1 - x) (x + 1 + √7)` and it is run through, counter to
the clock, by an explicit curve whose velocity is the turned gradient of the band.

## Main results

* `Lasagna.Winding.fderiv_bandLevel_ovalPoint`: the gradient along the oval.
* `Lasagna.Winding.mem_range_ovalPoint_iff`: the points of the oval.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Lasagna.Winding

/-- Half the width of the oval. -/
def ovalRadius : ℝ := (Real.sqrt 7 - 1) / 2

/-- The first coordinate of the oval at an angle. -/
def ovalRe (θ : ℝ) : ℝ := ovalRadius * (1 - Real.cos θ)

/-- The factor that bends a circle to the oval. -/
def ovalStretch (θ : ℝ) : ℝ := Real.sqrt ((ovalRe θ + 1 + Real.sqrt 7) / 8)

/-- The oval, counter to the clock from its left end. -/
def ovalPoint (θ : ℝ) : ℂ :=
  (ovalRe θ : ℂ) + ((-(ovalRadius * Real.sin θ * ovalStretch θ) : ℝ) : ℂ) * Complex.I

/-- The first coordinate of a point of the oval. -/
theorem re_ovalPoint (θ : ℝ) : (ovalPoint θ).re = ovalRe θ := by simp [ovalPoint]

/-- The height of a point of the oval. -/
theorem im_ovalPoint (θ : ℝ) :
    (ovalPoint θ).im = -(ovalRadius * Real.sin θ * ovalStretch θ) := by
  simp [ovalPoint, Complex.sin_ofReal_re]

/-- The oval has positive width. -/
theorem ovalRadius_pos : 0 < ovalRadius := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 7 by norm_num)
  have h0 := Real.sqrt_nonneg (7 : ℝ)
  simp only [ovalRadius]
  nlinarith

/-- The first coordinate runs between the two roots. -/
theorem ovalRe_mem (θ : ℝ) : ovalRe θ ∈ Icc 0 (2 * ovalRadius) := by
  have h1 := Real.neg_one_le_cos θ
  have h2 := Real.cos_le_one θ
  have h := ovalRadius_pos
  simp only [ovalRe]
  constructor <;> nlinarith

/-- The radicand of the stretch is positive. -/
theorem ovalStretch_arg_pos (θ : ℝ) : 0 < (ovalRe θ + 1 + Real.sqrt 7) / 8 := by
  linarith [(ovalRe_mem θ).1, Real.sqrt_nonneg (7 : ℝ)]

/-- The stretch is positive. -/
theorem ovalStretch_pos (θ : ℝ) : 0 < ovalStretch θ := Real.sqrt_pos.2 (ovalStretch_arg_pos θ)

/-- The oval is smooth. -/
theorem contDiff_ovalPoint : ContDiff ℝ ∞ ovalPoint := by
  have hr : ContDiff ℝ ∞ ovalRe := contDiff_const.mul (contDiff_const.sub Real.contDiff_cos)
  have hs : ContDiff ℝ ∞ ovalStretch :=
    (((hr.add contDiff_const).add contDiff_const).div_const _).sqrt
      fun θ => (ovalStretch_arg_pos θ).ne'
  exact (Complex.ofRealCLM.contDiff.comp hr).add ((Complex.ofRealCLM.contDiff.comp
    ((contDiff_const.mul Real.contDiff_sin).mul hs).neg).mul contDiff_const)

/-- The oval closes up after a turn. -/
theorem periodic_ovalPoint : Function.Periodic ovalPoint (2 * Real.pi) := fun θ => by
  simp [ovalPoint, ovalStretch, ovalRe, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Right of `0` the cubic is at least `24/5`. -/
theorem le_cubic {x : ℝ} (hx : 0 ≤ x) : 24 / 5 ≤ cubic x := by
  simp only [cubic]
  nlinarith [mul_nonneg (sq_nonneg (x - 9 / 10)) (show (0 : ℝ) ≤ x + 19 / 5 from add_nonneg hx
      (by norm_num))]

/-- The cubic by its three roots at the level `8`. -/
theorem cubic_eq (x : ℝ) :
    cubic x = 8 - x * (2 * ovalRadius - x) * (x + 1 + Real.sqrt 7) := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 7 by norm_num)
  simp only [cubic, ovalRadius]
  linear_combination x * h

/-- The equation of the oval. -/
theorem cubic_ovalPoint (θ : ℝ) :
    cubic (ovalPoint θ).re = 8 * (1 - (ovalPoint θ).im ^ 2) := by
  have hs : ovalStretch θ ^ 2 = (ovalRe θ + 1 + Real.sqrt 7) / 8 :=
    Real.sq_sqrt (ovalStretch_arg_pos θ).le
  rw [re_ovalPoint, im_ovalPoint, cubic_eq]
  have hre : ovalRe θ = ovalRadius * (1 - Real.cos θ) := rfl
  have hsc := Real.sin_sq_add_cos_sq θ
  linear_combination 8 * ovalRadius ^ 2 * Real.sin θ ^ 2 * hs +
    ovalRadius ^ 2 * (ovalRe θ + 1 + Real.sqrt 7) * hsc -
    (ovalRe θ + 1 + Real.sqrt 7) * (ovalRadius * (1 + Real.cos θ) - ovalRe θ) * hre

/-- The height of the oval stays in the part where the bump is a parabola. -/
theorem one_tenth_lt (θ : ℝ) : 1 / 10 < 1 - (ovalPoint θ).im ^ 2 := by
  have h := cubic_ovalPoint θ
  have h1 := le_cubic (x := (ovalPoint θ).re) (by rw [re_ovalPoint]; exact (ovalRe_mem θ).1)
  linarith

/-- The oval lies in the level `8`. -/
theorem bandLevel_ovalPoint (θ : ℝ) : bandLevel 0 (ovalPoint θ) = 0 := by
  rw [bandLevel, heightBump_eq (one_tenth_lt θ).le, cubic_ovalPoint]
  ring

/-- **The gradient of the band along the oval is the velocity, turned.** -/
theorem fderiv_bandLevel_ovalPoint (θ : ℝ) (u : ℂ) :
    fderiv ℝ (bandLevel 0) (ovalPoint θ) u = 16 * ovalStretch θ *
      (u.re * (deriv ovalPoint θ).im - u.im * (deriv ovalPoint θ).re) := by
  have hR := ovalStretch_pos θ
  have hs : ovalStretch θ ^ 2 = (ovalRe θ + 1 + Real.sqrt 7) / 8 :=
    Real.sq_sqrt (ovalStretch_arg_pos θ).le
  have hre : HasDerivAt ovalRe (ovalRadius * Real.sin θ) θ := by
    refine (((Real.hasDerivAt_cos θ).const_sub 1).const_mul ovalRadius).congr_deriv ?_
    ring
  have hst : HasDerivAt ovalStretch
      (ovalRadius * Real.sin θ / 8 / (2 * ovalStretch θ)) θ :=
    ((((hre.add_const 1).add_const (Real.sqrt 7)).div_const 8).sqrt (ovalStretch_arg_pos θ).ne')
  have him : HasDerivAt (fun t => -(ovalRadius * Real.sin t * ovalStretch t))
      (-(ovalRadius * Real.cos θ * ovalStretch θ +
        ovalRadius * Real.sin θ * (ovalRadius * Real.sin θ / 8 / (2 * ovalStretch θ)))) θ :=
    (((Real.hasDerivAt_sin θ).const_mul ovalRadius).mul hst).neg
  have hγ : HasDerivAt ovalPoint _ θ :=
    hre.ofReal_comp.add (him.ofReal_comp.mul_const Complex.I)
  have hk : deriv heightBump (ovalPoint θ).im = -(2 * (ovalPoint θ).im) := by
    have he : heightBump =ᶠ[𝓝 (ovalPoint θ).im] fun y => 1 - y ^ 2 := by
      filter_upwards [(isOpen_lt continuous_const (continuous_const.sub (continuous_id.pow 2))
        ).mem_nhds (show (ovalPoint θ).im ∈ {y : ℝ | 1 / 10 < 1 - y ^ 2} from one_tenth_lt θ)]
        with y hy
      exact heightBump_eq (le_of_lt hy)
    rw [he.deriv_eq]
    have h := ((hasDerivAt_id (ovalPoint θ).im).pow 2).const_sub 1
    simp
  rw [fderiv_bandLevel, hk, hγ.deriv, re_ovalPoint, im_ovalPoint]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
    zero_add]
  have key : 16 * ovalStretch θ * (-(ovalRadius * Real.cos θ * ovalStretch θ +
      ovalRadius * Real.sin θ * (ovalRadius * Real.sin θ / 8 / (2 * ovalStretch θ)))) =
      3 * ovalRe θ ^ 2 + 4 * ovalRe θ - 6 := by
    have hsc := Real.sin_sq_add_cos_sq θ
    have h7 := Real.sq_sqrt (show (0 : ℝ) ≤ 7 by norm_num)
    field_simp
    rw [hs]
    simp only [ovalRe, ovalRadius]
    grind
  linear_combination -u.re * key

/-- The oval is immersed. -/
theorem deriv_ovalPoint_ne_zero (θ : ℝ) : deriv ovalPoint θ ≠ 0 := fun h => by
  have hd : fderiv ℝ (bandLevel 0) (ovalPoint θ) = 0 :=
    ContinuousLinearMap.ext fun u => by simp [fderiv_bandLevel_ovalPoint, h]
  exact saddleTime_mem.1.ne
    (bandLevel_eq_of_critical (left_mem_Icc.2 zero_le_one) (bandLevel_ovalPoint θ) hd).1

/-- Distinct angles of a turn give distinct points. -/
theorem ovalPoint_eq_ovalPoint {s t : ℝ} (h : ovalPoint s = ovalPoint t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  rw [re_ovalPoint, re_ovalPoint] at hr
  rw [im_ovalPoint, im_ovalPoint, show ovalStretch s = ovalStretch t by rw [ovalStretch, hr]; rfl,
    neg_inj] at hi
  have hsin := mul_left_cancel₀ ovalRadius_pos.ne' (mul_right_cancel₀ (ovalStretch_pos t).ne' hi)
  have hcos : Real.cos s = Real.cos t := by
    have := mul_left_cancel₀ ovalRadius_pos.ne' hr
    linarith
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hcos hsin)
  exact ⟨k, by rw [hk]; ring⟩

/-- **The points of the oval.** -/
theorem mem_range_ovalPoint_iff {w : ℂ} :
    w ∈ range ovalPoint ↔ -1 < w.re ∧ bandLevel 0 w = 0 := by
  constructor
  · rintro ⟨θ, rfl⟩
    exact ⟨by rw [re_ovalPoint]; exact lt_of_lt_of_le (by norm_num) (ovalRe_mem θ).1,
        bandLevel_ovalPoint θ⟩
  rintro ⟨hx, h⟩
  obtain ⟨k0, k1⟩ := heightBump_mem w.im
  simp only [bandLevel, mul_zero, add_zero, sub_eq_zero] at h
  have hr := ovalRadius_pos
  have hc : 0 < w.re + 1 + Real.sqrt 7 := by
    linarith [Real.sqrt_pos.2 (show (0 : ℝ) < 7 by norm_num)]
  have h0 : 0 ≤ w.re * (2 * ovalRadius - w.re) := by
    refine nonneg_of_mul_nonneg_left ?_ hc
    linarith [cubic_eq w.re]
  have hx0 : 0 ≤ w.re := by
    by_contra hneg
    nlinarith
  have hk : heightBump w.im = 1 - w.im ^ 2 :=
    heightBump_eq_of_le (by linarith [le_cubic hx0])
  rw [hk, cubic_eq] at h
  have hS : 0 < Real.sqrt ((w.re + 1 + Real.sqrt 7) / 8) := Real.sqrt_pos.2 (by positivity)
  set z : ℂ := ⟨1 - w.re / ovalRadius,
    -(w.im / (ovalRadius * Real.sqrt ((w.re + 1 + Real.sqrt 7) / 8)))⟩
  have hz : ‖z‖ = 1 := by
    have hS2 := Real.sq_sqrt (show 0 ≤ (w.re + 1 + Real.sqrt 7) / 8 by positivity)
    rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one]
    simp only [z]
    field_simp
    rw [hS2]
    grind
  refine ⟨z.arg, ?_⟩
  have hz0 : z ≠ 0 := fun e => by simp [e] at hz
  have e1 : Real.cos z.arg = 1 - w.re / ovalRadius := by
    rw [Complex.cos_arg hz0, hz, div_one]
  have e2 : Real.sin z.arg =
      -(w.im / (ovalRadius * Real.sqrt ((w.re + 1 + Real.sqrt 7) / 8))) := by
    rw [Complex.sin_arg, hz, div_one]
  have er : ovalRe z.arg = w.re := by
    rw [ovalRe, e1]
    field_simp
    exact sub_sub_cancel _ _
  refine Complex.ext (by rw [re_ovalPoint, er]) ?_
  rw [im_ovalPoint, ovalStretch, er, e2]
  field_simp

end Lasagna.Winding

end
