/-
Circles of the plane `y = 0` around the dotted circle in the coordinates of the ring.
-/
import Canon.Lemmas.Kirby.DualHandles.PagePoint
import Canon.Lemmas.Kirby.DualHandles.RingCoordMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Meridian circles

The circles over the chart points outside the disc are, in space, circles of the planes through
the axis.  For a real chart point it is a circle of the plane `y = 0`, run with a Möbius change of
the angle.  The family `meridPt` interpolates between these parametrisations and the ones by the
angle.

## Main definitions

* `Kirby.DualHandles.meridPt`, `Kirby.DualHandles.meridLevel`.

## Main results

* `Kirby.DualHandles.ringSphere_meridPt`: the circle over a chart point.
-/

open PolyLink Real
open scoped ContDiff

noncomputable section

namespace Kirby.DualHandles

/-- The circle of centre `(c, 0, 0)` and radius `R` in the plane `y = 0`, at the angle moved by
the Möbius map of the disc that takes `r` to `0`. -/
def meridPt (c R r s : ℝ) : R3 :=
  !₂[c + R * ((sin s - r) / (1 - r * sin s)), 0, R * (√(1 - r ^ 2) * cos s / (1 - r * sin s))]

@[simp] theorem meridPt_zero (c R r s : ℝ) :
    meridPt c R r s 0 = c + R * ((sin s - r) / (1 - r * sin s)) := by simp [meridPt]

@[simp] theorem meridPt_one (c R r s : ℝ) : meridPt c R r s 1 = 0 := by simp [meridPt]

@[simp] theorem meridPt_two (c R r s : ℝ) :
    meridPt c R r s 2 = R * (√(1 - r ^ 2) * cos s / (1 - r * sin s)) := by simp [meridPt]

/-- The denominator of the Möbius map is positive. -/
theorem one_sub_mul_sin_pos {r : ℝ} (hr : |r| < 1) (s : ℝ) : 0 < 1 - r * sin s := by
  have : |r * sin s| ≤ |r| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg r) (abs_sin_le_one s)
  linarith [le_abs_self (r * sin s)]

/-- The points are on the circle. -/
theorem sq_meridPt {c R r : ℝ} (hr : |r| < 1) (s : ℝ) :
    (meridPt c R r s 0 - c) ^ 2 + meridPt c R r s 2 ^ 2 = R ^ 2 := by
  have hd := (one_sub_mul_sin_pos hr s).ne'
  have h2 : √(1 - r ^ 2) ^ 2 = 1 - r ^ 2 :=
    sq_sqrt (by nlinarith [sq_abs r, abs_nonneg r])
  have e : (sin s - r) ^ 2 + (1 - r ^ 2) * cos s ^ 2 = (1 - r * sin s) ^ 2 := by
    linear_combination (1 - r ^ 2) * sin_sq_add_cos_sq s
  simp only [meridPt_zero, meridPt_two, add_sub_cancel_left, mul_pow, div_pow, h2]
  rw [← mul_add, ← add_div, e, div_self (pow_ne_zero 2 hd), mul_one]

/-- A circle is passed once in a period. -/
theorem meridPt_inj {c R r s t : ℝ} (hr : |r| < 1) (hR : R ≠ 0)
    (h : meridPt c R r s = meridPt c R r t) : ∃ k : ℤ, s - t = k * (2 * π) := by
  have hs := (one_sub_mul_sin_pos hr s).ne'
  have ht := (one_sub_mul_sin_pos hr t).ne'
  have hr2 : 0 < 1 - r ^ 2 := by nlinarith [sq_abs r, abs_nonneg r]
  have h0 : (sin s - r) / (1 - r * sin s) = (sin t - r) / (1 - r * sin t) := by
    have := congrArg (fun p : R3 => p 0) h
    simpa [hR] using this
  rw [div_eq_div_iff hs ht] at h0
  have hsin : sin s = sin t := by
    have : (1 - r ^ 2) * (sin s - sin t) = 0 := by linear_combination h0
    linarith [(mul_eq_zero.1 this).resolve_left hr2.ne']
  have hcos : cos s = cos t := by
    have := congrArg (fun p : R3 => p 2) h
    simp only [meridPt_two, hsin] at this
    rwa [mul_right_inj' hR, div_left_inj' ht, mul_right_inj' (sqrt_pos.2 hr2).ne'] at this
  obtain ⟨k, hk⟩ :=
    Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hcos hsin)
  exact ⟨k, by linarith⟩

/-- The velocity does not vanish. -/
theorem hasDerivAt_meridPt_ne_zero {c R r : ℝ} (hr : |r| < 1) (hR : R ≠ 0) {σ : ℝ → ℝ} {d t : ℝ}
    (hσ : HasDerivAt σ d t) (hd : d ≠ 0) : deriv (fun t => meridPt c R r (σ t)) t ≠ 0 := by
  intro h0
  have hs := (one_sub_mul_sin_pos hr (σ t)).ne'
  have hr2 : 0 < 1 - r ^ 2 := by nlinarith [sq_abs r, abs_nonneg r]
  have hdiff : DifferentiableAt ℝ (fun t => meridPt c R r (σ t)) t := by
    rw [differentiableAt_euclidean]
    have hsin := hσ.differentiableAt.sin
    have hcos := hσ.differentiableAt.cos
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, meridPt_zero]
      exact (((hsin.sub_const r).div ((hsin.const_mul r).const_sub 1) hs).const_mul R).const_add c
    · simp
    · simp only [Fin.reduceFinMk, meridPt_two]
      exact (((hcos.const_mul _).div ((hsin.const_mul r).const_sub 1) hs).const_mul R)
  have hco : ∀ i, HasDerivAt (fun t => meridPt c R r (σ t) i) 0 t := fun i => by
    have := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt
    rw [h0, map_zero] at this
    exact this
  have e0 := (hco 0).unique (((((hσ.sin).sub_const r).div ((hσ.sin.const_mul r).const_sub 1)
    hs).const_mul R).const_add c |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => meridPt_zero c R r (σ t)))
  have e2 := (hco 2).unique ((((hσ.cos).const_mul (√(1 - r ^ 2))).div
    ((hσ.sin.const_mul r).const_sub 1) hs).const_mul R |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => meridPt_two c R r (σ t)))
  rw [eq_comm, mul_eq_zero, div_eq_zero_iff] at e0 e2
  have f0 := (e0.resolve_left hR).resolve_right (pow_ne_zero 2 hs)
  have f2 := (e2.resolve_left hR).resolve_right (pow_ne_zero 2 hs)
  have g0 : (1 - r ^ 2) * (cos (σ t) * d) = 0 := by linear_combination f0
  have g2 : √(1 - r ^ 2) * ((r - sin (σ t)) * d) = 0 := by
    linear_combination f2 - (√(1 - r ^ 2) * d * r) * sin_sq_add_cos_sq (σ t)
  have hc : cos (σ t) = 0 :=
    (mul_eq_zero.1 ((mul_eq_zero.1 g0).resolve_left hr2.ne')).resolve_right hd
  have hsn : r = sin (σ t) := by
    linarith [(mul_eq_zero.1 ((mul_eq_zero.1 g2).resolve_left
      (sqrt_pos.2 hr2).ne')).resolve_right hd]
  have := sin_sq_add_cos_sq (σ t)
  rw [hc, ← hsn] at this
  nlinarith

/-- The chart level of the circle that crosses the axis `y = z = 0` inside at `h`. -/
def meridLevel (h : ℝ) : ℝ := √((3 / h ^ 2 - 5) / 4)

/-- A level in the range used is just outside the disc. -/
theorem meridLevel_mem {h : ℝ} (h1 : 11 / 21 ≤ h) (h2 : h ≤ 57 / 100) :
    meridLevel h ∈ Set.Ioo 1 (13 / 10) := by
  have hpos : 0 < h ^ 2 := pow_pos (by linarith) 2
  have hlo : (3 / h ^ 2 - 5) / 4 < (13 / 10) ^ 2 := by
    rw [div_lt_iff₀ (by norm_num), sub_lt_iff_lt_add, div_lt_iff₀ hpos]
    nlinarith
  have hhi : 1 < (3 / h ^ 2 - 5) / 4 := by
    rw [lt_div_iff₀ (by norm_num), lt_sub_iff_add_lt, lt_div_iff₀ hpos]
    nlinarith
  exact ⟨(lt_sqrt zero_le_one).2 (by rwa [one_pow]), (sqrt_lt (by linarith) (by norm_num)).2 hlo⟩

/-- **The circle over a chart point**: it crosses the axis at `h` and `1 / h`. -/
theorem ringSphere_meridPt {h : ℝ} (h1 : 11 / 21 ≤ h) (h2 : h ≤ 57 / 100) (s : ℝ) :
    ringSphere (meridPt ((1 + h ^ 2) / (2 * h)) ((1 - h ^ 2) / (2 * h))
        ((1 - h ^ 2) / (1 + h ^ 2)) s) =
      ringPoint ((Circle.exp s : ℂ), polePoint 1 (meridLevel h : ℂ)) := by
  have hh : 0 < h := by linarith
  have hlev := meridLevel_mem h1 h2
  have hlev0 : 0 ≤ meridLevel h := sqrt_nonneg _
  have hy : 1 ≤ ‖((meridLevel h : ℝ) : ℂ)‖ := by
    rw [Complex.norm_of_nonneg hlev0]
    exact hlev.1.le
  have hflat : flatOfPole ((meridLevel h : ℝ) : ℂ) = (h : ℂ) := by
    have hsq : meridLevel h ^ 2 = (3 / h ^ 2 - 5) / 4 := sq_sqrt (by
      have : 5 * h ^ 2 ≤ 3 := by nlinarith
      have := (le_div_iff₀ (pow_pos hh 2)).2 this
      linarith)
    rw [flatOfPole, Complex.norm_of_nonneg hlev0, hsq,
      show 3 / (4 * ((3 / h ^ 2 - 5) / 4) + 5) = h ^ 2 by field_simp; ring, sqrt_sq hh.le,
      Complex.real_smul, ← Complex.ofReal_mul, div_mul_cancel₀ _ (by linarith [hlev.1])]
  -- the coordinates of the chart point
  have base := ringSphere_pagePoint_flatOfPole (τ := 0) (by simp) hy
  rw [hflat, ringSphere_pagePoint (by simp) (by rw [Complex.norm_of_nonneg hh.le]; linarith),
    Complex.norm_of_nonneg hh.le, ringPoint] at base
  obtain ⟨bz, bw⟩ := Prod.mk.inj (toR4.injective base)
  have hne : pageDir 0 ≠ 0 := fun e => by simpa [e] using norm_pageDir 0
  rw [ringPoint, ← smul_left_injective ℝ hne bz, ← bw, ringSphere]
  set r := (1 - h ^ 2) / (1 + h ^ 2) with hr
  have hr1 : |r| < 1 := by
    rw [hr, abs_lt, lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
    constructor <;> nlinarith
  have hd := (one_sub_mul_sin_pos hr1 s).ne'
  have hsqrt : √(1 - r ^ 2) = 2 * h / (1 + h ^ 2) := by
    refine (sqrt_eq_iff_eq_sq (by nlinarith [sq_abs r, abs_nonneg r]) (by positivity)).2 ?_
    rw [hr]
    field_simp
    ring
  set X := meridPt ((1 + h ^ 2) / (2 * h)) ((1 - h ^ 2) / (2 * h)) r s with hX
  have hden : 1 + h ^ 2 - (1 - h ^ 2) * sin s ≠ 0 := by
    intro e
    refine hd ?_
    rw [hr]
    field_simp
    linarith
  have hX0 : X 0 = 2 * h / (1 + h ^ 2) / (1 - r * sin s) := by
    rw [hX, meridPt_zero, hr]
    field_simp
    ring
  have hX2 : X 2 = r * cos s / (1 - r * sin s) := by
    rw [hX, meridPt_two, hsqrt, hr]
    field_simp
  have hN : ‖X‖ ^ 2 + 1 = 2 / (1 - r * sin s) := by
    rw [Knot.norm_sq_eq_sum_three, hX0, hX2, hX, meridPt_one]
    field_simp
    have e : (2 * h / (1 + h ^ 2)) ^ 2 + r ^ 2 = 1 := by
      rw [hr]
      field_simp
      ring
    simp only [hr] at e ⊢
    field_simp at e ⊢
    linear_combination ((1 - h ^ 2) ^ 2) * sin_sq_add_cos_sq s
  have hN' : ‖X‖ ^ 2 - 1 = 2 * r * sin s / (1 - r * sin s) := by
    have : ‖X‖ ^ 2 = 2 / (1 - r * sin s) - 1 := by linarith
    rw [this]
    field_simp
    ring
  congr 1
  refine Prod.ext ?_ ?_
  · rw [hN, hN', hX2]
    apply Complex.ext <;>
      simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul, Circle.coe_exp,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    · field_simp
    · field_simp
  · rw [hN]
    apply Complex.ext <;>
      simp only [horiz, Complex.smul_re, Complex.smul_im, smul_eq_mul, Complex.ofReal_re,
        Complex.ofReal_im, hX0, show X 1 = 0 from meridPt_one _ _ _ _, mul_zero]
    field_simp

end Kirby.DualHandles

end
