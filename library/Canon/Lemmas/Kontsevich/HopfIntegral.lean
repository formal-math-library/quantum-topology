/-
The total rotation of the horizontal chords between two linked round circles.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# The rotation of the chords between two linked circles

Take the unit circle of the real axis and the unit circle of the imaginary axis raised by one, both
in vertical planes of `ℂ × ℝ`. At a height `0 < t < 1` each circle has two points, `± √(1 - t²)`
and `± i √(1 - (t - 1)²)`, so four horizontal chords join the circles. This file computes the
integral over the height of the forms `d log (z - z')` of these chords; taken with the signs of
the Kontsevich integral it is `-2πi`, one full negative turn.

* `Kontsevich.halfChord`: `√(1 - t²)`, with its derivative.
* `Kontsevich.hopfChord`, `Kontsevich.hopfForm`: the difference `z - z'` along a chord and its
  logarithmic derivative.
* `Kontsevich.integral_hopf_of_sign`: the value `-πi + σ πi`, which is `-2πi` for the signs of the
  Kontsevich integral.
-/

noncomputable section

namespace Kontsevich

open Complex (I)

open MeasureTheory

/-- Half the length of the horizontal chord of the unit circle at the height `t`. -/
def halfChord (t : ℝ) : ℝ := Real.sqrt (1 - t ^ 2)

theorem halfChord_pos {t : ℝ} (h1 : -1 < t) (h2 : t < 1) : 0 < halfChord t := by
  apply Real.sqrt_pos.2
  nlinarith

theorem halfChord_sq {t : ℝ} (h1 : -1 ≤ t) (h2 : t ≤ 1) : halfChord t ^ 2 = 1 - t ^ 2 :=
  Real.sq_sqrt (by nlinarith)

theorem halfChord_zero : halfChord 0 = 1 := by
  simp [halfChord]

theorem halfChord_one : halfChord 1 = 0 := by
  simp [halfChord]

theorem halfChord_neg_one : halfChord (-1) = 0 := by
  simp [halfChord]

theorem continuous_halfChord : Continuous halfChord := by
  unfold halfChord
  fun_prop

theorem hasDerivAt_halfChord {t : ℝ} (h1 : -1 < t) (h2 : t < 1) :
    HasDerivAt halfChord (-t / halfChord t) t := by
  have hpos : (1 - t ^ 2 : ℝ) ≠ 0 := by nlinarith
  have h : HasDerivAt (fun u : ℝ => Real.sqrt (1 - u ^ 2))
      (-(((2 : ℕ) : ℝ) * t ^ (2 - 1)) / (2 * Real.sqrt (1 - t ^ 2))) t :=
    ((hasDerivAt_pow 2 t).const_sub 1).sqrt hpos
  have hs := halfChord_pos h1 h2
  have e : -(((2 : ℕ) : ℝ) * t ^ (2 - 1)) / (2 * Real.sqrt (1 - t ^ 2)) = -t / halfChord t := by
    unfold halfChord at hs ⊢
    field_simp
    norm_num
  rw [e] at h
  exact h

/-- The complex number `√(1 - t²) + i ε √(1 - (t - 1)²)`: for `ε = ± 1` and `0 < t < 1` the
difference of a point of the unit circle of the real axis at the height `t` and a point, at the
same height, of the unit circle of the imaginary axis raised by one. -/
def hopfChord (ε t : ℝ) : ℂ := (halfChord t : ℂ) + ((ε * halfChord (t - 1) : ℝ) : ℂ) * I

/-- The logarithmic derivative of `hopfChord ε` with respect to the height. -/
def hopfForm (ε t : ℝ) : ℂ :=
  (((-t / halfChord t : ℝ) : ℂ) + ((ε * (-(t - 1) / halfChord (t - 1)) : ℝ) : ℂ) * I) /
    hopfChord ε t

theorem hopfChord_zero (ε : ℝ) : hopfChord ε 0 = 1 := by
  simp [hopfChord, halfChord_zero, halfChord_neg_one]

theorem hopfChord_one (ε : ℝ) : hopfChord ε 1 = ε * I := by
  simp [hopfChord, halfChord_zero, halfChord_one]

theorem hopfChord_mem_slitPlane {ε t : ℝ} (hε : ε ≠ 0) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    hopfChord ε t ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  rcases lt_or_eq_of_le h1 with h | h
  · left
    simp only [hopfChord, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    exact halfChord_pos (by linarith) h
  · right
    subst h
    simp [hopfChord, halfChord_zero, halfChord_one, hε]

theorem continuous_hopfChord (ε : ℝ) : Continuous (hopfChord ε) := by
  unfold hopfChord
  have h1 : Continuous fun t : ℝ => halfChord (t - 1) :=
    continuous_halfChord.comp (continuous_id.sub continuous_const)
  exact (Complex.continuous_ofReal.comp continuous_halfChord).add
    ((Complex.continuous_ofReal.comp (continuous_const.mul h1)).mul continuous_const)

theorem hasDerivAt_hopfChord (ε : ℝ) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    HasDerivAt (hopfChord ε)
      (((-t / halfChord t : ℝ) : ℂ) + ((ε * (-(t - 1) / halfChord (t - 1)) : ℝ) : ℂ) * I) t := by
  have ha := (hasDerivAt_halfChord (by linarith) h1).ofReal_comp
  have hb : HasDerivAt (fun u : ℝ => halfChord (u - 1)) (-(t - 1) / halfChord (t - 1)) t :=
    HasDerivAt.comp_sub_const t 1 (hasDerivAt_halfChord (by linarith) (by linarith))
  exact ha.add (((hb.const_mul ε).ofReal_comp).mul_const I)

theorem hasDerivAt_log_hopfChord {ε : ℝ} (hε : ε ≠ 0) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    HasDerivAt (fun u => Complex.log (hopfChord ε u)) (hopfForm ε t) t :=
  (hasDerivAt_hopfChord ε h0 h1).clog_real (hopfChord_mem_slitPlane hε h0.le h1.le)

theorem intervalIntegrable_hopfForm {ε : ℝ} (hε : ε ≠ 0) :
    IntervalIntegrable (hopfForm ε) volume 0 1 := by
  have ha : IntervalIntegrable (fun t : ℝ => -t / halfChord t) volume 0 1 := by
    have h : IntegrableOn (fun t : ℝ => t / halfChord t) (Set.Ioc 0 1) := by
      apply intervalIntegral.integrableOn_deriv_of_nonneg (g := fun t => -halfChord t)
      · exact continuous_halfChord.neg.continuousOn
      · intro x hx
        have := (hasDerivAt_halfChord (by linarith [hx.1]) hx.2).neg
        rw [neg_div, neg_neg] at this
        exact this
      · intro x hx
        exact div_nonneg hx.1.le (halfChord_pos (by linarith [hx.1]) hx.2).le
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have e : (fun t : ℝ => -t / halfChord t) = fun t => -(t / halfChord t) := by
      funext t
      rw [neg_div]
    rw [e]
    exact h.neg
  have hb : IntervalIntegrable (fun t : ℝ => ε * (-(t - 1) / halfChord (t - 1))) volume 0 1 := by
    have h : IntegrableOn (fun t : ℝ => -(t - 1) / halfChord (t - 1)) (Set.Ioc 0 1) := by
      apply intervalIntegral.integrableOn_deriv_of_nonneg (g := fun t => halfChord (t - 1))
      · exact (continuous_halfChord.comp (continuous_id.sub continuous_const)).continuousOn
      · intro x hx
        exact HasDerivAt.comp_sub_const x 1
          (hasDerivAt_halfChord (by linarith [hx.1]) (by linarith [hx.2]))
      · intro x hx
        exact div_nonneg (by linarith [hx.2])
          (halfChord_pos (by linarith [hx.1]) (by linarith [hx.2])).le
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact h.const_mul ε
  have hnum : IntervalIntegrable (fun t : ℝ => ((-t / halfChord t : ℝ) : ℂ) +
      ((ε * (-(t - 1) / halfChord (t - 1)) : ℝ) : ℂ) * I) volume 0 1 := by
    have ha' : IntervalIntegrable (fun t : ℝ => ((-t / halfChord t : ℝ) : ℂ)) volume 0 1 :=
      ⟨ha.1.ofReal, ha.2.ofReal⟩
    have hb' : IntervalIntegrable
        (fun t : ℝ => ((ε * (-(t - 1) / halfChord (t - 1)) : ℝ) : ℂ)) volume 0 1 :=
      ⟨hb.1.ofReal, hb.2.ofReal⟩
    exact ha'.add (hb'.mul_const I)
  have hden : ContinuousOn (fun t : ℝ => (hopfChord ε t)⁻¹) (Set.uIcc 0 1) := by
    apply ContinuousOn.inv₀ (continuous_hopfChord ε).continuousOn
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact Complex.slitPlane_ne_zero (hopfChord_mem_slitPlane hε ht.1 ht.2)
  have h := hnum.mul_continuousOn hden
  have e : hopfForm ε = fun t : ℝ => (((-t / halfChord t : ℝ) : ℂ) +
      ((ε * (-(t - 1) / halfChord (t - 1)) : ℝ) : ℂ) * I) * (hopfChord ε t)⁻¹ := by
    funext t
    rw [hopfForm, div_eq_mul_inv]
  rw [e]
  exact h

theorem integral_hopfForm {ε : ℝ} (hε : ε ≠ 0) :
    ∫ t in (0 : ℝ)..1, hopfForm ε t = Complex.log (ε * I) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (f := fun u => Complex.log (hopfChord ε u)) (f' := hopfForm ε)
    ((continuous_hopfChord ε).continuousOn.clog
      fun t ht => hopfChord_mem_slitPlane hε ht.1 ht.2)
    (fun t ht => hasDerivAt_log_hopfChord hε ht.1 ht.2) (intervalIntegrable_hopfForm hε)
  rw [h, hopfChord_zero, hopfChord_one, Complex.log_one, sub_zero]

/-- The sum over the four chords of each level of the forms `d log (z - z')`, with the sign `σ` on
the two chords that join a rising to a falling point, integrates to `-πi + σ πi`. For `σ = -1`,
the signs of the Kontsevich integral, this is `-2πi`: the horizontal chords joining the two
circles make one full negative turn in all. For `σ = 1`, the sum of the unsigned forms, the
integral vanishes. -/
theorem integral_hopf_of_sign (σ : ℂ) :
    ∫ t in Set.Ioo (0 : ℝ) 1, (2 * hopfForm (-1) t + 2 * σ * hopfForm 1 t)
      = -(Real.pi * I) + σ * (Real.pi * I) := by
  have hm := intervalIntegrable_hopfForm (ε := -1) (by norm_num)
  have hp := intervalIntegrable_hopfForm (ε := 1) one_ne_zero
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_add (hm.const_mul 2) (hp.const_mul (2 * σ)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_hopfForm (by norm_num), integral_hopfForm one_ne_zero]
  push_cast
  rw [one_mul, neg_one_mul, Complex.log_I, Complex.log_neg_I]
  ring

end Kontsevich

end
