import Canon.Lemmas.FurtherTheorems.AndersenKashaev.FigureEightSymmetry
import Canon.Lemmas.StateIntegral.FigureEightValue
import Canon.Lemmas.StateIntegral.UnitLine
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# The first moment of the figure-eight integral

At `b = 1` the modulus of the quantum dilogarithm on the lines `Im z = ± 1/2` is elementary.  With
the exact value of the figure-eight integral this shows that the first moment of its integrand is
not zero.  So a change of the number in the exponential factor changes the function `χ(x)` near
`x = 0`, and with another number the function loses its symmetry.

## Main results

* `FurtherTheorems.AndersenKashaev.integral_mul_figureEightKernel_one_ne_zero`.
* `FurtherTheorems.AndersenKashaev.tendsto_integral_figureEightExp`: the change near `x = 0`.
* `FurtherTheorems.AndersenKashaev.eq_two_of_integral_figureEightExp_neg`: only `2` is symmetric.
-/

noncomputable section

open Complex MeasureTheory Filter QuantisationTheory.FiveTwo StateIntegral
open scoped Real Topology ComplexConjugate

namespace FurtherTheorems.AndersenKashaev

/-- The integral of `|t| exp (-k|t|)`. -/
theorem integral_abs_mul_exp_neg_abs {k : ℝ} (hk : 0 < k) :
    Integrable (fun t : ℝ => |t| * Real.exp (-k * |t|)) ∧
      ∫ t : ℝ, |t| * Real.exp (-k * |t|) = 2 / k ^ 2 := by
  constructor
  · refine ((integrable_exp_neg_mul_abs (half_pos hk)).const_mul (2 / k)).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun t => ?_)
    have h := Real.add_one_le_exp (k / 2 * |t|)
    have h1 : |t| ≤ 2 / k * Real.exp (k / 2 * |t|) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hk]
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_abs, Real.abs_exp]
    refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  · rw [integral_comp_abs (f := fun t : ℝ => t * Real.exp (-k * t))]
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) two_pos hk
    rw [show (2 : ℝ) - 1 = 1 by norm_num, show Real.Gamma 2 = 1 by
      rw [← one_add_one_eq_two, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, one_mul], mul_one,
      Real.rpow_two] at h
    simp only [Real.rpow_one, ← neg_mul] at h
    rw [h]
    field_simp

/-- At `b = 1` and `x = 0` the integrand has modulus `1 / (2 cosh (πt))` on `Im y = -1/2`. -/
theorem norm_figureEightKernel_one (t : ℝ) :
    ‖figureEightKernel 1 0 (t - (1 / 2 : ℝ) * I)‖ ^ 2 *
      ((1 + Real.exp (2 * π * t)) * (1 + Real.exp (2 * π * -t))) = 1 := by
  have h1 := sq_norm_faddeevPhi_one_half (-t)
  have h2 := sq_norm_faddeevPhi_one_neg_half t
  have e : ∀ z, faddeevPhiC 1 z = faddeevPhi 1 z := fun z => by
    simpa using AndersenKashaev.faddeevPhiC_ofReal one_pos z
  have h3 : ‖exp (2 * π * I * ((0 : ℝ) : ℂ) * (2 * (t - (1 / 2 : ℝ) * I) - (0 : ℝ)))‖ = 1 := by
    simp
  rw [figureEightKernel, norm_mul, h3, mul_one, norm_div, e, e,
    show ((0 : ℝ) : ℂ) - (t - (1 / 2 : ℝ) * I) = ((-t : ℝ) : ℂ) + (1 / 2 : ℝ) * I by
      push_cast; ring,
    show (t : ℂ) - (1 / 2 : ℝ) * I = (t : ℂ) + (-(1 / 2) : ℝ) * I by push_cast; ring, div_pow, h2]
  have hp : 1 + Real.exp (2 * π * t) ≠ 0 := by positivity
  rw [← mul_assoc, div_mul_cancel₀ _ hp, h1]

/-- The modulus is at most `exp (-π|t|) - exp (-3π|t|) + exp (-5π|t|)`. -/
theorem norm_figureEightKernel_one_le (t : ℝ) :
    ‖figureEightKernel 1 0 (t - (1 / 2 : ℝ) * I)‖ ≤
      Real.exp (-π * |t|) - Real.exp (-(3 * π) * |t|) + Real.exp (-(5 * π) * |t|) := by
  set p := ‖figureEightKernel 1 0 (t - (1 / 2 : ℝ) * I)‖ with hp
  have h := norm_figureEightKernel_one t
  rw [← hp] at h
  set u := Real.exp (-π * |t|) with hu
  have hu0 : 0 < u := Real.exp_pos _
  have hu1 : u ≤ 1 := Real.exp_le_one_iff.2 (by
    rw [neg_mul]; exact neg_nonpos.2 (by positivity))
  have e3 : Real.exp (-(3 * π) * |t|) = u ^ 3 := by
    rw [hu, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e5 : Real.exp (-(5 * π) * |t|) = u ^ 5 := by
    rw [hu, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hprod : (1 + Real.exp (2 * π * t)) * (1 + Real.exp (2 * π * -t)) * u ^ 2 =
      (1 + u ^ 2) ^ 2 := by
    have e2 : u ^ 2 = Real.exp (-(2 * π) * |t|) := by
      rw [hu, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    have e6 : Real.exp (2 * π * t) * Real.exp (2 * π * -t) = 1 := by
      rw [← Real.exp_add]; simp
    rcases le_total 0 t with ht | ht
    · rw [e2, abs_of_nonneg ht, show -(2 * π) * t = 2 * π * -t by ring]
      linear_combination (1 + Real.exp (2 * π * -t)) * e6
    · rw [e2, abs_of_nonpos ht, show -(2 * π) * -t = 2 * π * t by ring]
      linear_combination (1 + Real.exp (2 * π * t)) * e6
  have hsq : p ^ 2 * (1 + u ^ 2) ^ 2 = u ^ 2 := by
    rw [← hprod]; linear_combination u ^ 2 * h
  have hp0 : 0 ≤ p := norm_nonneg _
  have hp1 : p * (1 + u ^ 2) = u := by
    have : (p * (1 + u ^ 2)) ^ 2 = u ^ 2 := by rw [mul_pow, hsq]
    exact (sq_eq_sq₀ (by positivity) hu0.le).1 this
  rw [e3, e5]
  have h6 : (u - u ^ 3 + u ^ 5) * (1 + u ^ 2) = u + u ^ 7 := by ring
  have h7 : p * (1 + u ^ 2) ≤ (u - u ^ 3 + u ^ 5) * (1 + u ^ 2) := by
    rw [hp1, h6]; linarith [pow_pos hu0 7]
  exact le_of_mul_le_mul_right h7 (by positivity)

/-- The figure-eight integral at `b = 1` on the line `Im y = -1/2`. -/
theorem integral_figureEightKernel_one :
    ∃ r : ℝ, 0.3795 < r ∧ ∫ t : ℝ, figureEightKernel 1 0 (t - (1 / 2 : ℝ) * I) = r := by
  set V : ℝ := 2 * (dilog (exp (π * I / 3))).im with hV
  refine ⟨(Real.exp (V / (2 * π)) - Real.exp (-(V / (2 * π)))) / √3, ?_, ?_⟩
  · have hV1 : 2.02988 < V := by
      rw [hV, two_mul_im_dilog_eq_figureEightVolume]
      exact Hyperbolic.figureEightVolume_zero_bounds.1
    have hπ := Real.pi_lt_d4
    set v := V / (2 * π) with hvdef
    have hv : 0.32306 < v := by
      rw [hvdef, lt_div_iff₀ (by positivity)]
      nlinarith
    have hE : 1.3813 < Real.exp v := by
      refine lt_of_lt_of_le ?_ (Real.exp_le_exp.2 hv.le)
      refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 5)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have hE' : Real.exp (-v) < 0.72396 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      refine lt_trans ?_ hE
      norm_num
    have h3 : √3 < 1.73206 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    rw [lt_div_iff₀ (by positivity)]
    linarith
  · have h : dilogRatioIntegral 1 (1 / 2) = _ :=
      dilogRatioIntegral_eq one_pos (by norm_num) (by norm_num)
    rw [value_one_two_one (1 / 2) (by norm_num) (by norm_num), ← mul_assoc, ← exp_add] at h
    rw [show -(π * I * (((1 : ℝ) : ℂ) ^ 2 + (((1 : ℝ) : ℂ) ^ 2)⁻¹) / 12) + π * I / 6 = 0 by
      push_cast; ring, exp_zero, one_mul] at h
    rw [← h, dilogRatioIntegral, ← integral_neg_eq_self]
    refine integral_congr_ae (.of_forall fun t => ?_)
    have e : ∀ z, faddeevPhiC 1 z = faddeevPhi 1 z := fun z => by
      simpa using AndersenKashaev.faddeevPhiC_ofReal one_pos z
    simp only [figureEightKernel, dilogRatioIntegrand, e]
    rw [show ((0 : ℝ) : ℂ) - (((-t : ℝ) : ℂ) - (1 / 2 : ℝ) * I) = t + (1 / 2 : ℝ) * I by
      push_cast; ring, show ((-t : ℝ) : ℂ) - (1 / 2 : ℝ) * I = -(t + (1 / 2 : ℝ) * I) by
      push_cast; ring]
    simp

/-- **The first moment is not zero.** -/
theorem integral_mul_figureEightKernel_one_ne_zero :
    ∫ t : ℝ, ((t : ℂ) - (1 / 2 : ℝ) * I) * figureEightKernel 1 0 (t - (1 / 2 : ℝ) * I) ≠ 0 := by
  obtain ⟨r, hr, hint⟩ := integral_figureEightKernel_one
  have hh : halfWidth 1 = 1 := by norm_num [halfWidth, AndersenKashaev.width]
  have hp : IsParameter 1 := by simpa using isParameter_ofReal one_pos
  have hG := integrable_figureEightKernel hp 0 (ε := 1 / 2) (by norm_num) (by rw [hh]; norm_num)
  set G : ℝ → ℂ := fun t => figureEightKernel 1 0 (t - (1 / 2 : ℝ) * I) with hGdef
  have hπ := Real.pi_pos
  obtain ⟨i1, v1⟩ := integral_abs_mul_exp_neg_abs hπ
  obtain ⟨i3, v3⟩ := integral_abs_mul_exp_neg_abs (show 0 < 3 * π by positivity)
  obtain ⟨i5, v5⟩ := integral_abs_mul_exp_neg_abs (show 0 < 5 * π by positivity)
  have hle : ∀ t : ℝ, ‖(t : ℂ) * G t‖ ≤ |t| * Real.exp (-π * |t|) -
      |t| * Real.exp (-(3 * π) * |t|) + |t| * Real.exp (-(5 * π) * |t|) := fun t => by
    rw [norm_mul, norm_real, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (norm_figureEightKernel_one_le t) (abs_nonneg t)).trans
      (le_of_eq (by ring))
  have hbound : Integrable fun t : ℝ => |t| * Real.exp (-π * |t|) -
      |t| * Real.exp (-(3 * π) * |t|) + |t| * Real.exp (-(5 * π) * |t|) := (i1.sub i3).add i5
  have htG : Integrable fun t : ℝ => (t : ℂ) * G t :=
    hbound.mono' ((continuous_ofReal.aestronglyMeasurable).mul hG.aestronglyMeasurable)
      (.of_forall hle)
  have hM : ‖∫ t : ℝ, (t : ℂ) * G t‖ < 0.189 := by
    refine lt_of_le_of_lt (norm_integral_le_of_norm_le hbound (.of_forall hle)) ?_
    have i13 : Integrable fun t : ℝ => |t| * Real.exp (-π * |t|) -
        |t| * Real.exp (-(3 * π) * |t|) := i1.sub i3
    rw [integral_add i13 i5, integral_sub i1 i3, v1, v3, v5]
    have h2 : 9.869 < π ^ 2 := by nlinarith [Real.pi_gt_d4]
    have h4 : 2 / π ^ 2 - 2 / (3 * π) ^ 2 + 2 / (5 * π) ^ 2 = 418 / 225 / π ^ 2 := by
      field_simp
      norm_num
    rw [h4, div_lt_iff₀ (by positivity)]
    nlinarith
  intro h0
  have h1 : ∫ t : ℝ, ((t : ℂ) - (1 / 2 : ℝ) * I) * G t =
      (∫ t : ℝ, (t : ℂ) * G t) - (1 / 2 : ℝ) * I * r := by
    simp only [sub_mul]
    rw [integral_sub htG (hG.const_mul _), integral_const_mul, hint]
  rw [h0] at h1
  have h2 : ‖((1 / 2 : ℝ) : ℂ) * I * r‖ = r / 2 := by
    rw [norm_mul, norm_mul, norm_I, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by linarith : 0 < r)]
    norm_num
    ring
  rw [← sub_eq_zero.1 h1.symm] at h2
  rw [h2] at hM
  linarith

/-- The integrand at `b = 1` with the number `c` in place of `2` in the exponent. -/
def figureEightExp (c x : ℝ) (y : ℂ) : ℂ :=
  faddeevPhiC 1 (x - y) / faddeevPhiC 1 y * exp (c * π * I * x * (2 * y - x))

/-- **The exponent matters**: the change of the integral near `x = 0` is the first moment. -/
theorem tendsto_integral_figureEightExp (c : ℝ) :
    Tendsto (fun x : ℝ => (x : ℂ)⁻¹ * ((∫ t : ℝ, figureEightExp c x (t - (1 / 2 : ℝ) * I)) -
        ∫ t : ℝ, figureEightKernel 1 x (t - (1 / 2 : ℝ) * I))) (𝓝[≠] 0)
      (𝓝 (2 * (c - 2 : ℝ) * π * I * ∫ t : ℝ, ((t : ℂ) - (1 / 2 : ℝ) * I) *
        figureEightKernel 1 0 (t - (1 / 2 : ℝ) * I))) := by
  have hh : halfWidth 1 = 1 := by norm_num [halfWidth, AndersenKashaev.width]
  have hp : IsParameter 1 := by simpa using isParameter_ofReal one_pos
  obtain ⟨K, hK0, hK⟩ := exists_norm_figureEightKernel_le hp (Y := 1 / 2) (by rw [hh]; norm_num)
  have hpi := Real.pi_pos
  set a : ℝ := |c - 2| with ha
  have ha0 : 0 ≤ a := abs_nonneg _
  let y : ℝ → ℂ := fun t => (t : ℂ) - (1 / 2 : ℝ) * I
  let w : ℝ → ℝ → ℂ := fun x t => (c - 2 : ℝ) * π * I * x * (2 * y t - x)
  let F : ℝ → ℝ → ℂ := fun x t => figureEightKernel 1 x (y t) * ((x : ℂ)⁻¹ * (exp (w x t) - 1))
  have hw : ∀ x t : ℝ, ‖w x t‖ ≤ a * π * |x| * (2 * |t| + 1 + |x|) := fun x t => by
    have h1 : ‖2 * y t - (x : ℂ)‖ ≤ 2 * |t| + 1 + |x| := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_real, Real.norm_eq_abs, norm_mul]
      have h2 : ‖y t‖ ≤ |t| + 1 / 2 := by
        refine (norm_sub_le _ _).trans (le_of_eq ?_)
        simp
      have : ‖(2 : ℂ)‖ = 2 := by simp
      rw [this]
      linarith
    simp only [w, norm_mul, norm_real, norm_I, Real.norm_eq_abs, mul_one, abs_of_pos hpi]
    gcongr
  set δ : ℝ := 1 / (4 * a + 4) with hδ
  have hδ0 : 0 < δ := by positivity
  have haδ : a * δ ≤ 1 / 4 := by
    rw [hδ, mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by positivity)]
    linarith
  have hF : ∀ x : ℝ, |x| ≤ δ → ∀ t : ℝ, ‖F x t‖ ≤ K * Real.exp (3 * π) * (a * π * (2 * |t| + 2) *
      Real.exp (π / 2)) * Real.exp (-(π / 2) * |t|) := fun x hx t => by
    have h1 : ‖figureEightKernel 1 x (y t)‖ ≤ K * Real.exp (3 * π) * Real.exp (-π * |t|) := by
      refine (hK x (y t) (by simp [y]) (by simp [y])).trans ?_
      have e1 : (y t).im = -(1 / 2) := by simp [y]
      have e2 : (y t).re = t := by simp [y]
      rw [e1, e2]
      have h2 : Real.exp (6 * π * (1 / 2) * |x|) ≤ Real.exp (3 * π) :=
        Real.exp_le_exp.2 (by nlinarith [hx.trans hδ1])
      have h3 : Real.exp (2 * π * -(1 / 2) * |t|) = Real.exp (-π * |t|) := by ring_nf
      rw [h3]
      gcongr
    have h2 : ‖w x t‖ ≤ π / 2 + π / 2 * |t| := by
      refine (hw x t).trans ?_
      have h3 : a * |x| ≤ 1 / 4 := (mul_le_mul_of_nonneg_left hx ha0).trans haδ
      have h4 : 2 * |t| + 1 + |x| ≤ 2 * |t| + 2 := by linarith
      calc a * π * |x| * (2 * |t| + 1 + |x|) = (a * |x|) * (π * (2 * |t| + 1 + |x|)) := by ring
        _ ≤ 1 / 4 * (π * (2 * |t| + 2)) := by gcongr
        _ = _ := by ring
    have h3 : ‖(x : ℂ)⁻¹ * (exp (w x t) - 1)‖ ≤
        a * π * (2 * |t| + 2) * Real.exp (π / 2 + π / 2 * |t|) := by
      rcases eq_or_ne x 0 with rfl | hx0
      · rw [ofReal_zero, inv_zero, zero_mul, norm_zero]
        positivity
      have h4 := norm_exp_sub_sum_le_norm_mul_exp (w x t) 1
      rw [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one] at h4
      rw [norm_mul, norm_inv, norm_real, Real.norm_eq_abs]
      calc |x|⁻¹ * ‖exp (w x t) - 1‖ ≤
          |x|⁻¹ * (a * π * |x| * (2 * |t| + 1 + |x|) * Real.exp (π / 2 + π / 2 * |t|)) := by
            gcongr
            exact h4.trans (mul_le_mul (hw x t) (Real.exp_le_exp.2 h2) (Real.exp_pos _).le
              (by positivity))
        _ = a * π * (2 * |t| + 1 + |x|) * Real.exp (π / 2 + π / 2 * |t|) := by
            have := abs_ne_zero.2 hx0
            field_simp
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
              (Real.exp_pos _).le
            linarith
    calc ‖F x t‖ = ‖figureEightKernel 1 x (y t)‖ * ‖(x : ℂ)⁻¹ * (exp (w x t) - 1)‖ := norm_mul _ _
      _ ≤ K * Real.exp (3 * π) * Real.exp (-π * |t|) *
          (a * π * (2 * |t| + 2) * Real.exp (π / 2 + π / 2 * |t|)) :=
            mul_le_mul h1 h3 (norm_nonneg _) (by positivity)
      _ = K * Real.exp (3 * π) * (a * π * (2 * |t| + 2)) *
          (Real.exp (-π * |t|) * Real.exp (π / 2 + π / 2 * |t|)) := by ring
      _ = K * Real.exp (3 * π) * (a * π * (2 * |t| + 2)) *
          (Real.exp (π / 2) * Real.exp (-(π / 2) * |t|)) := by
            rw [← Real.exp_add, ← Real.exp_add]
            ring_nf
      _ = _ := by ring
  have hmeas : ∀ x : ℝ, Integrable fun t : ℝ => figureEightKernel 1 x (y t) := fun x =>
    integrable_figureEightKernel hp x (by norm_num) (by rw [hh]; norm_num)
  have hlim : Tendsto (fun x => ∫ t : ℝ, F x t) (𝓝[≠] 0)
      (𝓝 (∫ t : ℝ, figureEightKernel 1 0 (y t) * ((c - 2 : ℝ) * π * I * (2 * y t)))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t => K * Real.exp (3 * π) * (a * π * (2 * |t| + 2) * Real.exp (π / 2)) *
        Real.exp (-(π / 2) * |t|)) (.of_forall fun x => ?_) ?_ ?_ (.of_forall fun t => ?_)
    · exact (hmeas x).aestronglyMeasurable.mul
        (Continuous.aestronglyMeasurable (by simp only [w, y]; fun_prop))
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds (0 : ℝ) hδ0)]
        with x hx using .of_forall (hF x (by simpa using hx))
    · have i1 := (integral_abs_mul_exp_neg_abs (half_pos hpi)).1.const_mul
        (K * Real.exp (3 * π) * (a * π * 2 * Real.exp (π / 2)))
      have i2 := (integrable_exp_neg_mul_abs (half_pos hpi)).const_mul
        (K * Real.exp (3 * π) * (a * π * 2 * Real.exp (π / 2)))
      refine (i1.add i2).congr (.of_forall fun t => ?_)
      simp only [Pi.add_apply]
      ring
    · refine Tendsto.mul ?_ ?_
      · have h1 : ContinuousAt (fun x : ℝ => faddeevPhiC 1 (x - y t)) 0 :=
          ContinuousAt.comp (g := faddeevPhiC 1)
            (hp.differentiableAt_faddeevPhiC (by rw [hh]; norm_num [y])).continuousAt (by fun_prop)
        exact (((h1.div_const _).mul (by fun_prop)).tendsto).mono_left nhdsWithin_le_nhds
      · have hd : HasDerivAt (fun x : ℝ => exp (w x t)) ((c - 2 : ℝ) * π * I * (2 * y t)) 0 := by
          have h1 : HasDerivAt (fun x : ℂ => exp ((c - 2 : ℝ) * π * I * x * (2 * y t - x)))
              ((c - 2 : ℝ) * π * I * (2 * y t)) ((0 : ℝ) : ℂ) := by
            have h2 := ((((hasDerivAt_id (0 : ℂ)).const_mul ((c - 2 : ℝ) * π * I : ℂ)).mul
              ((hasDerivAt_id (0 : ℂ)).const_sub (2 * y t))).cexp)
            simpa using h2
          exact h1.comp_ofReal
        refine hd.tendsto_slope_zero.congr fun x => ?_
        simp [w, Complex.real_smul]
  have hint : ∀ x : ℝ, ∫ t : ℝ, F x t = (x : ℂ)⁻¹ * ((∫ t : ℝ, figureEightExp c x (y t)) -
      ∫ t : ℝ, figureEightKernel 1 x (y t)) := fun x => by
    have hprod : ∀ t, figureEightKernel 1 x (y t) * exp (w x t) = figureEightExp c x (y t) :=
      fun t => by
        rw [figureEightKernel, figureEightExp, mul_assoc, ← exp_add]
        congr 2
        simp only [w]
        push_cast
        ring
    have hi : Integrable fun t : ℝ => figureEightExp c x (y t) := by
      refine ((hmeas x).mul_bdd (c := Real.exp ((c - 2) * π * x)) (g := fun t => exp (w x t))
        (Continuous.aestronglyMeasurable (by simp only [w, y]; fun_prop))
        (.of_forall fun t => ?_)).congr (.of_forall hprod)
      rw [norm_exp]
      refine le_of_eq (congrArg _ ?_)
      simp [w, y, mul_re, mul_im]
    rw [← integral_sub hi (hmeas x), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [F, ← hprod]
    ring
  simp only [hint] at hlim
  convert hlim using 2
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [y]
  ring

/-- **Only `2` is symmetric**: with another number in the exponent the integral at `-x` is not the
one at `x` times `exp (-4πx)`. -/
theorem eq_two_of_integral_figureEightExp_neg {c : ℝ}
    (hc : ∀ x : ℝ, ∫ t : ℝ, figureEightExp c (-x) (t - (1 / 2 : ℝ) * I) =
      exp (-(4 * π * x)) * ∫ t : ℝ, figureEightExp c x (t - (1 / 2 : ℝ) * I)) : c = 2 := by
  by_contra hne
  set D : ℝ → ℂ := fun x => (x : ℂ)⁻¹ * ((∫ t : ℝ, figureEightExp c x (t - (1 / 2 : ℝ) * I)) -
    ∫ t : ℝ, figureEightKernel 1 x (t - (1 / 2 : ℝ) * I)) with hD
  have h1 : phiHalfWidth 1 = 1 := by norm_num [phiHalfWidth]
  have h2 : ∀ x : ℝ, D (-x) = -(exp (-(4 * π * x)) * D x) := fun x => by
    have h := integral_figureEightKernel_neg one_pos x (η := 1 / 2) (by norm_num)
      (by rw [h1]; norm_num)
    rw [h1, ofReal_one, mul_one] at h
    simp only [hD, hc, h, ofReal_neg, inv_neg]
    ring
  have h3 := tendsto_integral_figureEightExp c
  set m := 2 * (c - 2 : ℝ) * π * I * ∫ t : ℝ, ((t : ℂ) - (1 / 2 : ℝ) * I) *
    figureEightKernel 1 0 (t - (1 / 2 : ℝ) * I) with hm
  have h4 : Tendsto (fun x : ℝ => -x) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx using neg_ne_zero.2 hx
  have h5 : Tendsto (fun x : ℝ => exp (-(4 * π * x))) (𝓝[≠] 0) (𝓝 1) := by
    have : Continuous fun x : ℝ => exp (-(4 * π * x)) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h6 : m = -(1 * m) := tendsto_nhds_unique (h3.comp h4)
    ((h5.mul h3).neg.congr fun x => (h2 x).symm)
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
    (ofReal_ne_zero.2 (sub_ne_zero.2 hne))) (ofReal_ne_zero.2 Real.pi_ne_zero)) I_ne_zero)
    integral_mul_figureEightKernel_one_ne_zero (show m = 0 from ?_)
  linear_combination h6 / 2

end FurtherTheorems.AndersenKashaev

end
