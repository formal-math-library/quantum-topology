/-
A motion of the coordinates of the band which makes the first hole round.
-/
import Canon.Lemmas.FurtherTheory.SMoveTorus.Band
import Canon.Lemmas.Manifold.GermExtension
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Straightening the first hole in the band

In the coordinates `x = log |w| / width`, `y = arg w / 2π` of the band the disc of the first hole
of a standard sphere is the inverse image of the unit disc under a map `w(x + iy)` whose
derivative is negative in the mean on a convex set.  So the segments to `-w / 10` are injective
and extend to a motion of the plane with compact support in the square, which ends with this disc
round about the origin.

## Main definitions

* `BordismPresentation.ModularFunctor.holeParam`: the parameter of the disc at a point of the
  coordinates.
* `BordismPresentation.ModularFunctor.holeCoord`: the coordinates of a parameter.

## Main results

* `BordismPresentation.ModularFunctor.exists_holeMotion`.
-/

open Set Function Filter Metric
open Manifold (IsSupportedFamily)
open scoped Topology ContDiff

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- From the coordinates to the logarithm in the band. -/
def bandLog : ℂ →L[ℝ] ℂ :=
  (Complex.ofRealCLM.comp (bandWidth • Complex.reCLM)) +
    Complex.I • Complex.ofRealCLM.comp ((2 * Real.pi) • Complex.imCLM)

@[simp]
theorem bandLog_apply (y : ℂ) : bandLog y = ⟨bandWidth * y.re, 2 * Real.pi * y.im⟩ := by
  apply Complex.ext <;> simp [bandLog]

/-- The parameter of the first disc at a point of the coordinates. -/
def holeParam (y : ℂ) : ℂ :=
  2 * ((((3 + limitOffset : ℝ) : ℂ) * Complex.exp (bandLog y) - ((3 - limitOffset : ℝ) : ℂ)) /
    (Complex.exp (bandLog y) - 1))

/-- The coordinates of a parameter of the first disc. -/
def holeCoord (w : ℂ) : ℂ :=
  ⟨Real.log ‖bandMap (w / 2)‖ / bandWidth, Complex.arg (bandMap (w / 2)) / (2 * Real.pi)⟩

/-- A convex set of coordinates containing the disc. -/
def holeRegion : Set ℂ :=
  {y | bandWidth * y.re < -(2 / 5) ∧ |2 * Real.pi * y.im| < 13 / 100 ∧ -(1 / 2) < y.re}

theorem one_le_bandWidth : 1 ≤ bandWidth := by
  rw [bandWidth]
  have h : bandRadius ≤ Real.exp (-(1 / 2)) :=
    le_trans (by rw [bandRadius_eq]; linarith [limitOffset_mem.1]) (Real.add_one_le_exp _)
  have := Real.log_le_log bandRadius_pos h
  rw [Real.log_exp] at this
  linarith

theorem bandWidth_le : bandWidth ≤ 6 := by
  rw [bandWidth]
  have h : Real.exp (-3) ≤ bandRadius := by
    rw [Real.exp_neg, bandRadius_eq]
    have : (5 : ℝ) ≤ Real.exp 3 := by
      have h1 := Real.add_one_le_exp (1 : ℝ)
      rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
      nlinarith [mul_le_mul h1 h1 (by norm_num) (Real.exp_pos _).le]
    calc (Real.exp 3)⁻¹ ≤ 1 / 5 := by rw [one_div]; exact inv_anti₀ (by norm_num) this
      _ ≤ _ := by linarith [limitOffset_mem.2]
  have := Real.log_le_log (Real.exp_pos _) h
  rw [Real.log_exp] at this
  linarith

theorem exp_sub_one_ne_zero {y : ℂ} (hy : y ∈ holeRegion) : Complex.exp (bandLog y) - 1 ≠ 0 := by
  refine sub_ne_zero.2 fun h => ?_
  have h1 := congrArg (‖·‖) h
  simp only [Complex.norm_exp, norm_one, Real.exp_eq_one_iff, bandLog_apply] at h1
  linarith [hy.1]

theorem isOpen_holeRegion : IsOpen holeRegion := by
  refine (isOpen_lt (f := fun y : ℂ => bandWidth * y.re) ?_ continuous_const).inter
    ((isOpen_lt (f := fun y : ℂ => |2 * Real.pi * y.im|) ?_ continuous_const).inter
      (isOpen_lt (g := fun y : ℂ => y.re) continuous_const ?_)) <;> fun_prop

theorem convex_holeRegion : Convex ℝ holeRegion := by
  intro y hy y' hy' a b ha hb hab
  simp only [holeRegion, mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.smul_re,
    Complex.smul_im, smul_eq_mul, abs_lt] at hy hy' ⊢
  obtain rfl : b = 1 - a := by linarith
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simpa using hy'
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩ <;>
    nlinarith [mul_lt_mul_of_pos_left hy.1 ha', mul_le_mul_of_nonneg_left hy'.1.le hb,
      mul_lt_mul_of_pos_left hy.2.1.1 ha', mul_le_mul_of_nonneg_left hy'.2.1.1.le hb,
      mul_lt_mul_of_pos_left hy.2.1.2 ha', mul_le_mul_of_nonneg_left hy'.2.1.2.le hb,
      mul_lt_mul_of_pos_left hy.2.2 ha', mul_le_mul_of_nonneg_left hy'.2.2.le hb]

theorem contDiffOn_holeParam : ContDiffOn ℝ ∞ holeParam holeRegion := by
  have h : ContDiff ℝ ∞ fun y => Complex.exp (bandLog y) :=
    (Complex.contDiff_exp (𝕜 := ℝ)).comp bandLog.contDiff
  refine (((contDiff_const (c := (2 : ℂ))).contDiffOn.mul
    (((contDiff_const (c := ((3 + limitOffset : ℝ) : ℂ))).mul h).sub
      (contDiff_const (c := ((3 - limitOffset : ℝ) : ℂ)))).contDiffOn).mul
        ((h.sub (contDiff_const (c := (1 : ℂ)))).contDiffOn.inv fun y hy =>
          exp_sub_one_ne_zero hy)).congr fun y _ => ?_
  simp only [holeParam, Pi.inv_apply, div_eq_mul_inv, mul_assoc]

/-- The derivative of the parameter with respect to the logarithm. -/
def holeFactor (ζ : ℂ) : ℂ :=
  -(2 * limitOffset : ℝ) / (Complex.cosh ζ - 1)

theorem hasFDerivAt_holeParam {y : ℂ} (hy : y ∈ holeRegion) :
    HasFDerivAt holeParam (holeFactor (bandLog y) • bandLog) y := by
  have hne := exp_sub_one_ne_zero hy
  have h1 : HasDerivAt (fun ζ => 2 * ((((3 + limitOffset : ℝ) : ℂ) * Complex.exp ζ -
      ((3 - limitOffset : ℝ) : ℂ)) / (Complex.exp ζ - 1))) (holeFactor (bandLog y))
        (bandLog y) := by
    have he := Complex.hasDerivAt_exp (bandLog y)
    refine ((((he.const_mul _).sub_const _).div (he.sub_const 1) hne).const_mul 2).congr_deriv ?_
    rw [holeFactor, Complex.cosh, Complex.exp_neg]
    have hE := Complex.exp_ne_zero (bandLog y)
    generalize Complex.exp (bandLog y) = t at hne hE ⊢
    have : (t + t⁻¹) / 2 - 1 = (t - 1) ^ 2 / (2 * t) := by field_simp; ring
    rw [this]
    field_simp
    push_cast
    ring
  have h2 := (h1.complexToReal_fderiv.comp y bandLog.hasFDerivAt)
  refine h2.congr_fderiv ?_
  ext v
  simp

/-- The real part of the derivative dominates the imaginary one, and is negative. -/
theorem holeFactor_dominates {y : ℂ} (hy : y ∈ holeRegion) :
    11 / 10 * |(holeFactor (bandLog y)).im| < -(holeFactor (bandLog y)).re := by
  set ζ := bandLog y with hζ
  have ha : ζ.re < -(2 / 5) := by simpa [ζ] using hy.1
  have hb : |ζ.im| < 13 / 100 := by simpa [ζ] using hy.2.1
  have hre : (Complex.cosh ζ - 1).re = Real.cosh ζ.re * Real.cos ζ.im - 1 := by
    rw [← Complex.re_add_im ζ, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_sin]
  have him : (Complex.cosh ζ - 1).im = Real.sinh ζ.re * Real.sin ζ.im := by
    rw [← Complex.re_add_im ζ, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_sin]
  have key : 11 / 10 * |(Complex.cosh ζ - 1).im| < (Complex.cosh ζ - 1).re := by
    have hc : 99155 / 100000 ≤ Real.cos ζ.im := by
      refine le_trans ?_ Real.one_sub_sq_div_two_le_cos
      nlinarith [abs_lt.1 hb]
    have hs : |Real.sin ζ.im| ≤ 13 / 100 := (Real.abs_sin_le_abs).trans hb.le
    rw [hre, him, abs_mul, Real.abs_sinh]
    set A := |ζ.re| with hA
    have hA' : 2 / 5 ≤ A := le_abs.2 (Or.inr (by linarith))
    rw [← Real.cosh_abs ζ.re, ← hA, Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
    set E := Real.exp A with hE
    have hE' : 148 / 100 ≤ E :=
        le_trans (by nlinarith) (Real.quadratic_le_exp_of_nonneg (abs_nonneg _))
    have hi : E * E⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    have hpos : 0 ≤ (E - E⁻¹) / 2 := by nlinarith [inv_pos.2 (show (0 : ℝ) < E by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hc (show 0 ≤ (E + E⁻¹) / 2 by positivity)
    have h2 := mul_le_mul_of_nonneg_left hs hpos
    nlinarith [mul_pos (show (0 : ℝ) < E - 1406 / 1000 by linarith)
      (show (0 : ℝ) < E - 96 / 100 by linarith)]
  have hN : 0 < Complex.normSq (Complex.cosh ζ - 1) := Complex.normSq_pos.2 fun h => by
    rw [h] at key
    simp at key
  have hl : 0 < 2 * limitOffset := by linarith [limitOffset_mem.1]
  rw [holeFactor, Complex.div_re, Complex.div_im]
  simp only [Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero,
    zero_mul, zero_div, zero_sub, add_zero]
  rw [abs_neg, abs_div, abs_mul, abs_neg, abs_of_pos hl, abs_of_pos hN, neg_div', ← mul_div_assoc,
    div_lt_div_iff_of_pos_right hN]
  nlinarith [mul_lt_mul_of_pos_left key hl]

/-- Against every vector the derivative is negative. -/
theorem inner_fderiv_holeParam_neg {y : ℂ} (hy : y ∈ holeRegion) {v : ℂ} (hv : v ≠ 0) :
    ((fderiv ℝ holeParam y) v * starRingEnd ℂ v).re < 0 := by
  rw [(hasFDerivAt_holeParam hy).fderiv, smul_apply, smul_eq_mul,
    bandLog_apply]
  have key := holeFactor_dominates hy
  set R := (holeFactor ⟨bandWidth * y.re, 2 * Real.pi * y.im⟩).re
  rw [bandLog_apply] at key
  set J := (holeFactor ⟨bandWidth * y.re, 2 * Real.pi * y.im⟩).im
  have ha := one_le_bandWidth
  have ha' := bandWidth_le
  have hp := Real.pi_gt_three
  have hp' := Real.pi_lt_d2
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  have hv' : 0 < bandWidth * v.re ^ 2 + 2 * Real.pi * v.im ^ 2 := by
    by_cases h0 : v.re = 0
    · have : v.im ≠ 0 := fun h1 => hv (Complex.ext h0 h1)
      positivity
    · positivity
  have hd : 0 ≤ bandWidth * v.re ^ 2 + 2 * Real.pi * v.im ^ 2 -
      10 / 11 * (2 * Real.pi - bandWidth) * |v.re * v.im| := by
    have hc : (10 / 11 * (2 * Real.pi - bandWidth)) ^ 2 ≤ 4 * (bandWidth * (2 * Real.pi)) := by
      nlinarith
    rw [abs_mul]
    have h4 : 0 ≤ 4 * bandWidth * (bandWidth * v.re ^ 2 + 2 * Real.pi * v.im ^ 2 -
        10 / 11 * (2 * Real.pi - bandWidth) * (|v.re| * |v.im|)) := by
      have h5 := mul_le_mul_of_nonneg_right hc (sq_nonneg |v.im|)
      have h6 := sq_nonneg (2 * bandWidth * |v.re| - 10 / 11 * (2 * Real.pi - bandWidth) * |v.im|)
      rw [← sq_abs v.re, ← sq_abs v.im]
      nlinarith only [h5, h6]
    exact nonneg_of_mul_nonneg_right h4 (by linarith)
  have hR : R < 0 := by linarith [abs_nonneg J]
  have hcross : |J * ((2 * Real.pi - bandWidth) * (v.re * v.im))| ≤
      |J| * ((2 * Real.pi - bandWidth) * |v.re * v.im|) := by
    rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < 2 * Real.pi - bandWidth)]
  simp only [bandLog_apply]
  set k := 2 * Real.pi - bandWidth with hk
  have h1 := mul_le_mul_of_nonneg_right key.le
    (mul_nonneg (by linarith : (0 : ℝ) ≤ k) (abs_nonneg (v.re * v.im)))
  have h2 : 10 / 11 * k * |v.re * v.im| < bandWidth * v.re ^ 2 + 2 * Real.pi * v.im ^ 2 ∨
      10 / 11 * k * |v.re * v.im| = bandWidth * v.re ^ 2 + 2 * Real.pi * v.im ^ 2 :=
    (sub_nonneg.1 hd).lt_or_eq
  have h3 := (abs_le.1 hcross).1
  rcases h2 with h2 | h2
  · nlinarith [mul_lt_mul_of_neg_left h2 hR]
  · have : 0 < |v.re * v.im| := (abs_nonneg _).lt_of_ne fun h0 => by simp [← h0] at h2; linarith
    nlinarith [mul_lt_mul_of_pos_right key (mul_pos (by linarith : 0 < k) this)]

/-- The segment from the identity to minus a tenth of the parameter. -/
def holeSegment (s : ℝ) (y : ℂ) : ℂ :=
  (1 - s) • y - (s / 10) • holeParam y

theorem inner_fderiv_holeSegment_pos {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {y : ℂ}
    (hy : y ∈ holeRegion) {v : ℂ} (hv : v ≠ 0) :
    HasFDerivAt (holeSegment s) ((1 - s) • ContinuousLinearMap.id ℝ ℂ -
      (s / 10) • fderiv ℝ holeParam y) y ∧
      0 < ((((1 - s) • ContinuousLinearMap.id ℝ ℂ - (s / 10) • fderiv ℝ holeParam y) v) *
        starRingEnd ℂ v).re := by
  refine ⟨((hasFDerivAt_id y).const_smul (1 - s)).sub
    ((hasFDerivAt_holeParam hy).differentiableAt.hasFDerivAt.const_smul (s / 10)), ?_⟩
  have h := inner_fderiv_holeParam_neg hy hv
  have hn : 0 < Complex.normSq v := Complex.normSq_pos.2 hv
  simp only [sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, sub_mul, smul_mul_assoc, Complex.sub_re, Complex.smul_re,
    Complex.mul_conj, Complex.ofReal_re, smul_eq_mul]
  rcases hs.1.eq_or_lt with rfl | h0
  · simpa using hn
  nlinarith [mul_nonneg (sub_nonneg.2 hs.2) hn.le, mul_neg_of_pos_of_neg h0 h]

/-- The segments are injective on the region. -/
theorem injOn_holeSegment {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    InjOn (holeSegment s) holeRegion := by
  intro y hy y' hy' h
  by_contra hne
  have hv : y' - y ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  set γ : ℝ → ℝ := fun t => (holeSegment s (y + t • (y' - y)) * starRingEnd ℂ (y' - y)).re
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, y + t • (y' - y) ∈ holeRegion := fun t ht =>
    convex_holeRegion.add_smul_sub_mem hy hy' ht
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, ∃ d > (0 : ℝ), HasDerivAt γ d t := fun t ht => by
    obtain ⟨h1, h2⟩ := inner_fderiv_holeSegment_pos hs (hmem t ht) hv
    refine ⟨_, h2, ?_⟩
    have h3 : HasDerivAt (fun t : ℝ => y + t • (y' - y)) (y' - y) t := by
      simpa using ((hasDerivAt_id t).smul_const (y' - y)).const_add y
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
      ((h1.comp_hasDerivAt t h3).mul_const (starRingEnd ℂ (y' - y)))
  have hmono : StrictMonoOn γ (Icc 0 1) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun t ht => (hd t ht).choose_spec.2.continuousAt.continuousWithinAt) fun t ht => by
      obtain ⟨d, hd0, hd'⟩ := hd t (interior_subset ht)
      rwa [hd'.deriv]
  have h01 := hmono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
  simp [γ, h] at h01

/-- The first circle, doubled, goes into a small disc about `11 / 20`. -/
theorem bandMap_half_mem {w : ℂ} (hw : ‖w‖ ≤ 1) :
    |(bandMap (w / 2)).im| ≤ 13 / 100 * ((bandMap (w / 2)).re - 1 / 50) ∧
      bandRadius < ‖bandMap (w / 2)‖ ∧ ‖bandMap (w / 2)‖ ≤ 63 / 100 := by
  set p : ℝ := 3 - limitOffset
  set q : ℝ := 3 + limitOffset
  set z := w / 2
  have hz : z.re ^ 2 + z.im ^ 2 ≤ 1 / 4 := by
    have h1 : ‖z‖ ≤ 1 / 2 := by simp [z]; linarith
    have h2 := mul_self_le_mul_self (norm_nonneg z) h1
    rw [Complex.norm_mul_self_eq_normSq, Complex.normSq_apply] at h2
    linarith
  have hl := limitOffset_mem
  have hl2 := limitOffset_sq
  have hzre : z.re ≤ 1 / 2 ∧ -(1 / 2) ≤ z.re := by constructor <;> nlinarith
  have hzim : |z.im| ≤ 1 / 2 := abs_le.2 (by constructor <;> nlinarith)
  set N := (z.re - q) ^ 2 + z.im ^ 2 with hN
  have hNpos : 0 < N := by nlinarith
  have hre : (bandMap z).re = ((z.re - p) * (z.re - q) + z.im ^ 2) / N := by
    simp [bandMap, Complex.div_re, Complex.normSq_apply, hN, p, q]
    ring
  have him : (bandMap z).im = -(2 * limitOffset * z.im) / N := by
    simp [bandMap, Complex.div_im, Complex.normSq_apply, hN, q]
    ring
  have hsq : ‖bandMap z‖ ^ 2 = ((z.re - p) ^ 2 + z.im ^ 2) / N := by
    rw [Complex.sq_norm, bandMap, map_div₀]
    simp [Complex.normSq_apply, hN, p, q]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [him, hre, abs_div, abs_of_pos hNpos, abs_neg, abs_mul, abs_of_pos (by linarith),
      div_sub' hNpos.ne', ← mul_div_assoc, div_le_div_iff_of_pos_right hNpos]
    have h2l : 2 * limitOffset * |z.im| ≤ 7 / 4 * |z.im| := by nlinarith [abs_nonneg z.im]
    simp only [hN, p, q]
    nlinarith [sq_nonneg (z.re - 1 / 5), sq_nonneg (|z.im| - 23 / 50), sq_abs z.im]
  · refine (sq_lt_sq₀ bandRadius_pos.le (norm_nonneg _)).1 ?_
    rw [hsq, lt_div_iff₀ hNpos, bandRadius_eq]
    nlinarith
  · refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 ?_
    rw [hsq, div_le_iff₀ hNpos]
    nlinarith

/-- The coordinates of the disc lie in the region. -/
theorem holeCoord_mem {w : ℂ} (hw : ‖w‖ ≤ 1) : holeCoord w ∈ holeRegion := by
  obtain ⟨h1, h2, h3⟩ := bandMap_half_mem hw
  set t := bandMap (w / 2)
  have hpos : 0 < ‖t‖ := bandRadius_pos.trans h2
  have hre : 0 < t.re := by
    by_contra h0
    nlinarith [abs_nonneg t.im]
  have harg : |Complex.arg t| < 13 / 100 := by
    rw [Complex.arg_of_re_nonneg hre.le]
    have ht : |t.im| / ‖t‖ ≤ 126 / 1000 := by
      rw [div_le_iff₀ hpos]
      nlinarith [Complex.re_le_norm t]
    obtain ⟨hlo, hhi⟩ := abs_le.1 (Complex.abs_im_div_norm_le_one t)
    have hmem : t.im / ‖t‖ ∈ Icc (-(126 / 1000) : ℝ) (126 / 1000) := by
      rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hpos]
      exact ht
    rw [abs_lt, Real.lt_arcsin_iff_sin_lt ⟨by linarith [Real.pi_gt_three], by
      linarith [Real.pi_gt_three]⟩ ⟨hlo, hhi⟩, Real.arcsin_lt_iff_lt_sin ⟨hlo, hhi⟩
      ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩]
    have hs := Real.sin_gt_sub_cube (show (0 : ℝ) < 13 / 100 by norm_num)
    rw [Real.sin_neg]
    constructor <;> linarith [hmem.1, hmem.2]
  refine ⟨?_, ?_, ?_⟩
  · rw [show (holeCoord w).re = Real.log ‖t‖ / bandWidth from rfl,
      mul_div_cancel₀ _ bandWidth_pos.ne', Real.log_lt_iff_lt_exp hpos]
    refine h3.trans_lt ?_
    have : (4 / 5 : ℝ) ≤ Real.exp (-(1 / 5)) := le_trans (by norm_num) (Real.add_one_le_exp _)
    rw [show -(2 / 5 : ℝ) = -(1 / 5) + -(1 / 5) by norm_num, Real.exp_add]
    nlinarith
  · rw [show (holeCoord w).im = Complex.arg t / (2 * Real.pi) from rfl,
      mul_div_cancel₀ _ (by positivity)]
    exact harg
  · show -(1 / 2 : ℝ) < Real.log ‖t‖ / bandWidth
    rw [lt_div_iff₀ bandWidth_pos]
    have := Real.log_lt_log bandRadius_pos h2
    simp only [bandWidth]
    linarith

theorem bandLog_holeCoord (w : ℂ) : bandLog (holeCoord w) = Complex.log (bandMap (w / 2)) := by
  rw [bandLog_apply]
  have := bandWidth_pos.ne'
  have := Real.pi_ne_zero
  apply Complex.ext <;> simp only [holeCoord, Complex.log_re, Complex.log_im] <;> field_simp

/-- The parameter inverts the coordinates. -/
theorem holeParam_holeCoord {w : ℂ} (hw : ‖w‖ ≤ 1) : holeParam (holeCoord w) = w := by
  have ht : bandMap (w / 2) ≠ 0 :=
    norm_pos_iff.1 (bandRadius_pos.trans (bandMap_half_mem hw).2.1)
  have hne := exp_sub_one_ne_zero (holeCoord_mem hw)
  rw [bandLog_holeCoord, Complex.exp_log ht] at hne
  rw [holeParam, bandLog_holeCoord, Complex.exp_log ht]
  have hq : w / 2 - ((3 + limitOffset : ℝ) : ℂ) ≠ 0 := fun h => ht (by rw [bandMap, h, div_zero])
  rw [bandMap] at hne ⊢
  set q : ℂ := ((3 + limitOffset : ℝ) : ℂ) with hq'
  set p : ℂ := ((3 - limitOffset : ℝ) : ℂ) with hp'
  have hqp : q - p ≠ 0 := by
    rw [hq', hp', ← Complex.ofReal_sub, Complex.ofReal_ne_zero]
    linarith [limitOffset_mem.1]
  have h1 : (w / 2 - p) / (w / 2 - q) - 1 = (q - p) / (w / 2 - q) := by
    rw [div_sub_one hq]
    ring
  rw [h1, div_div_eq_mul_div, sub_mul, mul_assoc q, div_mul_cancel₀ _ hq]
  field_simp
  ring

/-- The open square about the origin in which the motion takes place. -/
def holeSquare : Set ℂ :=
  {y | |y.re| < 1 / 2 ∧ |y.im| < 1 / 4}

/-- **The straightening.**  A motion supported in the square which ends, near the disc, at minus a
tenth of its parameter. -/
theorem exists_holeMotion : ∃ Θ : ℝ → ℂ → ℂ, IsSupportedFamily holeSquare Θ ∧
    (∀ᶠ y in 𝓝ˢ (holeCoord '' closedBall 0 1), Θ 1 y = -(1 / 10 : ℝ) • holeParam y) ∧
    ∃ τ : ℝ → ℝ, (∀ t, τ t ∈ Icc (0 : ℝ) 1) ∧
      ∀ᶠ y in 𝓝ˢ (holeCoord '' closedBall 0 1), ∀ t, Θ t y = holeSegment (τ t) y := by
  have hK : IsCompact (holeCoord '' closedBall 0 1) := by
    refine (isCompact_closedBall _ _).image_of_continuousOn fun w hw => ?_
    have hw' := mem_closedBall_zero_iff.1 hw
    obtain ⟨h1, h2, -⟩ := bandMap_half_mem hw'
    have ht : bandMap (w / 2) ∈ Complex.slitPlane := by
      refine Or.inl ?_
      by_contra h0
      have hn := bandRadius_pos.trans h2
      nlinarith [abs_nonneg (bandMap (w / 2)).im,
        Complex.norm_le_abs_re_add_abs_im (bandMap (w / 2)),
        abs_of_nonpos (not_lt.1 h0)]
    have hq : w / 2 - ((3 + limitOffset : ℝ) : ℂ) ≠ 0 := fun h => by
      have h0 : bandMap (w / 2) = 0 := by rw [bandMap, h, div_zero]
      simp [h0] at ht
    have hb : ContinuousAt (fun w => bandMap (w / 2)) w := by
      unfold bandMap
      exact ((continuousAt_id.div_const 2).sub continuousAt_const).div
        ((continuousAt_id.div_const 2).sub continuousAt_const) hq
    have h := (hb.clog ht)
    have : holeCoord = fun w => (⟨(Complex.log (bandMap (w / 2))).re / bandWidth,
        (Complex.log (bandMap (w / 2))).im / (2 * Real.pi)⟩ : ℂ) := by
      funext w
      simp [holeCoord, Complex.log_re, Complex.log_im]
    rw [this]
    exact (Complex.equivRealProdCLM.symm.continuous.continuousAt.comp
      ((Complex.continuous_re.continuousAt.comp h).div_const _ |>.prodMk
        ((Complex.continuous_im.continuousAt.comp h).div_const _))).continuousWithinAt
  have hKW : holeCoord '' closedBall 0 1 ⊆ holeRegion :=
    image_subset_iff.2 fun w hw => holeCoord_mem (mem_closedBall_zero_iff.1 hw)
  have hf : ContDiffOn ℝ ∞ (uncurry holeSegment) (univ ×ˢ holeRegion) :=
    ((contDiffOn_const.sub contDiffOn_fst).smul contDiffOn_snd).sub
      ((contDiffOn_fst.div_const 10).smul
        (contDiffOn_holeParam.comp contDiffOn_snd fun p hp => hp.2))
  have hmaps : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ holeCoord '' closedBall 0 1,
      holeSegment s y ∈ holeSquare := by
    intro s hs y hy
    obtain ⟨w, hw, rfl⟩ := hy
    have hw' := mem_closedBall_zero_iff.1 hw
    obtain ⟨h1, h2, h3⟩ := holeCoord_mem hw'
    have hwre := (Complex.abs_re_le_norm w).trans hw'
    have hwim := (Complex.abs_im_le_norm w).trans hw'
    have h1' : (holeCoord w).re < 0 := by nlinarith [bandWidth_pos]
    rw [abs_lt] at h2
    have h2l : -(1 / 4 : ℝ) < (holeCoord w).im := by nlinarith [Real.pi_gt_three]
    have h2r : (holeCoord w).im < 1 / 4 := by nlinarith [Real.pi_gt_three]
    simp only [holeSquare, holeSegment, holeParam_holeCoord hw', mem_ofPred_eq, Complex.sub_re,
      Complex.sub_im, Complex.smul_re, Complex.smul_im, smul_eq_mul, abs_lt]
    rw [abs_le] at hwre hwim
    constructor <;> constructor <;> nlinarith [hs.1, hs.2]
  obtain ⟨Θ, τ, hΘ, -, -, -, hτ, hτI, hev⟩ := Manifold.exists_supportedFamily_extending hK
    isOpen_holeRegion hKW hf (fun y _ => by simp [holeSegment])
    (show IsOpen holeSquare by
      refine (isOpen_lt (f := fun y : ℂ => |y.re|) ?_ continuous_const).inter
        (isOpen_lt (f := fun y : ℂ => |y.im|) ?_ continuous_const) <;> fun_prop)
    isOpen_empty (fun s y hy => hy.1.elim) (fun s hs => (injOn_holeSegment hs).mono hKW)
    (fun s hs y hy => by
      have hinj : Injective (fderiv ℝ (holeSegment s) y) := by
        refine (injective_iff_map_eq_zero _).2 fun v hv => by_contra fun hv0 => ?_
        obtain ⟨h1, h2⟩ := inner_fderiv_holeSegment_pos hs (hKW hy) hv0
        rw [h1.fderiv] at hv
        rw [hv] at h2
        simp at h2
      exact ⟨hinj, (LinearMap.injective_iff_surjective
        (f := (fderiv ℝ (holeSegment s) y).toLinearMap)).1 hinj⟩)
    (fun s hs y hy => Or.inl (hmaps s hs y hy))
  exact ⟨Θ, hΘ, hev.mono fun y hy => by rw [hy 1, hτ]; simp [holeSegment], τ, hτI, hev⟩

end BordismPresentation.ModularFunctor

end
