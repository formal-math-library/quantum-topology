/-
Lemmas only: the map of the circle that doubles a sheet.
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Doubling a sheet

With `r = √(1 - δ²)` the map `z ↦ -z (z - r) / (1 - r z)` winds twice round the circle, takes the
value one just at the two points with real part `r` and minus one at one.  Its extension to the
plane below is such that at these points the differential of the imaginary part is a positive
multiple of that of the imaginary part.  So composed with the map of a sheet it has two parallel
copies of the sheet, and between them its gauge and the ratio of its imaginary part to the gauge
are the elementary functions of the imaginary part below.

## Main definitions

* `FloerLinks.Detection.doubledMap`
* `FloerLinks.Detection.doubledGauge`, `FloerLinks.Detection.doubledSlope`

## Main results

* `FloerLinks.Detection.normSq_doubledMap_sub_one`, `FloerLinks.Detection.im_doubledMap`
* `FloerLinks.Detection.doubledGauge_lt`, `FloerLinks.Detection.mul_doubledSlope_le`
* `FloerLinks.Detection.doubledSlope_div_le`, `FloerLinks.Detection.exists_le_doubledSlope`
-/

open Set
open scoped ContDiff

noncomputable section

namespace FloerLinks.Detection

variable {δ f a b : ℝ} {z : ℂ}

/-- The real part of the two points that are carried to one. -/
def doubledEnd (δ : ℝ) : ℝ := √(1 - δ ^ 2)

/-- The denominator: the squared norm of `1 - r z`, kept positive off the circle. -/
def doubledDen (δ : ℝ) (z : ℂ) : ℝ :=
  Complex.normSq (1 - doubledEnd δ * z) + (Complex.normSq z - 1) ^ 2

/-- The doubling map: on the circle it is `z ↦ -z (z - r) / (1 - r z)`. -/
def doubledMap (δ : ℝ) (z : ℂ) : ℂ :=
  ⟨1 - 2 * (z.re - doubledEnd δ) ^ 2 / doubledDen δ z,
    (z.im / doubledEnd δ * (Complex.normSq z - 1) - 2 * z.im * (z.re - doubledEnd δ)) /
      doubledDen δ z⟩

/-- The gauge between the copies, in the imaginary part. -/
def doubledGauge (δ f : ℝ) : ℝ :=
  4 * (√(1 - f ^ 2) - doubledEnd δ) ^ 2 /
    ((1 - doubledEnd δ) ^ 2 + 2 * doubledEnd δ * (1 - √(1 - f ^ 2)))

/-- Minus the imaginary part over the gauge between the copies. -/
def doubledSlope (δ f : ℝ) : ℝ := f / (2 * (√(1 - f ^ 2) - doubledEnd δ))

/-- The end is not negative. -/
theorem doubledEnd_nonneg (δ : ℝ) : 0 ≤ doubledEnd δ := Real.sqrt_nonneg _

/-- The end is less than one. -/
theorem doubledEnd_lt_one (hδ : δ ≠ 0) : doubledEnd δ < 1 := by
  rw [doubledEnd, Real.sqrt_lt' one_pos]
  have := sq_pos_of_ne_zero hδ
  linarith

/-- The denominator is positive. -/
theorem doubledDen_pos (hδ : δ ≠ 0) (z : ℂ) : 0 < doubledDen δ z := by
  refine (add_nonneg (Complex.normSq_nonneg _) (sq_nonneg _)).lt_of_ne' fun h => ?_
  obtain ⟨h₁, h₂⟩ := (add_eq_zero_iff_of_nonneg (Complex.normSq_nonneg _) (sq_nonneg _)).1 h
  have hz : (doubledEnd δ : ℂ) * z = 1 := (sub_eq_zero.1 (Complex.normSq_eq_zero.1 h₁)).symm
  have hn := congrArg Complex.normSq hz
  rw [map_mul, map_one, Complex.normSq_ofReal] at hn
  have hz1 : Complex.normSq z = 1 := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h₂)
  rw [hz1, mul_one] at hn
  nlinarith [doubledEnd_nonneg δ, doubledEnd_lt_one hδ]

/-- The denominator is smooth. -/
theorem contDiff_doubledDen (δ : ℝ) : ContDiff ℝ ∞ (doubledDen δ) := by
  have hn : ContDiff ℝ ∞ fun z : ℂ => Complex.normSq z := by
    simp only [Complex.normSq_apply]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  exact (hn.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))).add
    ((hn.sub contDiff_const).pow 2)

/-- The doubling map is smooth. -/
theorem contDiff_doubledMap (hδ : δ ≠ 0) : ContDiff ℝ ∞ (doubledMap δ) := by
  have hn : ContDiff ℝ ∞ fun z : ℂ => Complex.normSq z := by
    simp only [Complex.normSq_apply]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  have hre : ContDiff ℝ ∞ fun z : ℂ => z.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ fun z : ℂ => z.im := Complex.imCLM.contDiff
  have hd := (contDiff_doubledDen δ).inv fun z => (doubledDen_pos hδ z).ne'
  exact Complex.equivRealProdCLM.symm.contDiff.comp
    ((contDiff_const.sub ((contDiff_const.mul ((hre.sub contDiff_const).pow 2)).mul hd)).prodMk
      ((((him.div_const _).mul (hn.sub contDiff_const)).sub
        ((contDiff_const.mul him).mul (hre.sub contDiff_const))).mul hd))

/-- On the circle the denominator is linear in the real part. -/
theorem doubledDen_of_norm (hz : ‖z‖ = 1) :
    doubledDen δ z = (1 - doubledEnd δ) ^ 2 + 2 * doubledEnd δ * (1 - z.re) := by
  have h : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
  simp only [doubledDen, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  linear_combination (doubledEnd δ ^ 2 + (z.re * z.re + z.im * z.im - 1)) * h

/-- The doubling map in coordinates. -/
theorem doubledMap_eq (hz : ‖z‖ = 1) :
    doubledMap δ z =
      ⟨1 - 2 * (z.re - doubledEnd δ) ^ 2 / doubledDen δ z,
        -(2 * z.im * (z.re - doubledEnd δ)) / doubledDen δ z⟩ := by
  simp [doubledMap, Complex.normSq_eq_norm_sq, hz]

/-- The doubling map keeps the circle. -/
theorem norm_doubledMap (hδ : δ ≠ 0) (hz : ‖z‖ = 1) : ‖doubledMap δ z‖ = 1 := by
  have hd := (doubledDen_pos hδ z).ne'
  have h : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← Complex.normSq_eq_norm_sq,
    doubledMap_eq hz, Complex.normSq_mk]
  field_simp
  linear_combination 4 * (z.re - doubledEnd δ) ^ 2 * (h - doubledDen_of_norm (δ := δ) hz)

/-- At the ends the imaginary part of the doubling map moves as a positive multiple of the
imaginary part. -/
theorem hasFDerivAt_im_doubledMap (hδ : δ ≠ 0) (hδ₁ : δ ^ 2 < 1) (hz : ‖z‖ = 1)
    (hre : z.re = doubledEnd δ) :
    HasFDerivAt (fun w => (doubledMap δ w).im) ((2 / doubledEnd δ) • Complex.imCLM) z := by
  set r := doubledEnd δ with hr
  have hr0 : r ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  have h : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
  have hn : Complex.normSq z - 1 = 0 := by
    rw [Complex.normSq_eq_norm_sq, hz, one_pow, sub_self]
  have hI : HasFDerivAt (fun w : ℂ => w.im) Complex.imCLM z := Complex.imCLM.hasFDerivAt
  have hR : HasFDerivAt (fun w : ℂ => w.re) Complex.reCLM z := Complex.reCLM.hasFDerivAt
  have hN : HasFDerivAt (fun w : ℂ => Complex.normSq w - 1)
      ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM) z := by
    simp only [Complex.normSq_apply]
    refine (((hR.mul hR).add (hI.mul hI)).sub_const 1).congr_fderiv
      (ContinuousLinearMap.ext fun v => ?_)
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, Complex.reCLM_apply,
      Complex.imCLM_apply]
    ring
  have hnum := ((hI.mul_const r⁻¹).mul hN).sub ((hI.const_mul 2).mul (hR.sub_const r))
  have hinv := (hasDerivAt_inv (doubledDen_pos hδ z).ne').comp_hasFDerivAt z
    ((contDiff_doubledDen δ).differentiable (by simp) z).hasFDerivAt
  refine (hnum.mul hinv).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  have hD : doubledDen δ z = z.im * z.im := by
    rw [doubledDen_of_norm hz, hre, ← hr]
    rw [hre] at h
    linear_combination -h
  have hf : z.im ≠ 0 := fun hf => (doubledDen_pos hδ z).ne' (by rw [hD, hf, mul_zero])
  simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, smul_eq_mul,
    Complex.reCLM_apply, Complex.imCLM_apply, Pi.mul_apply, Pi.sub_apply, Function.comp_apply,
    hn, hre, sub_self, hD, mul_zero, zero_mul, add_zero, zero_add]
  field_simp
  ring

/-- The gauge of the doubling map. -/
theorem normSq_doubledMap_sub_one (hδ : δ ≠ 0) (hz : ‖z‖ = 1) :
    Complex.normSq (doubledMap δ z - 1) = 4 * (z.re - doubledEnd δ) ^ 2 / doubledDen δ z := by
  have h := norm_doubledMap hδ hz
  have hn : (doubledMap δ z).re * (doubledMap δ z).re + (doubledMap δ z).im * (doubledMap δ z).im
      = 1 := by rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, h, one_pow]
  have hre : (doubledMap δ z).re = 1 - 2 * (z.re - doubledEnd δ) ^ 2 / doubledDen δ z := by
    rw [doubledMap_eq hz]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  linear_combination hn - 2 * hre

/-- The value one is taken just at the end. -/
theorem doubledMap_eq_one_iff (hδ : δ ≠ 0) (hz : ‖z‖ = 1) :
    doubledMap δ z = 1 ↔ z.re = doubledEnd δ := by
  rw [← sub_eq_zero, ← Complex.normSq_eq_zero, normSq_doubledMap_sub_one hδ hz,
    div_eq_zero_iff, or_iff_left (doubledDen_pos hδ z).ne', mul_eq_zero,
    or_iff_right (four_ne_zero (α := ℝ)), pow_eq_zero_iff two_ne_zero, sub_eq_zero]

/-- On the right half circle the real part is a root. -/
theorem re_eq_sqrt (hz : ‖z‖ = 1) (hre : 0 ≤ z.re) : z.re = √(1 - z.im ^ 2) := by
  have h : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
  rw [show 1 - z.im ^ 2 = z.re ^ 2 by linarith, Real.sqrt_sq hre]

/-- The gauge between the copies. -/
theorem normSq_doubledMap_sub_one_of_re (hδ : δ ≠ 0) (hz : ‖z‖ = 1) (hre : 0 ≤ z.re) :
    Complex.normSq (doubledMap δ z - 1) = doubledGauge δ z.im := by
  rw [normSq_doubledMap_sub_one hδ hz, doubledDen_of_norm hz, re_eq_sqrt hz hre, doubledGauge]

/-- Between the copies the real part is beyond the end. -/
theorem doubledEnd_lt_sqrt (hδ : δ ^ 2 ≤ 1) (hf : |f| < |δ|) :
    doubledEnd δ < √(1 - f ^ 2) := by
  have := sq_lt_sq.2 hf
  exact (Real.sqrt_lt_sqrt_iff (by linarith)).2 (by linarith)

/-- The imaginary part between the copies. -/
theorem im_doubledMap (hδ : δ ≠ 0) (hδ₁ : δ ^ 2 ≤ 1) (hz : ‖z‖ = 1) (hre : 0 ≤ z.re)
    (hf : |z.im| < |δ|) :
    (doubledMap δ z).im = -(doubledGauge δ z.im * doubledSlope δ z.im) := by
  have h := doubledEnd_lt_sqrt hδ₁ hf
  rw [← normSq_doubledMap_sub_one_of_re hδ hz hre, normSq_doubledMap_sub_one hδ hz,
    doubledMap_eq hz, doubledSlope, ← re_eq_sqrt hz hre]
  rw [← re_eq_sqrt hz hre] at h
  have := (doubledDen_pos hδ z).ne'
  have := (sub_pos.2 h).ne'
  field_simp
  ring

/-- The gauge at the middle is four. -/
theorem doubledGauge_zero (hδ : δ ≠ 0) : doubledGauge δ 0 = 4 := by
  have := (sub_pos.2 (doubledEnd_lt_one hδ)).ne'
  simp [doubledGauge]
  field_simp

/-- The gauge is even. -/
@[simp] theorem doubledGauge_neg (δ f : ℝ) : doubledGauge δ (-f) = doubledGauge δ f := by
  simp [doubledGauge]

/-- The slope is odd. -/
@[simp] theorem doubledSlope_neg (δ f : ℝ) : doubledSlope δ (-f) = -doubledSlope δ f := by
  simp [doubledSlope, neg_div]

/-- The gauge vanishes at the ends. -/
theorem doubledGauge_self (δ : ℝ) : doubledGauge δ δ = 0 := by
  simp [doubledGauge, doubledEnd]

/-- The slope is continuous between the copies. -/
theorem continuousOn_doubledSlope (hδ : δ ^ 2 ≤ 1) :
    ContinuousOn (doubledSlope δ) {f | |f| < |δ|} := by
  refine continuousOn_id.div (by fun_prop) fun f hf => ?_
  exact (mul_pos two_pos (sub_pos.2 (doubledEnd_lt_sqrt hδ hf))).ne'

/-- The gauge is continuous. -/
theorem continuous_doubledGauge (hδ : δ ≠ 0) : Continuous (doubledGauge δ) := by
  refine Continuous.div (by fun_prop) (by fun_prop) fun f => ne_of_gt ?_
  have h₁ := sq_pos_of_pos (sub_pos.2 (doubledEnd_lt_one hδ))
  have h₂ : √(1 - f ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by linarith [sq_nonneg f])
  have := mul_nonneg (mul_nonneg two_pos.le (doubledEnd_nonneg δ)) (sub_nonneg.2 h₂)
  linarith

/-- **The gauge falls** away from the middle. -/
theorem doubledGauge_lt (hδ : 0 < δ) (hδ₁ : δ ^ 2 ≤ 1) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ δ) :
    doubledGauge δ b < doubledGauge δ a := by
  set r := doubledEnd δ with hr
  have hr0 : 0 ≤ r := doubledEnd_nonneg δ
  have hr1 : 0 < 1 - r := sub_pos.2 (doubledEnd_lt_one hδ.ne')
  have hca : √(1 - b ^ 2) < √(1 - a ^ 2) :=
    Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
  have hcb : r ≤ √(1 - b ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have hca1 : √(1 - a ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith)
  have hDa : 0 < (1 - r) ^ 2 + 2 * r * (1 - √(1 - a ^ 2)) :=
    add_pos_of_pos_of_nonneg (pow_pos hr1 2) (mul_nonneg (by linarith) (by linarith))
  have hDb : (1 - r) ^ 2 + 2 * r * (1 - √(1 - a ^ 2)) ≤
      (1 - r) ^ 2 + 2 * r * (1 - √(1 - b ^ 2)) := by
    have := mul_le_mul_of_nonneg_left hca.le hr0
    linarith
  rw [doubledGauge, doubledGauge, ← hr]
  refine (div_le_div_of_nonneg_left (by positivity) hDa hDb).trans_lt
    (div_lt_div_of_pos_right ?_ hDa)
  nlinarith

/-- **The slope climbs faster than linearly.** -/
theorem mul_doubledSlope_le (hδ : δ ^ 2 ≤ 1) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < δ) :
    b * doubledSlope δ a ≤ a * doubledSlope δ b := by
  have h : ∀ x, 0 ≤ x → x ≤ b → doubledEnd δ < √(1 - x ^ 2) := fun x h0 h1 =>
    doubledEnd_lt_sqrt hδ (by rw [abs_of_nonneg h0, abs_of_pos (by linarith)]; linarith)
  have hmono : √(1 - b ^ 2) ≤ √(1 - a ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  rw [doubledSlope, doubledSlope, mul_div_assoc', mul_div_assoc', mul_comm b a]
  exact div_le_div_of_nonneg_left (mul_nonneg ha (ha.trans hab))
    (mul_pos two_pos (sub_pos.2 (h b (ha.trans hab) le_rfl))) (by linarith)

/-- The slope has the sign of the imaginary part. -/
theorem doubledSlope_nonneg (hδ : δ ^ 2 ≤ 1) (ha : 0 ≤ a) (haδ : a < δ) :
    0 ≤ doubledSlope δ a :=
  div_nonneg ha (mul_pos two_pos (sub_pos.2 (doubledEnd_lt_sqrt hδ
    (by rw [abs_of_nonneg ha, abs_of_pos (ha.trans_lt haδ)]; exact haδ)))).le

/-- The slope over the gauge climbs. -/
theorem doubledSlope_div_le (hδ : 0 < δ) (hδ₁ : δ ^ 2 ≤ 1) (ha : -δ < a) (hab : a ≤ b)
    (hb : b < δ) : doubledSlope δ a / doubledGauge δ a ≤ doubledSlope δ b / doubledGauge δ b := by
  have hpos : ∀ x, 0 ≤ x → x < δ → 0 < doubledGauge δ x := fun x h0 h1 =>
    (doubledGauge_self δ).ge.trans_lt (doubledGauge_lt hδ hδ₁ h0 h1 le_rfl)
  have hmono : ∀ x y, 0 ≤ x → x ≤ y → y < δ →
      doubledSlope δ x / doubledGauge δ x ≤ doubledSlope δ y / doubledGauge δ y := fun x y h0 h1 h2 => by
    rcases h1.eq_or_lt with rfl | hlt
    · exact le_rfl
    have hs : doubledSlope δ x ≤ doubledSlope δ y := by
      have hm := mul_doubledSlope_le hδ₁ h0 h1 h2
      have hy : 0 < y := h0.trans_lt hlt
      refine le_of_mul_le_mul_left (hm.trans ?_) hy
      exact mul_le_mul_of_nonneg_right h1 (doubledSlope_nonneg hδ₁ hy.le h2)
    exact div_le_div₀ (doubledSlope_nonneg hδ₁ (h0.trans h1) h2) hs (hpos y (h0.trans h1) h2)
      (doubledGauge_lt hδ hδ₁ h0 hlt h2.le).le
  rcases le_total 0 a with h | h
  · exact hmono a b h hab hb
  have hneg : ∀ x, doubledSlope δ (-x) / doubledGauge δ (-x) =
      -(doubledSlope δ x / doubledGauge δ x) := fun x => by simp [neg_div]
  rcases le_total 0 b with h' | h'
  · have h₁ := hmono 0 (-a) le_rfl (neg_nonneg.2 h) (by linarith)
    have h₂ := hmono 0 b le_rfl h' hb
    rw [hneg] at h₁
    have h₀ : doubledSlope δ 0 = 0 := by simp [doubledSlope]
    rw [h₀, zero_div] at h₁ h₂
    linarith
  · have h₁ := hmono (-b) (-a) (neg_nonneg.2 h') (neg_le_neg hab) (by linarith)
    simp only [hneg] at h₁
    linarith

/-- The slope is unbounded towards the ends. -/
theorem exists_le_doubledSlope (hδ : 0 < δ) (hδ₁ : δ ^ 2 ≤ 1) (K : ℝ) :
    ∃ f, 0 ≤ f ∧ f < δ ∧ ∀ x, f ≤ x → x < δ → K ≤ doubledSlope δ x := by
  have hlim : Filter.Tendsto (fun x => 2 * K * (√(1 - x ^ 2) - doubledEnd δ)) (nhds δ) (nhds 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp [doubledEnd])
  obtain ⟨l, hl, hmem⟩ :=
    exists_Ioc_subset_of_mem_nhds (hlim.eventually_lt_const (half_pos hδ)) ⟨0, hδ⟩
  refine ⟨max ((l + δ) / 2) (δ / 2), (half_pos hδ).le.trans (le_max_right _ _),
    max_lt (by linarith) (half_lt_self hδ), fun x hx hxδ => ?_⟩
  obtain hx₁ := le_of_max_le_left hx
  have hx₀ : 0 ≤ x := (half_pos hδ).le.trans (le_of_max_le_right hx)
  have hpos := sub_pos.2 (doubledEnd_lt_sqrt hδ₁ (f := x)
    (by rw [abs_of_nonneg hx₀, abs_of_pos hδ]; exact hxδ))
  rw [doubledSlope, le_div_iff₀ (mul_pos two_pos hpos)]
  have h : 2 * K * (√(1 - x ^ 2) - doubledEnd δ) < δ / 2 :=
    hmem ⟨by linarith, hxδ.le⟩
  linarith [le_of_max_le_right hx]

end FloerLinks.Detection
