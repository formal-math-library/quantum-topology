/-
The linking number of two knots as a sum of integrals over the heights of their edges.
-/
import Canon.Lemmas.Kontsevich.Pushoff.Concentration
import Canon.Lemmas.Knot.GaussLinking

/-!
# The linking number and the forms of the chords

Let `K` and `K'` be disjoint Morse knots with the same edges. The sum of the integrals of the forms
`d log (z_e - ζ_f)` over the common heights of an edge `e` of `K` and an edge `f` of `K'`, with a
sign for each descending edge, is `2πi` times the linking number.

The linking integral of Gauss does not change if all heights are multiplied by a number `l > 0`. For
`l → ∞` it tends to the imaginary part of the sum. The real part is zero, because the same holds for
the integral of a derivative along the knots.

## Main result

* `Kontsevich.Pushoff.totalForm_eq`: the formula for the linking integral.
-/

open MeasureTheory Set Filter Topology ComplexConjugate

noncomputable section

namespace Kontsevich

namespace Pushoff

open Invariance

variable {K K' : Knot3} {δ : ℝ}

/-! ### Stretched knots -/

/-- The knot `K` with all heights multiplied by `l`, in coordinates. -/
def stretched (K : Knot3) (l x : ℝ) : ℝ × ℝ × ℝ :=
  ((integral.planar K 0 x).re, (integral.planar K 0 x).im, l * K.height 0 x)

/-- The distance of two points of the stretched knots. -/
theorem dot3_stretched (K K' : Knot3) (l x y : ℝ) :
    GaussLinking.dot3 (stretched K l x - stretched K' l y) (stretched K l x - stretched K' l y) =
      ‖gap K K' x y‖ ^ 2 + (l * (K.height 0 x - K'.height 0 y)) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [GaussLinking.dot3, stretched, gap, Prod.fst_sub, Prod.snd_sub, Complex.sub_re,
    Complex.sub_im]
  ring

/-- The tangent vector of the stretched knot: its vertical part is multiplied by `l`. -/
theorem hasDerivAt_stretched (K : Knot3) (l x : ℝ) :
    HasDerivAt (stretched K l) ((deriv (integral.planar K 0) x).re,
      (deriv (integral.planar K 0) x).im, l * deriv (K.height 0) x) x := by
  have h1 := ((contDiff_planar_knot K).differentiable (by simp) x).hasDerivAt
  have h2 := ((K.contDiff_height 0).differentiable (by simp) x).hasDerivAt
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h1).prodMk
    ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h1).prodMk (h2.const_mul l))

/-- The linking integral does not change when the heights are multiplied by a positive number. -/
theorem gaussLinking_stretched (hδ : 0 < δ) (hd : ∀ x y, δ ≤ ‖K 0 x - K' 0 y‖) {l : ℝ}
    (hl : 0 < l) : GaussLinking.gaussLinking (2 * Real.pi) (stretched K l) (stretched K' l) =
      Knot.linkingIntegral (K 0) (K' 0) := by
  have hc : ∀ K : Knot3, ContDiff ℝ 2 fun p : ℝ × ℝ => stretched K (Real.exp p.1) p.2 := fun K => by
    have h1 : ContDiff ℝ 2 (integral.planar K 0) := (contDiff_planar_knot K).of_le ENat.LEInfty.out
    have h2 : ContDiff ℝ 2 (K.height 0) := (K.contDiff_height 0).of_le ENat.LEInfty.out
    exact (Complex.reCLM.contDiff.comp (h1.comp contDiff_snd)).prodMk
      ((Complex.imCLM.contDiff.comp (h1.comp contDiff_snd)).prodMk
        ((Real.contDiff_exp.comp contDiff_fst).mul (h2.comp contDiff_snd)))
  have hp : ∀ (K : Knot3) (u : ℝ), Function.Periodic (stretched K (Real.exp u)) (2 * Real.pi) :=
    fun K u x => by simp only [stretched, periodic_planar K x, K.periodic_height 0 x]
  have h := GaussLinking.gaussLinking_eq_of_smooth_family
    (g₁ := fun u => stretched K (Real.exp u)) (g₂ := fun u => stretched K' (Real.exp u))
    (hc K) (hc K') (hp K) (hp K') (fun u x y h => ?_) (Real.log l) 0
  · simp only [Real.exp_log hl, Real.exp_zero] at h
    rw [h]
    have h1 : ∀ K : Knot3, stretched K 1 = fun x => Knot.coords3 (K 0 x) := fun K => by
      funext x
      simp only [stretched, one_mul]
      rfl
    rw [h1, h1]
    rfl
  · have h1 := dot3_stretched K K' (Real.exp u) x y
    have h2 := pow_pos (hδ.trans_le (hd x y)) 2
    rw [norm_sub_sq] at h2
    rw [h, sub_self] at h1
    have h3 : GaussLinking.dot3 0 0 = 0 := by simp [GaussLinking.dot3]
    rw [h3, mul_pow] at h1
    have h4 : ‖gap K K' x y‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖gap K K' x y‖, sq_nonneg (K.height 0 x - K'.height 0 y),
        mul_nonneg (sq_nonneg (Real.exp u)) (sq_nonneg (K.height 0 x - K'.height 0 y))]
    have h5 : (K.height 0 x - K'.height 0 y) ^ 2 = 0 := by
      have h6 : Real.exp u ^ 2 * (K.height 0 x - K'.height 0 y) ^ 2 = 0 := by linarith
      exact (mul_eq_zero.1 h6).resolve_left (pow_pos (Real.exp_pos u) 2).ne'
    linarith

/-! ### The integrand of the stretched knots -/

/-- The kernel is `l` over the third power of the distance of the stretched points. -/
theorem pairKernel_eq (K K' : Knot3) (l x y : ℝ) : pairKernel K K' l x y =
    l / Real.sqrt (GaussLinking.dot3 (stretched K l x - stretched K' l y)
      (stretched K l x - stretched K' l y)) ^ 3 := by
  rw [dot3_stretched]
  rfl

/-- The kernel is symmetric in the two points. -/
theorem pairKernel_swap (K K' : Knot3) (l x y : ℝ) :
    pairKernel K' K l y x = pairKernel K K' l x y := by
  unfold pairKernel stretchKernel gap
  rw [norm_sub_rev, ← neg_sub (K.height 0 x), mul_neg, neg_sq]

/-- The radial part of the integrand, a derivative along the second knot. -/
def radialPart (K K' : Knot3) (l x y : ℝ) : ℝ :=
  pairKernel K K' l x y * ((conj (gap K K' x y) * deriv (integral.planar K' 0) y).re +
    l ^ 2 * (K.height 0 x - K'.height 0 y) * deriv (K'.height 0) y)

/-- The radial part of the integrand is continuous. -/
theorem continuous_radialPart (hδ : 0 < δ) (hd : ∀ x y, δ ≤ ‖K 0 x - K' 0 y‖) {l : ℝ}
    (hl : 1 ≤ l) : Continuous fun p : ℝ × ℝ => radialPart K K' l p.1 p.2 := by
  have h1 := (K.contDiff_height 0).continuous
  have h2 := (K'.contDiff_height 0).continuous
  have h3 : Continuous (deriv (K'.height 0)) := (K'.contDiff_height 0).continuous_deriv (by simp)
  have h4 : Continuous (deriv (integral.planar K' 0)) :=
    (contDiff_planar_knot K').continuous_deriv (by simp)
  exact (continuous_pairKernel hδ hd hl).mul ((Complex.continuous_re.comp
    ((Complex.continuous_conj.comp (continuous_gap K K')).mul (h4.comp continuous_snd))).add
      ((continuous_const.mul ((h1.comp continuous_fst).sub (h2.comp continuous_snd))).mul
        (h3.comp continuous_snd)))

/-- The integral of the radial part along the second knot is zero. -/
theorem integral_radialPart (hδ : 0 < δ) (hd : ∀ x y, δ ≤ ‖K 0 x - K' 0 y‖) {l : ℝ} (hl : 1 ≤ l)
    (x : ℝ) : ∫ y in (0 : ℝ)..2 * Real.pi, radialPart K K' l x y = 0 := by
  have hderiv : ∀ y, HasDerivAt (fun y => l / Real.sqrt (GaussLinking.dot3
      (stretched K l x - stretched K' l y) (stretched K l x - stretched K' l y)))
      (radialPart K K' l x y) y := fun y => by
    have hpos : 0 < GaussLinking.dot3 (stretched K l x - stretched K' l y)
        (stretched K l x - stretched K' l y) := by
      rw [dot3_stretched]
      exact (pow_pos hδ 2).trans_le (le_stretched_sq hδ hd hl x y)
    have h1 := ((GaussLinking.hasDerivAt_dot3_self ((hasDerivAt_const y (stretched K l x)).fun_sub
      (hasDerivAt_stretched K' l y))).sqrt hpos.ne')
    refine ((hasDerivAt_const y l).fun_div h1 (Real.sqrt_pos.2 hpos).ne').congr_deriv ?_
    rw [radialPart, pairKernel_eq]
    have h2 : 0 < Real.sqrt (GaussLinking.dot3 (stretched K l x - stretched K' l y)
      (stretched K l x - stretched K' l y)) := Real.sqrt_pos.2 hpos
    generalize Real.sqrt (GaussLinking.dot3 (stretched K l x - stretched K' l y)
      (stretched K l x - stretched K' l y)) = r at h2
    have h3 := h2.ne'
    simp only [GaussLinking.dot3, stretched, gap, Prod.fst_sub, Prod.snd_sub, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im, Prod.fst_zero,
      Prod.snd_zero]
    field_simp
    ring
  have hy : Continuous fun y : ℝ => (x, y) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hderiv y)
    (((continuous_radialPart hδ hd hl).comp hy).intervalIntegrable _ _)]
  have h1 : stretched K' l (2 * Real.pi) = stretched K' l 0 := by
    have h2 := periodic_planar K' 0
    have h3 := K'.periodic_height 0 0
    rw [zero_add] at h2 h3
    simp only [stretched, h2, h3]
  rw [h1, sub_self]

/-- The remainder of the integrand, which vanishes for pairs of points of equal height. -/
def levelPart (K K' : Knot3) (l x y : ℝ) : ℝ :=
  pairKernel K K' l x y * (K.height 0 x - K'.height 0 y) *
    (conj (deriv (integral.planar K 0) x) * deriv (integral.planar K' 0) y).im

/-- The integrand of the linking integral of the stretched knots. -/
def gaussPart (K K' : Knot3) (l x y : ℝ) : ℝ :=
  GaussLinking.gaussIntegrand (deriv (stretched K l) x) (deriv (stretched K' l) y)
    (stretched K l x - stretched K' l y)

/-- One half of the integrand that concentrates at the pairs of points of equal height. -/
def halfPart (K K' : Knot3) (l x y : ℝ) : ℂ :=
  pairKernel K K' l x y • (deriv (K.height 0) x • conj (gap K K' x y)) *
    deriv (integral.planar K' 0) y

/-- **The two halves of the integrand** that concentrate at the pairs of points of equal height,
by the integrand of Gauss. -/
theorem halfPart_add (K K' : Knot3) (l x y : ℝ) :
    halfPart K K' l x y + halfPart K' K l y x =
      ((deriv (K.height 0) x * radialPart K K' l x y : ℝ) : ℂ) +
        ((deriv (K'.height 0) y * radialPart K' K l y x : ℝ) : ℂ) -
          Complex.I * ((gaussPart K K' l x y - levelPart K K' l x y : ℝ) : ℂ) := by
  rw [gaussPart, (hasDerivAt_stretched K l x).deriv, (hasDerivAt_stretched K' l y).deriv,
    GaussLinking.gaussIntegrand, halfPart, halfPart, radialPart, radialPart, levelPart,
    pairKernel_swap K K' l x y, pairKernel_eq K K' l x y, div_eq_mul_inv, div_eq_mul_inv]
  have h1 : gap K' K y x = -gap K K' x y := (neg_sub _ _).symm
  rw [h1]
  generalize (Real.sqrt (GaussLinking.dot3 (stretched K l x - stretched K' l y)
      (stretched K l x - stretched K' l y)) ^ 3)⁻¹ = q
  simp only [GaussLinking.det3, stretched, gap, Prod.fst_sub, Prod.snd_sub]
  apply Complex.ext
  · simp
    ring
  · simp
    ring

/-! ### The integrals over the square of the parameters -/

/-- The square of the pairs of parameters. -/
def square : Set (ℝ × ℝ) := Ioc 0 (2 * Real.pi) ×ˢ Ioc 0 (2 * Real.pi)

/-- A continuous function is integrable over the square of the parameters. -/
theorem integrableOn_square {F : ℝ × ℝ → ℂ} (hF : Continuous F) : IntegrableOn F square :=
  (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

/-- An integral over the square as an iterated integral. -/
theorem integral_integral_eq {F : ℝ × ℝ → ℂ} (hF : Continuous F) :
    ∫ x in (0 : ℝ)..2 * Real.pi, ∫ y in (0 : ℝ)..2 * Real.pi, F (x, y) = ∫ p in square, F p := by
  have h := setIntegral_prod (μ := volume) (ν := volume) F (integrableOn_square hF)
  rw [← Measure.volume_eq_prod] at h
  rw [square, h, intervalIntegral.integral_of_le Real.two_pi_pos.le]
  exact setIntegral_congr_fun measurableSet_Ioc fun x _ =>
    intervalIntegral.integral_of_le Real.two_pi_pos.le

/-- An integral over the square as an iterated integral in the other order. -/
theorem integral_integral_swap_eq {F : ℝ × ℝ → ℂ} (hF : Continuous F) :
    ∫ y in (0 : ℝ)..2 * Real.pi, ∫ x in (0 : ℝ)..2 * Real.pi, F (x, y) = ∫ p in square, F p := by
  rw [← integral_integral_eq hF, intervalIntegral_intervalIntegral_swap]
  rw [uIoc_of_le Real.two_pi_pos.le]
  exact integrableOn_square (hF.comp continuous_swap)

/-- The integrand of the linking integral of the stretched knots is continuous. -/
theorem continuous_gaussPart (hδ : 0 < δ) (hd : ∀ x y, δ ≤ ‖K 0 x - K' 0 y‖) {l : ℝ}
    (hl : 1 ≤ l) : Continuous fun p : ℝ × ℝ => gaussPart K K' l p.1 p.2 := by
  have hs : ∀ K : Knot3, Continuous (stretched K l) := fun K =>
    continuous_iff_continuousAt.2 fun x => (hasDerivAt_stretched K l x).continuousAt
  have hs' : ∀ K : Knot3, Continuous (deriv (stretched K l)) := fun K => by
    rw [show deriv (stretched K l) = fun x => ((deriv (integral.planar K 0) x).re,
      (deriv (integral.planar K 0) x).im, l * deriv (K.height 0) x) from
      funext fun x => (hasDerivAt_stretched K l x).deriv]
    have h1 : Continuous (deriv (integral.planar K 0)) :=
      (contDiff_planar_knot K).continuous_deriv (by simp)
    have h2 : Continuous (deriv (K.height 0)) := (K.contDiff_height 0).continuous_deriv (by simp)
    fun_prop
  refine (GaussLinking.contDiff_gaussIntegrand_comp (n := 0)
    (contDiff_zero.2 ((hs' K).comp continuous_fst)) (contDiff_zero.2 ((hs' K').comp continuous_snd))
    (contDiff_zero.2 (((hs K).comp continuous_fst).sub ((hs K').comp continuous_snd)))
    fun p h => ?_).continuous
  have h1 := dot3_stretched K K' l p.1 p.2
  have h2 := le_stretched_sq hδ hd hl p.1 p.2
  have h3 : GaussLinking.dot3 0 0 = 0 := by simp [GaussLinking.dot3]
  simp only [Pi.sub_apply, Function.comp_apply] at h
  rw [h, h3] at h1
  rw [← h1] at h2
  exact absurd h2 (not_le.2 (pow_pos hδ 2))

/-- The remainder of the integrand is continuous. -/
theorem continuous_levelPart (hδ : 0 < δ) (hd : ∀ x y, δ ≤ ‖K 0 x - K' 0 y‖) {l : ℝ}
    (hl : 1 ≤ l) : Continuous fun p : ℝ × ℝ => levelPart K K' l p.1 p.2 := by
  have h1 := (K.contDiff_height 0).continuous
  have h2 := (K'.contDiff_height 0).continuous
  have h3 : ∀ K : Knot3, Continuous (deriv (integral.planar K 0)) := fun K =>
    (contDiff_planar_knot K).continuous_deriv (by simp)
  exact ((continuous_pairKernel hδ hd hl).mul
    ((h1.comp continuous_fst).sub (h2.comp continuous_snd))).mul (Complex.continuous_im.comp
      ((Complex.continuous_conj.comp ((h3 K).comp continuous_fst)).mul
        ((h3 K').comp continuous_snd)))

/-- The linking integral of the stretched knots, over the square. -/
theorem integral_gaussPart (hδ : 0 < δ) (hd : ∀ x y, δ ≤ ‖K 0 x - K' 0 y‖) {l : ℝ} (hl : 1 ≤ l) :
    ∫ p in square, ((gaussPart K K' l p.1 p.2 : ℝ) : ℂ) = Knot.linkingIntegral (K 0) (K' 0) := by
  rw [← gaussLinking_stretched hδ hd (zero_lt_one.trans_le hl), ← integral_integral_eq
    (F := fun p => ((gaussPart K K' l p.1 p.2 : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp (continuous_gaussPart hδ hd hl))]
  simp only [intervalIntegral.integral_ofReal]
  rfl

/-- The remainder of the integrand contributes nothing in the limit. -/
theorem tendsto_integral_levelPart (hδ : 0 < δ) (hd : ∀ x y, δ ≤ ‖K 0 x - K' 0 y‖) :
    Tendsto (fun l => ∫ p in square, ((levelPart K K' l p.1 p.2 : ℝ) : ℂ)) atTop (𝓝 0) := by
  have h3 : ∀ K : Knot3, Continuous (deriv (integral.planar K 0)) := fun K =>
    (contDiff_planar_knot K).continuous_deriv (by simp)
  have hc : Continuous fun p : ℝ × ℝ =>
      (conj (deriv (integral.planar K 0) p.1) * deriv (integral.planar K' 0) p.2).im :=
    Complex.continuous_im.comp ((Complex.continuous_conj.comp ((h3 K).comp continuous_fst)).mul
      ((h3 K').comp continuous_snd))
  -- the kernel times the difference of the heights
  have hk : ∀ l, 1 ≤ l → ∀ x y, |pairKernel K K' l x y * (K.height 0 x - K'.height 0 y)| ≤
      (‖gap K K' x y‖ ^ 2 + (l * (K.height 0 x - K'.height 0 y)) ^ 2)⁻¹ := fun l hl x y => by
    have h1 : 0 < ‖gap K K' x y‖ ^ 2 + (l * (K.height 0 x - K'.height 0 y)) ^ 2 :=
      (pow_pos hδ 2).trans_le (le_stretched_sq hδ hd hl x y)
    have h2 : |l * (K.height 0 x - K'.height 0 y)| ≤
        Real.sqrt (‖gap K K' x y‖ ^ 2 + (l * (K.height 0 x - K'.height 0 y)) ^ 2) :=
      Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
    have h4 := Real.sqrt_pos.2 h1
    rw [pairKernel, stretchKernel, div_mul_eq_mul_div, abs_div, abs_of_pos (pow_pos h4 3),
      div_le_iff₀ (pow_pos h4 3)]
    refine h2.trans (le_of_eq ?_)
    have h5 := Real.sq_sqrt h1.le
    generalize Real.sqrt (‖gap K K' x y‖ ^ 2 + (l * (K.height 0 x - K'.height 0 y)) ^ 2) = r at *
    rw [← h5]
    field_simp
  have h0 : ∫ p in square, (0 : ℂ) = 0 := integral_zero _ _
  rw [← h0]
  refine tendsto_integral_filter_of_dominated_convergence (fun p : ℝ × ℝ => (δ ^ 2)⁻¹ *
    ‖((conj (deriv (integral.planar K 0) p.1) * deriv (integral.planar K' 0) p.2).im : ℂ)‖) ?_ ?_
    ((integrableOn_square (Complex.continuous_ofReal.comp hc)).norm.const_mul _) ?_
  · filter_upwards [eventually_ge_atTop 1] with l hl
    exact (Complex.continuous_ofReal.comp (continuous_levelPart hδ hd hl)).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop 1] with l hl
    refine Eventually.of_forall fun p => ?_
    rw [Complex.norm_real, Complex.norm_real, levelPart, norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((hk l hl p.1 p.2).trans
      (inv_anti₀ (pow_pos hδ 2) (le_stretched_sq hδ hd hl p.1 p.2))) (norm_nonneg _)
  · refine Eventually.of_forall fun p => ?_
    rw [← Complex.ofReal_zero]
    refine (Complex.continuous_ofReal.tendsto 0).comp ?_
    rw [← zero_mul (conj (deriv (integral.planar K 0) p.1) * deriv (integral.planar K' 0) p.2).im]
    refine Tendsto.mul_const _ ?_
    by_cases h : K.height 0 p.1 - K'.height 0 p.2 = 0
    · simp only [h, mul_zero]
      exact tendsto_const_nhds
    · refine squeeze_zero_norm'
        (a := fun l => ((l * (K.height 0 p.1 - K'.height 0 p.2)) ^ 2)⁻¹) ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with l hl
        have h1 : l * (K.height 0 p.1 - K'.height 0 p.2) ≠ 0 :=
          mul_ne_zero (zero_lt_one.trans_le hl).ne' h
        exact (hk l hl p.1 p.2).trans (inv_anti₀ (by positivity)
          (le_add_of_nonneg_left (sq_nonneg _)))
      · simp only [mul_pow]
        exact ((tendsto_pow_atTop two_ne_zero).atTop_mul_const (by positivity)).inv_tendsto_atTop

/-- One half of the integrand is continuous, also when the parameters depend on others. -/
theorem continuous_halfPart (hδ : 0 < δ) (hd : ∀ x y, δ ≤ ‖K 0 x - K' 0 y‖) {l : ℝ} (hl : 1 ≤ l)
    {f g : ℝ × ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun p => halfPart K K' l (f p) (g p) := by
  have hz : Continuous (deriv (integral.planar K' 0)) :=
    (contDiff_planar_knot K').continuous_deriv (by simp)
  have hh : Continuous (deriv (K.height 0)) := (K.contDiff_height 0).continuous_deriv (by simp)
  exact (((continuous_pairKernel hδ hd hl).comp₂ hf hg).smul ((hh.comp hf).smul
    (Complex.continuous_conj.comp ((continuous_gap K K').comp₂ hf hg)))).mul (hz.comp hg)

/-- One half of the integral, over the square. -/
theorem integral_stretchPart_mul (hδ : 0 < δ) (hd : ∀ x y, δ ≤ ‖K 0 x - K' 0 y‖) {l : ℝ}
    (hl : 1 ≤ l) : ∫ y in (0 : ℝ)..2 * Real.pi, stretchPart K K' l y *
      deriv (integral.planar K' 0) y = ∫ p in square, halfPart K K' l p.1 p.2 := by
  rw [← integral_integral_swap_eq (continuous_halfPart hδ hd hl continuous_fst continuous_snd)]
  simp only [stretchPart, halfPart, intervalIntegral.integral_mul_const]

/-- The same integral with the two coordinates of the square exchanged. -/
theorem integral_stretchPart_mul_swap (hδ : 0 < δ) (hd : ∀ x y, δ ≤ ‖K 0 x - K' 0 y‖) {l : ℝ}
    (hl : 1 ≤ l) : ∫ y in (0 : ℝ)..2 * Real.pi, stretchPart K K' l y *
      deriv (integral.planar K' 0) y = ∫ p in square, halfPart K K' l p.2 p.1 := by
  rw [← integral_integral_eq (continuous_halfPart hδ hd hl continuous_snd continuous_fst)]
  simp only [stretchPart, halfPart, intervalIntegral.integral_mul_const]

/-- The radial part times the slope of the first knot is continuous. -/
theorem continuous_mul_radialPart (hδ : 0 < δ) (hd : ∀ x y, δ ≤ ‖K 0 x - K' 0 y‖) {l : ℝ}
    (hl : 1 ≤ l) {f g : ℝ × ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun p => ((deriv (K.height 0) (f p) * radialPart K K' l (f p) (g p) : ℝ) : ℂ) :=
  Complex.continuous_ofReal.comp ((((K.contDiff_height 0).continuous_deriv (by simp)).comp hf).mul
    ((continuous_radialPart hδ hd hl).comp₂ hf hg))

/-- The radial part contributes nothing. -/
theorem integral_mul_radialPart (hδ : 0 < δ) (hd : ∀ x y, δ ≤ ‖K 0 x - K' 0 y‖) {l : ℝ}
    (hl : 1 ≤ l) :
    ∫ p in square, ((deriv (K.height 0) p.1 * radialPart K K' l p.1 p.2 : ℝ) : ℂ) = 0 ∧
      ∫ p in square, ((deriv (K.height 0) p.2 * radialPart K K' l p.2 p.1 : ℝ) : ℂ) = 0 := by
  constructor
  · rw [← integral_integral_eq (continuous_mul_radialPart hδ hd hl continuous_fst continuous_snd)]
    simp only [intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
      integral_radialPart hδ hd hl, mul_zero, intervalIntegral.integral_zero, Complex.ofReal_zero]
  · rw [← integral_integral_swap_eq
      (continuous_mul_radialPart hδ hd hl continuous_snd continuous_fst)]
    simp only [intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
      integral_radialPart hδ hd hl, mul_zero, intervalIntegral.integral_zero, Complex.ofReal_zero]

/-- The sum of the two halves that concentrate at the pairs of points of equal height. -/
theorem integral_halves_eq (hδ : 0 < δ) (hd : ∀ x y, δ ≤ ‖K 0 x - K' 0 y‖)
    (hd' : ∀ x y, δ ≤ ‖K' 0 x - K 0 y‖) {l : ℝ} (hl : 1 ≤ l) :
    (∫ y in (0 : ℝ)..2 * Real.pi, stretchPart K K' l y * deriv (integral.planar K' 0) y) +
        ∫ x in (0 : ℝ)..2 * Real.pi, stretchPart K' K l x * deriv (integral.planar K 0) x =
      -(Complex.I * (Knot.linkingIntegral (K 0) (K' 0) -
        ∫ p in square, ((levelPart K K' l p.1 p.2 : ℝ) : ℂ))) := by
  have hG : IntegrableOn (fun p : ℝ × ℝ => ((gaussPart K K' l p.1 p.2 : ℝ) : ℂ)) square :=
    integrableOn_square (Complex.continuous_ofReal.comp (continuous_gaussPart hδ hd hl))
  have hL : IntegrableOn (fun p : ℝ × ℝ => ((levelPart K K' l p.1 p.2 : ℝ) : ℂ)) square :=
    integrableOn_square (Complex.continuous_ofReal.comp (continuous_levelPart hδ hd hl))
  have hR := integrableOn_square
    (continuous_mul_radialPart hδ hd hl continuous_fst continuous_snd)
  have hR' := integrableOn_square
    (continuous_mul_radialPart hδ hd' hl continuous_snd continuous_fst)
  have hH := integrableOn_square (continuous_halfPart hδ hd hl continuous_fst continuous_snd)
  have hH' := integrableOn_square (continuous_halfPart hδ hd' hl continuous_snd continuous_fst)
  rw [integral_stretchPart_mul hδ hd hl, integral_stretchPart_mul_swap hδ hd' hl,
    ← integral_add hH hH']
  simp only [halfPart_add, Complex.ofReal_sub]
  rw [integral_sub (Integrable.fun_add hR hR') ((Integrable.sub' hG hL).const_mul Complex.I),
    integral_add hR hR',
    (integral_mul_radialPart hδ hd hl).1, (integral_mul_radialPart hδ hd' hl).2,
    integral_const_mul, integral_sub hG hL, integral_gaussPart hδ hd hl, add_zero, zero_sub]

/-! ### The sum over the pairs of edges -/

variable {M : Picture} {ζ : Fin M.c → ℝ → ℂ} {s : Fin (M.c + 1) → ℝ}

/-- **The linking integral of two disjoint Morse knots with the same edges** is `-2i` times the sum
of the integrals of the forms of the chords between them, with a sign for each descending edge. -/
theorem totalForm_eq (hP : M.PresentsBy K s)
    (hP' : Picture.PresentsBy { M with pos := ζ } K' s) (hδ : 0 < δ)
    (hd : ∀ x y, δ ≤ ‖K 0 x - K' 0 y‖) :
    totalForm M ζ = Complex.I / 2 * Knot.linkingIntegral (K 0) (K' 0) := by
  have hd' : ∀ x y, δ ≤ ‖K' 0 x - K 0 y‖ := fun x y => by
    rw [norm_sub_rev]
    exact hd y x
  have h1 := tendsto_integral_stretchPart hP hP' hδ hd
  have h2 := tendsto_integral_stretchPart hP' hP hδ hd'
  have h3 : Tendsto (fun l => -(Complex.I * (Knot.linkingIntegral (K 0) (K' 0) -
      ∫ p in square, ((levelPart K K' l p.1 p.2 : ℝ) : ℂ)))) atTop
      (𝓝 (-(Complex.I * (Knot.linkingIntegral (K 0) (K' 0) - 0)))) :=
    ((tendsto_integral_levelPart hδ hd).const_sub _ |>.const_mul _).neg
  have h4 := tendsto_nhds_unique ((h1.add h2).congr' (by
    filter_upwards [eventually_ge_atTop 1] with l hl
    exact integral_halves_eq hδ hd hd' hl)) h3
  have h5 : 2 * (∑ e, ∑ f, ((bif M.up e then 1 else -1 : ℤ) : ℂ) *
        ((bif M.up f then 1 else -1 : ℤ) : ℂ) *
          ∫ t in {t | M.Alive e t ∧ M.Alive f t}, deriv (ζ f) t / (M.pos e t - ζ f t)) +
      2 * (∑ f, ∑ e, ((bif M.up f then 1 else -1 : ℤ) : ℂ) *
        ((bif M.up e then 1 else -1 : ℤ) : ℂ) *
          ∫ t in {t | M.Alive f t ∧ M.Alive e t}, deriv (M.pos e) t / (ζ f t - M.pos e t)) =
      -(Complex.I * (Knot.linkingIntegral (K 0) (K' 0) - 0)) := h4
  -- the integral of the form of a pair of edges is the sum of two integrals
  have h6 : ∀ e f : Fin M.c, ∫ t in {t | M.Alive e t ∧ M.Alive f t}, mixedForm M ζ (e, f) t =
      -(∫ t in {t | M.Alive e t ∧ M.Alive f t}, deriv (ζ f) t / (M.pos e t - ζ f t)) -
        ∫ t in {t | M.Alive f t ∧ M.Alive e t}, deriv (M.pos e) t / (ζ f t - M.pos e t) := by
    intro e f
    have h7 : IntegrableOn (fun t => deriv (ζ f) t / (M.pos e t - ζ f t))
        {t | M.Alive f t ∧ M.Alive e t} := integrableOn_deriv_pos_div hP hP' hδ hd e f
    have h8 : IntegrableOn (fun t => deriv (M.pos e) t / (ζ f t - M.pos e t))
        {t | M.Alive e t ∧ M.Alive f t} := integrableOn_deriv_pos_div hP' hP hδ hd' f e
    have h9 : {t | M.Alive f t ∧ M.Alive e t} = {t | M.Alive e t ∧ M.Alive f t} :=
      Set.ext fun t => and_comm
    rw [h9] at h7 ⊢
    rw [← integral_neg, ← integral_sub h7.fun_neg h8]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    change (deriv (M.pos e) t - deriv (ζ f) t) / (M.pos e t - ζ f t) =
      -(deriv (ζ f) t / (M.pos e t - ζ f t)) - deriv (M.pos e) t / (ζ f t - M.pos e t)
    rw [← neg_sub (M.pos e t), div_neg, sub_div]
    ring
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun f e =>
    ((bif M.up f then 1 else -1 : ℤ) : ℂ) * ((bif M.up e then 1 else -1 : ℤ) : ℂ) *
      ∫ t in {t | M.Alive f t ∧ M.Alive e t}, deriv (M.pos e) t / (ζ f t - M.pos e t)),
    ← mul_add, ← Finset.sum_add_distrib] at h5
  simp only [← Finset.sum_add_distrib] at h5
  rw [totalForm, Fintype.sum_prod_type]
  have h7 : ∀ S : ℂ, 2 * S = -(Complex.I * (Knot.linkingIntegral (K 0) (K' 0) - 0)) →
      -S = Complex.I / 2 * Knot.linkingIntegral (K 0) (K' 0) := fun S h => by
    linear_combination (-1 / 2) * h
  rw [← h7 _ h5, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [h6, Int.cast_mul]
  ring

end Pushoff

end Kontsevich

end
