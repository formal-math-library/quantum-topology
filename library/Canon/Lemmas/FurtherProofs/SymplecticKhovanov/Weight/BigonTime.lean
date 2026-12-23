/-
The time of the suspension over the bigon, and functions on the planes with given values there.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.BigonPlace
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# The time over the bigon

Along the bigon the position of a point depends on the time of the strip alone.  Over the product of
the corner `1` with the bigon so does the time of the motion, and while the motion is under way, the
time of the strip is a smooth function of it.  So a function of the strip that vanishes except at
short times is a function of the time of the motion and the place in the strip.  It is also the
restriction of a function on the planes.

## Main definitions

* `SeidelSmith.stripTime r`: the time of the strip at which the motion has the time `r`.
* `SeidelSmith.bendFunction k`: the function `k` of the strip in terms of the time of the motion.
* `SeidelSmith.bigonFunction κ`: the function `κ` of the strip as a function on the planes.

## Main results

* `SeidelSmith.bend_planeBigon`: the time of the motion over the bigon.
* `SeidelSmith.stripTime_smoothTransition`, `SeidelSmith.smoothTransition_stripTime`: the two times
  determine each other.
* `SeidelSmith.contDiffOn_bendFunction`, `SeidelSmith.bendFunction_planeBigon`: functions of the
  strip in terms of the time of the motion.
* `SeidelSmith.contMDiff_bigonFunction`, `SeidelSmith.bigonFunction_planeBigon`: smooth functions on
  the planes with given values on the bigon.
-/

open Set Metric Filter HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

/-! ### The inverse of the smooth transition -/

/-- The inverse of the smooth transition between zero and one. -/
def transitionInverse (y : ℝ) : ℝ :=
  2 / (2 - Real.log (y / (1 - y)) + √(Real.log (y / (1 - y)) ^ 2 + 4))

/-- The denominator of the inverse is greater than two. -/
theorem transitionInverse_denom_gt (y : ℝ) :
    2 < 2 - Real.log (y / (1 - y)) + √(Real.log (y / (1 - y)) ^ 2 + 4) := by
  have h := (le_abs_self _).trans_lt (Real.lt_sqrt_of_sq_lt
    (by rw [sq_abs]; linarith : |Real.log (y / (1 - y))| ^ 2 < Real.log (y / (1 - y)) ^ 2 + 4))
  linarith

/-- The inverse lies between zero and one. -/
theorem transitionInverse_mem (y : ℝ) : transitionInverse y ∈ Ioo (0 : ℝ) 1 :=
  have h := transitionInverse_denom_gt y
  ⟨div_pos two_pos (by linarith), (div_lt_one (by linarith)).2 h⟩

/-- The inverse of the smooth transition, on the left. -/
theorem transitionInverse_smoothTransition {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    transitionInverse (Real.smoothTransition x) = x := by
  obtain ⟨h0, h1⟩ := hx
  have h1' : 0 < 1 - x := by linarith
  have h2 : expNegInvGlue x = Real.exp (-x⁻¹) := by simp [expNegInvGlue, h0.not_ge]
  have h3 : expNegInvGlue (1 - x) = Real.exp (-(1 - x)⁻¹) := by simp [expNegInvGlue, h1'.not_ge]
  have hl : Real.log (Real.smoothTransition x / (1 - Real.smoothTransition x)) =
      (1 - x)⁻¹ - x⁻¹ := by
    rw [Real.smoothTransition, h2, h3, one_sub_div (by positivity), add_sub_cancel_left,
      div_div_div_cancel_right₀ (by positivity), ← Real.exp_sub, neg_sub_neg, Real.log_exp]
  have hs : √(((1 - x)⁻¹ - x⁻¹) ^ 2 + 4) = (1 - x)⁻¹ + x⁻¹ - 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity)]
    · field_simp
      ring
    · rw [inv_add_inv h1'.ne' h0.ne', sub_nonneg, le_div_iff₀ (by positivity)]
      nlinarith
  rw [transitionInverse, hl, hs,
    show 2 - ((1 - x)⁻¹ - x⁻¹) + ((1 - x)⁻¹ + x⁻¹ - 2) = 2 * x⁻¹ by ring, ← div_div,
    div_self two_ne_zero, one_div, inv_inv]

/-- The inverse of the smooth transition, on the right. -/
theorem smoothTransition_transitionInverse {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    Real.smoothTransition (transitionInverse y) = y := by
  obtain ⟨x, hx, rfl⟩ := intermediate_value_Ioo zero_le_one
    Real.smoothTransition.continuous.continuousOn (f := Real.smoothTransition) (by simpa using hy)
  rw [transitionInverse_smoothTransition hx]

/-- The inverse is smooth. -/
theorem contDiffOn_transitionInverse : ContDiffOn ℝ ∞ transitionInverse (Ioo 0 1) := fun y hy => by
  have h1 : 1 - y ≠ 0 := (sub_pos.2 hy.2).ne'
  have h2 : ContDiffAt ℝ ∞ (fun y => Real.log (y / (1 - y))) y :=
    (contDiffAt_id.div (contDiffAt_const.sub contDiffAt_id) h1).log (div_ne_zero hy.1.ne' h1)
  exact (contDiffAt_const.div ((contDiffAt_const.sub h2).add (((h2.pow 2).add
    contDiffAt_const).sqrt (by positivity)))
      (two_pos.trans (transitionInverse_denom_gt y)).ne').contDiffWithinAt

/-! ### The time of the strip -/

/-- The time of the strip at which the motion over the bigon has the time `r`. -/
def stripTime (r : ℝ) : ℝ := 2 / Real.pi * Real.artanh (1 / 2 - transitionInverse r)

/-- The time of the strip is smooth while the motion is under way. -/
theorem contDiffOn_stripTime : ContDiffOn ℝ ∞ stripTime (Ioo 0 1) := by
  have h : ContDiffOn ℝ ∞ Real.artanh (Ioo (-1) 1) := fun x hx => by
    have h1 : 0 < 1 + x := by linarith [hx.1]
    have h2 : 0 < 1 - x := by linarith [hx.2]
    exact ((((contDiffAt_const.add contDiffAt_id).div (contDiffAt_const.sub contDiffAt_id)
      h2.ne').sqrt (div_pos h1 h2).ne').log (Real.sqrt_pos.2 (div_pos h1 h2)).ne').contDiffWithinAt
  refine contDiffOn_const.mul (h.comp (contDiffOn_const.sub contDiffOn_transitionInverse)
    fun y _ => ?_)
  constructor <;> linarith [(transitionInverse_mem y).1, (transitionInverse_mem y).2]

/-- At this time of the strip the motion has the given time. -/
theorem smoothTransition_stripTime {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    Real.smoothTransition (1 / 2 - Real.tanh (Real.pi / 2 * stripTime r)) = r := by
  have h := transitionInverse_mem r
  rw [stripTime, ← mul_assoc, show Real.pi / 2 * (2 / Real.pi) = 1 by field_simp, one_mul,
    Real.tanh_artanh (by constructor <;> linarith [h.1, h.2]), sub_sub_cancel,
    smoothTransition_transitionInverse hr]

/-- A bound for the hyperbolic tangent. -/
theorem abs_tanh_lt {x c : ℝ} (h : (1 - c) * Real.exp (2 * |x|) < 1 + c) : |Real.tanh x| < c := by
  have h1 : ∀ y : ℝ, y ≤ |x| → Real.tanh y < c := fun y hy => by
    have h2 := pow_pos (Real.exp_pos (-y)) 2
    have h3 : 1 ≤ Real.exp (2 * |x|) * Real.exp (-y) ^ 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      exact Real.one_le_exp (by push_cast; linarith)
    have h4 := mul_lt_mul_of_pos_right h h2
    rw [tanh_eq_quotient, div_lt_iff₀ (by positivity)]
    rcases le_or_gt c 1 with hc | hc <;> nlinarith
  exact abs_lt.2 ⟨by linarith [h1 (-x) (neg_le_abs x), Real.tanh_neg x], h1 x (le_abs_self x)⟩

/-- A bound for the hyperbolic tangent at short times. -/
theorem abs_tanh_pi_lt {t a c : ℝ} (ht : |t| ≤ a) (ha : 3.15 * a < 2) (hc : c < 1)
    (h : (1 - c) * 2.7182818286 ≤ (1 + c) * (2 - 3.15 * a)) :
    |Real.tanh (Real.pi / 2 * t)| < c := by
  have h1 : 2 * |Real.pi / 2 * t| ≤ 3.15 * a := by
    rw [abs_mul, abs_of_pos (by positivity)]
    nlinarith [Real.pi_lt_d2, Real.pi_pos, abs_nonneg t]
  have h2 := Real.add_one_le_exp (1 - 2 * |Real.pi / 2 * t|)
  have h3 : Real.exp (2 * |Real.pi / 2 * t|) * Real.exp (1 - 2 * |Real.pi / 2 * t|) =
      Real.exp 1 := by rw [← Real.exp_add, add_sub_cancel]
  have h4 : Real.exp (2 * |Real.pi / 2 * t|) * (2 - 3.15 * a) < 2.7182818286 := by
    nlinarith [Real.exp_pos (2 * |Real.pi / 2 * t|), Real.exp_one_lt_d9]
  exact abs_tanh_lt (by nlinarith)

/-- The time of the motion determines that of the strip while it is under way. -/
theorem stripTime_smoothTransition {t : ℝ} (ht : |Real.tanh (Real.pi / 2 * t)| < 1 / 2) :
    stripTime (Real.smoothTransition (1 / 2 - Real.tanh (Real.pi / 2 * t))) = t := by
  rw [abs_lt] at ht
  rw [stripTime, transitionInverse_smoothTransition (by constructor <;> linarith), sub_sub_cancel,
    Real.artanh_tanh]
  field_simp

/-- The motion is under way at short times. -/
theorem abs_tanh_lt_half {t : ℝ} (ht : |t| ≤ 1 / 3) : |Real.tanh (Real.pi / 2 * t)| < 1 / 2 :=
  abs_tanh_pi_lt ht (by norm_num) (by norm_num) (by norm_num)

/-- The function `k` of the strip as a function of the time of the motion and the place. -/
def bendFunction {W : Type*} [Zero W] (k : ℂ → W) (q : ℝ × ℝ) : W :=
  open scoped Classical in if q.1 ∈ Ioo (0 : ℝ) 1 then k (q.2 + stripTime q.1 * Complex.I) else 0

/-- Smooth functions of the strip that vanish except at short times are smooth functions of the time
of the motion and the place. -/
theorem contDiffOn_bendFunction {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {k : ℂ → W}
    (hk : ContDiffOn ℝ ∞ k {z | z.re ∈ Icc (0 : ℝ) 1})
    (h0 : ∀ z, z.re ∈ Icc (0 : ℝ) 1 → 1 / 4 ≤ |z.im| → k z = 0) :
    ContDiffOn ℝ ∞ (bendFunction k) (univ ×ˢ Icc (0 : ℝ) 1) := fun q hq => by
  by_cases hr : q.1 ∈ Ioo (0 : ℝ) 1
  · have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => (q.2 : ℂ) + stripTime q.1 * Complex.I) q :=
      (Complex.ofRealCLM.contDiff.comp contDiff_snd).contDiffAt.add
        ((Complex.ofRealCLM.contDiff.contDiffAt.comp q ((contDiffOn_stripTime.contDiffAt
          (isOpen_Ioo.mem_nhds hr)).comp q contDiffAt_fst)).mul contDiffAt_const)
    have h2 : MapsTo (fun q : ℝ × ℝ => (q.2 : ℂ) + stripTime q.1 * Complex.I)
        (univ ×ˢ Icc (0 : ℝ) 1) {z | z.re ∈ Icc (0 : ℝ) 1} := fun q hq => by simpa using hq.2
    refine ((hk _ (h2 hq)).comp q h1.contDiffWithinAt h2).congr_of_eventuallyEq_of_mem ?_ hq
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (continuous_fst.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hr))] with q' h3
    exact if_pos h3
  · have h1 : ∀ q' : ℝ × ℝ, q'.2 ∈ Icc (0 : ℝ) 1 → q'.1 ∉ Icc (Real.smoothTransition (1 / 10))
        (Real.smoothTransition (9 / 10)) → bendFunction k q' = 0 := fun q' h2 h3 => by
      by_cases h4 : q'.1 ∈ Ioo (0 : ℝ) 1
      · refine (if_pos h4).trans (h0 _ (by simpa using h2) ?_)
        by_contra! h5
        have h6 : |Real.tanh (Real.pi / 2 * stripTime q'.1)| < 2 / 5 :=
          abs_tanh_pi_lt (a := 1 / 4) (by simpa using h5.le) (by norm_num) (by norm_num)
            (by norm_num)
        rw [abs_lt] at h6
        rw [← smoothTransition_stripTime h4] at h3
        exact h3 ⟨Real.smoothTransition.monotone (by linarith),
          Real.smoothTransition.monotone (by linarith)⟩
      · exact if_neg h4
    have h2 : q.1 ∉ Icc (Real.smoothTransition (1 / 10)) (Real.smoothTransition (9 / 10)) :=
      fun h2 => hr ⟨(Real.smoothTransition.pos_of_pos (by norm_num)).trans_le h2.1,
        h2.2.trans_lt (Real.smoothTransition.lt_one_of_lt_one (by norm_num))⟩
    refine (contDiffWithinAt_const (c := (0 : W))).congr_of_eventuallyEq_of_mem ?_ hq
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (continuous_fst.continuousAt.preimage_mem_nhds (isClosed_Icc.isOpen_compl.mem_nhds h2))]
      with q' h3 h4 using h1 q' h3.2 h4

/-! ### The bigon -/

/-- The position depends on the time of the coordinate of the strip alone. -/
theorem position_eq_tanh {ζ : puncturedPlane} (hζ : ζ ∈ bigonDomain) :
    position ζ = Real.tanh (Real.pi / 2 * (bigonCoordinate ζ).im) / 2 := by
  have h1 : 1 + ζ.1 0 ≠ 0 := fun h => hζ.1 (by linear_combination h)
  set E := (1 - ζ.1 0) / (1 + ζ.1 0) with hE
  have h2 : 1 + E = 2 / (1 + ζ.1 0) := by
    rw [hE]
    field_simp
    ring
  have h3 : (1 - E) / (1 + E) = ζ.1 0 := by
    rw [h2, hE]
    field_simp
    ring
  have h4 : Real.exp (-(Real.pi / 2 * (bigonCoordinate ζ).im)) = ‖E‖ := by
    rw [bigonCoordinate, ← hE, ← Real.exp_log (norm_pos_iff.2 (Complex.slitPlane_ne_zero hζ.2)),
      ← Complex.log_re]
    congr 1
    rw [show (2 * Complex.I / Real.pi : ℂ) = (2 / Real.pi : ℝ) * Complex.I by push_cast; ring,
      mul_assoc, Complex.sub_im, Complex.one_im, Complex.im_ofReal_mul, Complex.I_mul_im]
    field_simp
    ring
  rw [tanh_eq_quotient, h4, ← position_quotient (h2 ▸ div_ne_zero two_ne_zero h1), h3, position]

/-- The position along the bigon. -/
theorem position_planeBigon {q : ℝ × ℝ} (hq : q ∈ HeegaardFloer.strip) :
    position (stripForm planeBigon q) = Real.tanh (Real.pi / 2 * q.2) / 2 := by
  have h := bigonCoordinate_planeBigon hq
  rw [position_eq_tanh h.1, h.2]
  simp

/-- The time of the motion over the bigon depends on the time of the strip alone. -/
theorem bend_planeBigon {q : ℝ × ℝ} (hq : q ∈ HeegaardFloer.strip) :
    bend (rightCorner, stripForm planeBigon q) =
      Real.smoothTransition (1 / 2 - Real.tanh (Real.pi / 2 * q.2)) := by
  rw [bend, position_planeBigon hq, show position rightCorner = 1 / 2 from position_corner true,
    Real.smoothTransition.one_of_one_le (by norm_num), one_mul, mul_div_cancel₀ _ two_ne_zero]

/-- The function of the strip along the bigon. -/
theorem bendFunction_planeBigon {W : Type*} [Zero W] {k : ℂ → W}
    (h0 : ∀ z, z.re ∈ Icc (0 : ℝ) 1 → 1 / 4 ≤ |z.im| → k z = 0) {q : ℝ × ℝ}
    (hq : q ∈ HeegaardFloer.strip) :
    bendFunction k (bend (rightCorner, stripForm planeBigon q), q.1) =
      k (q.1 + q.2 * Complex.I) := by
  rw [bend_planeBigon hq]
  by_cases h1 : |Real.tanh (Real.pi / 2 * q.2)| < 1 / 2
  · have h2 := abs_lt.1 h1
    refine (if_pos ⟨Real.smoothTransition.pos_of_pos (by linarith),
      Real.smoothTransition.lt_one_of_lt_one (by linarith)⟩).trans ?_
    rw [stripTime_smoothTransition h1]
  · rw [h0 (q.1 + q.2 * Complex.I) (by simpa using hq.1)]
    · refine if_neg fun h2 => h1 (abs_lt.2 ?_)
      have h3 := Real.smoothTransition.zero_iff_nonpos.not.1 h2.1.ne'
      have h4 := Real.smoothTransition.eq_one_iff_one_le.not.1 h2.2.ne
      constructor <;> linarith
    · have h3 := lt_of_not_ge fun h3 => h1 (abs_tanh_lt_half h3)
      simpa using (by linarith : 1 / 4 ≤ |q.2|)

/-! ### Functions on the planes -/

/-- Off the domain of the coordinate a point is far from the bigon or near a corner. -/
theorem position_or_norm_of_notMem_bigonDomain {ζ : puncturedPlane} (hζ : ζ ∉ bigonDomain) :
    1 / 16 < position ζ ^ 2 ∨ 4 < ‖ζ.1 0‖ ^ 2 := by
  have h : (ζ.1 0).im = 0 ∧ 1 ≤ (ζ.1 0).re ^ 2 := by
    by_cases h1 : ζ.1 0 = -1
    · simp [h1]
    have h2 : 0 < Complex.normSq (1 + ζ.1 0) :=
      Complex.normSq_pos.2 fun h2 => h1 (by linear_combination h2)
    have h3 := not_or.1 (Complex.mem_slitPlane_iff.not.1 fun h3 => hζ ⟨h1, h3⟩)
    rw [not_lt, not_not, Complex.div_re, Complex.div_im, ← add_div, ← sub_div,
      div_le_iff₀ h2, zero_mul, div_eq_zero_iff, or_iff_left h2.ne'] at h3
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im] at h3
    constructor <;> nlinarith
  have h1 : ‖ζ.1 0‖ ^ 2 = (ζ.1 0).re ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, h.1]
    ring
  by_contra! h2
  rw [position, h1, div_pow, div_le_iff₀ (by positivity)] at h2
  nlinarith [h.2]

/-- The function `κ` of the strip as a function on the pair of planes, which is cut off far from the
bigon. -/
def bigonFunction (κ : ℂ → ℝ) (ζ : PlanePair) : ℝ :=
  Real.smoothTransition (4 * position ζ.1 - 1) * (κ (bigonCoordinate ζ.2) *
    (Real.smoothTransition (3 - 48 * position ζ.2 ^ 2) *
      Real.smoothTransition (4 - ‖ζ.2.1 0‖ ^ 2)))

variable {κ : ℂ → ℝ} {ζ : PlanePair}

/-- These functions are smooth. -/
theorem contMDiff_bigonFunction (hκ : ContDiff ℝ ∞ κ) :
    ContMDiff 𝓘(ℝ, Fin (1 + 1) → ℂ) 𝓘(ℝ, ℝ) ∞ (bigonFunction κ) := by
  set χ : puncturedPlane → ℝ := fun ζ => Real.smoothTransition (3 - 48 * position ζ ^ 2) *
    Real.smoothTransition (4 - ‖ζ.1 0‖ ^ 2) with hχ
  have h1 : ContMDiff 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, ℝ) ∞ χ := by
    have h2 : ContDiff ℝ ∞ fun p : ℝ => Real.smoothTransition (3 - 48 * p ^ 2) :=
      Real.smoothTransition.contDiff.comp (by fun_prop)
    have h3 : ContDiff ℝ ∞ fun z : ℂ => Real.smoothTransition (4 - ‖z‖ ^ 2) :=
      Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
    exact (h2.contMDiff.comp contMDiff_position).mul (h3.contMDiff.comp contMDiff_coordinate)
  have h2 : ContMDiff 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, ℝ) ∞ fun ζ => κ (bigonCoordinate ζ) * χ ζ := fun ζ => by
    by_cases hζ : ζ ∈ bigonDomain
    · exact ((hκ.contMDiff.comp_contMDiffOn contMDiffOn_bigonCoordinate).contMDiffAt
        (isOpen_bigonDomain.mem_nhds hζ)).mul (h1 ζ)
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      rcases position_or_norm_of_notMem_bigonDomain hζ with h3 | h3
      · filter_upwards [((contMDiff_position.continuous.pow 2).tendsto ζ).eventually_const_lt h3]
          with ζ' h4
        exact mul_eq_zero_of_right _ (mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos
          (by linarith [show 1 / 16 < position ζ' ^ 2 from h4])) _)
      · filter_upwards [((continuous_coordinate.norm.pow 2).tendsto ζ).eventually_const_lt h3]
          with ζ' h4
        exact mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos
          (by linarith [show 4 < ‖ζ'.1 0‖ ^ 2 from h4])))
  have h3 : ContMDiff (𝓘(ℝ, Fin 1 → ℂ).prod 𝓘(ℝ, Fin 1 → ℂ)) 𝓘(ℝ, ℝ) ∞ (bigonFunction κ) :=
    ((Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub
      contDiff_const)).contMDiff.comp (contMDiff_position.comp contMDiff_fst)).mul
        (h2.comp contMDiff_snd)
  exact h3.comp contMDiff_ofJoined

/-- **The values on the bigon** are those of the function of the strip. -/
theorem bigonFunction_planeBigon (h : ∀ z, κ z ≠ 0 → |z.im| ≤ 1 / 4) {q : ℝ × ℝ}
    (hq : q ∈ HeegaardFloer.strip) :
    bigonFunction κ (rightCorner, stripForm planeBigon q) = κ (q.1 + q.2 * Complex.I) := by
  rw [bigonFunction, show position rightCorner = 1 / 2 from position_corner true,
    Real.smoothTransition.one_of_one_le (by norm_num), one_mul, (bigonCoordinate_planeBigon hq).2]
  by_cases h0 : κ (q.1 + q.2 * Complex.I) = 0
  · rw [h0, zero_mul]
  obtain ⟨z, hz⟩ : ∃ z, stripForm planeBigon q = planeBigon z := by
    unfold stripForm diskExtension
    split <;> exact ⟨_, rfl⟩
  have h3 := (planeBigon_mem z).1
  have h4 : |Real.tanh (Real.pi / 2 * q.2)| < 2 / 5 :=
    abs_tanh_pi_lt (by simpa using h _ h0) (by norm_num) (by norm_num) (by norm_num)
  have h5 := sq_lt_sq' (by linarith [(abs_lt.1 h4).1]) (abs_lt.1 h4).2
  rw [position_planeBigon hq, hz, Real.smoothTransition.one_of_one_le (by linarith), one_mul,
    Real.smoothTransition.one_of_one_le, mul_one]
  nlinarith [norm_nonneg ((planeBigon z).1 0)]

/-- The function vanishes far from the bigon, and where the function of the strip does. -/
theorem bigonFunction_eq_zero
    (h : position ζ.1 ≤ 1 / 4 ∨ 1 / 4 ≤ |position ζ.2| ∨ κ (bigonCoordinate ζ.2) = 0) :
    bigonFunction κ ζ = 0 := by
  rw [bigonFunction]
  rcases h with h | h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 4 * position ζ.1 - 1 ≤ 0), zero_mul]
  · have h3 : (1 / 4) ^ 2 ≤ position ζ.2 ^ 2 := by
      rw [← sq_abs (position ζ.2)]
      gcongr
    rw [Real.smoothTransition.zero_of_nonpos (by linarith : 3 - 48 * position ζ.2 ^ 2 ≤ 0)]
    simp
  · rw [h, zero_mul, mul_zero]

/-- Where the function is not zero, the time of the motion is that of the coordinate. -/
theorem bend_eq_of_bigonFunction_ne_zero (h : bigonFunction κ ζ ≠ 0) :
    bend ζ = Real.smoothTransition
      (1 / 2 - Real.tanh (Real.pi / 2 * (bigonCoordinate ζ.2).im)) := by
  have h1 : 1 / 4 < position ζ.1 := lt_of_not_ge fun h1 => h (bigonFunction_eq_zero (.inl h1))
  have h2 : ζ.2 ∈ bigonDomain := by
    by_contra h2
    refine h ?_
    rw [bigonFunction]
    rcases position_or_norm_of_notMem_bigonDomain h2 with h3 | h3
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 3 - 48 * position ζ.2 ^ 2 ≤ 0)]
      simp
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 4 - ‖ζ.2.1 0‖ ^ 2 ≤ 0)]
      simp
  rw [bend, Real.smoothTransition.one_of_one_le (by linarith), one_mul, position_eq_tanh h2,
    mul_div_cancel₀ _ two_ne_zero]

end SeidelSmith
