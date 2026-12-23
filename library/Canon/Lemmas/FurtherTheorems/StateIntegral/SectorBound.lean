/-
Faddeev's quantum dilogarithm in the sectors below its poles.
-/
import Canon.Lemmas.AndersenKashaev.ParameterBounds
import Canon.Lemmas.FurtherNotions.Agreement.DilogarithmHolomorphic

/-!
# The quantum dilogarithm below its poles

The poles of Faddeev's quantum dilogarithm lie in a cone with the apex `i (b + b⁻¹) / 2`.  A line
below the apex may be turned up at both ends, as long as it is less steep than the cone.  Between
the real line and this contour the absolute value of the quantum dilogarithm is
`exp (-2 π Re x Im x)` on the right and `1` on the left, up to bounded factors.

## Main results

* `Supplements.StateIntegral.ne_pole`: there are no poles below the contour.
* `Supplements.StateIntegral.exists_abs_log_norm_faddeevPhiC_le`: the growth below it, uniformly
  for parameters near a given one.
-/

open Complex Filter Topology Finset
open AndersenKashaev (width)
open Checks.FaddeevProduct (partialProd)

open scoped Real

namespace Supplements.StateIntegral

variable {b x : ℂ} {ε δ : ℝ}

/-- The cone of the poles is as steep for `b⁻¹` as for `b`. -/
theorem mul_abs_im_inv_lt (hb : 0 < b.re) (h : δ * |b.im| < b.re) : δ * |b⁻¹.im| < b⁻¹.re := by
  have hn : 0 < normSq b := normSq_pos.2 (ne_zero_of_re_pos hb)
  rw [inv_im, inv_re, abs_div, abs_neg, abs_of_pos hn, mul_div_assoc']
  exact (div_lt_div_iff_of_pos_right hn).2 h

/-- There are no poles below a line with turned up ends that is less steep than their cone and
passes below the first pole. -/
theorem ne_pole (hb : 0 < b.re) (hδ : 0 ≤ δ) (h : δ * |b.im| < b.re)
    (h' : ε + δ * |(b + b⁻¹).im / 2| < (b + b⁻¹).re / 2) (hx : x.im ≤ ε + δ * |x.re|) (m n : ℕ) :
    x ≠ I / 2 * (b + b⁻¹) + m * (I * b) + n * (I * b⁻¹) := by
  rintro rfl
  have hi := mul_abs_im_inv_lt hb h
  have e : I / 2 * (b + b⁻¹) + m * (I * b) + n * (I * b⁻¹) =
      I * (((b + b⁻¹) / (2 : ℝ)) + ((m : ℝ) : ℂ) * b + ((n : ℝ) : ℂ) * b⁻¹) := by
    push_cast
    ring
  rw [e, I_mul_im, I_mul_re, abs_neg, add_re, add_re, re_ofReal_mul, re_ofReal_mul, add_im, add_im,
    im_ofReal_mul, im_ofReal_mul, div_ofReal_re, div_ofReal_im] at hx
  have h1 : |(b + b⁻¹).im / 2 + m * b.im + n * b⁻¹.im| ≤
      |(b + b⁻¹).im / 2| + m * |b.im| + n * |b⁻¹.im| := by
    refine (abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) ?_) <;>
      rw [abs_mul, Nat.abs_cast]
  have h2 := mul_le_mul_of_nonneg_left h1 hδ
  have h3 := mul_le_mul_of_nonneg_left h.le m.cast_nonneg
  have h4 := mul_le_mul_of_nonneg_left hi.le n.cast_nonneg
  linarith

/-- A product of factors near `1`. -/
theorem abs_log_norm_prod_le {f : ℕ → ℂ} {n : ℕ} {q : ℝ} (hq : q ≤ 1 / 2)
    (h : ∀ j < n, ‖f j‖ ≤ q) : ∏ j ∈ range n, (1 + f j) ≠ 0 ∧
      |Real.log ‖∏ j ∈ range n, (1 + f j)‖| ≤ n * (3 / 2 * q) := by
  have hne (j : ℕ) (hj : j ∈ range n) : 1 + f j ≠ 0 := fun h0 => by
    have := (h j (mem_range.1 hj)).trans hq
    rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one] at this
    norm_num at this
  refine ⟨prod_ne_zero_iff.2 hne, ?_⟩
  rw [norm_prod, Real.log_prod fun j hj => norm_ne_zero_iff.2 (hne j hj)]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (3 / 2 * q) fun j hj => ?_).trans
    (by rw [card_range, nsmul_eq_mul]))
  rw [← log_re]
  refine (abs_re_le_norm _).trans ((norm_log_one_add_half_le_self ((h j (mem_range.1 hj)).trans
    hq)).trans (by gcongr; exact h j (mem_range.1 hj)))

/-- The factors of the functional equation lie far to the left if the point does. -/
theorem abs_re_mul_step_sub_le (b x : ℂ) {j n : ℕ} (hj : j < n) (hx : (n - 1 / 2) * b.re ≤ x.im)
    (hb : 0 < b.re) :
    |(b * (x + -1 * (j + 1 / 2) * b * I)).re - b.re * x.re| ≤ |b.im| * x.im := by
  have h1 : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  have e : (b * (x + -1 * (j + 1 / 2) * b * I)).re - b.re * x.re =
      b.im * (2 * (j + 1 / 2) * b.re - x.im) := by
    have : (-1 * ((j : ℂ) + 1 / 2) * b * I) = ((-(j + 1 / 2) : ℝ) : ℂ) * (b * I) := by
      push_cast
      ring
    rw [this, mul_re, add_re, add_im, re_ofReal_mul, im_ofReal_mul, mul_I_re, mul_I_im]
    ring
  rw [e, abs_mul]
  refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _)
  · have : 0 ≤ 2 * ((j : ℝ) + 1 / 2) * b.re := by positivity
    linarith
  · nlinarith

/-- The growth far away from the imaginary axis. -/
theorem exists_abs_log_norm_le_of_le {κ M C₀ : ℝ} (hκ : 0 < κ) (hδ : 0 ≤ δ) (ε : ℝ) :
    ∃ R C : ℝ, ∀ b : ℂ, ‖b‖ ≤ M → κ ≤ b.re - δ * |b.im| →
      (∀ z : ℂ, |z.im| ≤ b.re / 2 →
        |(faddeevPhiLog b z).re + 2 * π * max z.re 0 * z.im| ≤ C₀) →
      ∀ x : ℂ, R ≤ |x.re| → 0 ≤ x.im → x.im ≤ ε + δ * |x.re| →
        |Real.log ‖faddeevPhiC b x‖ + 2 * π * max x.re 0 * x.im| ≤ C := by
  refine ⟨(M * |ε| + M ^ 2 / 2 + 1) / κ, C₀ + 3 / 2 * (Real.exp (2 * π * (M * |ε|)) *
    (|ε| / κ + 1 / 2 + δ / κ * (2 * π * κ)⁻¹)), fun b hM hb' hC₀ x hR hx0 hx => ?_⟩
  have hπ := Real.two_le_pi
  set r := |x.re| with hr
  have hr0 : 0 ≤ r := abs_nonneg _
  have him := (abs_im_le_norm b).trans hM
  have hre := ((le_abs_self _).trans (abs_re_le_norm b)).trans hM
  have hd : 0 ≤ δ * |b.im| := mul_nonneg hδ (abs_nonneg _)
  have hb : 0 < b.re := by linarith
  have hM0 : 0 < M := hb.trans_le hre
  rw [div_le_iff₀ hκ] at hR
  have hinv := AndersenKashaev.inv_re_pos hb
  -- the number of steps down to the strip
  obtain ⟨n, hn⟩ : ∃ n, n = ⌊x.im / b.re + 1 / 2⌋₊ := ⟨_, rfl⟩
  have hn1 : (n - 1 / 2) * b.re ≤ x.im := by
    rw [← le_div_iff₀ hb, sub_le_iff_le_add, hn]
    exact Nat.floor_le (by positivity)
  have hn2 : x.im < (n + 1 / 2) * b.re := by
    rw [← div_lt_iff₀ hb]
    have := Nat.lt_floor_add_one (x.im / b.re + 1 / 2)
    rw [← hn] at this
    linarith
  have hstep : |x.im - n * b.re| ≤ b.re / 2 := by
    rw [abs_le]
    constructor <;> linarith
  have hPhi := FurtherNotions.FaddeevPhi.faddeevPhiC_eq hb
    (by rw [width]; linarith : -(width b / 2) < x.im)
    (hstep.trans_lt (by rw [width]; linarith))
  -- the factors
  have himx : |b.im| * x.im ≤ M * |ε| + δ * |b.im| * r := by
    have h1 : |b.im| * x.im ≤ |b.im| * (|ε| + δ * r) :=
      mul_le_mul_of_nonneg_left (hx.trans (by linarith [le_abs_self ε])) (abs_nonneg _)
    linarith [mul_le_mul_of_nonneg_right him (abs_nonneg ε)]
  set q := Real.exp (-(2 * π * (κ * r - M * |ε|))) with hq
  have hq2 : q ≤ 1 / 2 := by
    have h1 : (2 : ℝ) ≤ Real.exp (2 * π * (κ * r - M * |ε|)) := by
      have h2 : 1 ≤ κ * r - M * |ε| := by linarith [sq_nonneg M]
      linarith [Real.add_one_le_exp (2 * π * (κ * r - M * |ε|)),
        one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ 2 * π) h2]
    rw [hq, Real.exp_neg, one_div]
    exact inv_anti₀ two_pos h1
  have hnq : n * (3 / 2 * q) ≤ 3 / 2 * (Real.exp (2 * π * (M * |ε|)) *
      (|ε| / κ + 1 / 2 + δ / κ * (2 * π * κ)⁻¹)) := by
    have h1 : (n : ℝ) ≤ |ε| / κ + 1 / 2 + δ / κ * r := by
      have h2 : ((n : ℝ) - 1 / 2) * κ ≤ |ε| + δ * r := by
        rcases le_or_gt (n : ℝ) (1 / 2) with h | h
        · have : ((n : ℝ) - 1 / 2) * κ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hκ.le
          have := mul_nonneg hδ hr0
          linarith [abs_nonneg ε]
        · have : ((n : ℝ) - 1 / 2) * κ ≤ (n - 1 / 2) * b.re :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          linarith [le_abs_self ε]
      rw [← le_div_iff₀ hκ] at h2
      have : (|ε| + δ * r) / κ = |ε| / κ + δ / κ * r := by ring
      linarith
    have h3 : r * Real.exp (-(2 * π * κ * r)) ≤ (2 * π * κ)⁻¹ := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), ← div_eq_inv_mul,
        le_div_iff₀ (by positivity)]
      linarith [Real.add_one_le_exp (2 * π * κ * r)]
    have h4 : Real.exp (-(2 * π * κ * r)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ 2 * π * κ * r := by positivity
      linarith)
    have h5 : q = Real.exp (2 * π * (M * |ε|)) * Real.exp (-(2 * π * κ * r)) := by
      rw [hq, ← Real.exp_add]
      ring_nf
    have h6 : (n : ℝ) * Real.exp (-(2 * π * κ * r)) ≤
        |ε| / κ + 1 / 2 + δ / κ * (2 * π * κ)⁻¹ := by
      refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
      rw [add_mul, mul_assoc (δ / κ)]
      exact add_le_add (mul_le_of_le_one_right (by positivity) h4)
        (mul_le_mul_of_nonneg_left h3 (by positivity))
    rw [h5]
    calc n * (3 / 2 * (Real.exp (2 * π * (M * |ε|)) * Real.exp (-(2 * π * κ * r))))
        = 3 / 2 * (Real.exp (2 * π * (M * |ε|)) * (n * Real.exp (-(2 * π * κ * r)))) := by ring
      _ ≤ _ := by gcongr
  have hfac (j : ℕ) (hj : j < n) :
      |(b * (x + -1 * (j + 1 / 2) * b * I)).re - b.re * x.re| ≤ M * |ε| + δ * |b.im| * r :=
    (abs_re_mul_step_sub_le b x hj hn1 hb).trans himx
  set w := x - n * b * I with hw
  have hwre : w.re = x.re + n * b.im := by simp [hw]
  have hwim : w.im = x.im - n * b.re := by simp [hw]
  have hlog := hC₀ w (by rwa [hwim])
  have hκr := mul_le_mul_of_nonneg_right hb' hr0
  have hnim : |(n : ℝ) * b.im| * b.re ≤ M * |ε| + δ * |b.im| * r + M ^ 2 / 2 := by
    rw [abs_mul, Nat.abs_cast]
    linarith [mul_le_mul_of_nonneg_left hn1 (abs_nonneg b.im), mul_le_mul him hre hb.le hM0.le]
  have hprod {f : ℕ → ℂ} (hf : ∀ j < n, (f j).re ≤ -(2 * π * (κ * r - M * |ε|))) :
      ∏ j ∈ range n, (1 + exp (f j)) ≠ 0 ∧ |Real.log ‖∏ j ∈ range n, (1 + exp (f j))‖| ≤
        3 / 2 * (Real.exp (2 * π * (M * |ε|)) * (|ε| / κ + 1 / 2 + δ / κ * (2 * π * κ)⁻¹)) :=
    (abs_log_norm_prod_le hq2 fun j hj => by
      rw [norm_exp]
      exact Real.exp_le_exp.2 (hf j hj)).imp_right (·.trans hnq)
  have hexp := norm_ne_zero_iff.2 (exp_ne_zero (faddeevPhiLog b w))
  rcases le_total x.re 0 with h | h
  · have hr' : x.re = -r := by rw [hr, abs_of_nonpos h, neg_neg]
    have hw0 : w.re ≤ 0 := by
      refine nonpos_of_mul_nonpos_left (b := b.re) ?_ hb
      rw [hwre, add_mul, hr']
      linarith [mul_le_mul_of_nonneg_right (le_abs_self ((n : ℝ) * b.im)) hb.le]
    rw [max_eq_right hw0] at hlog
    obtain ⟨h0, h1⟩ := hprod (f := fun j => 2 * π * b * (x + -1 * (j + 1 / 2) * b * I))
      fun j hj => by
        have := (abs_le.1 (hfac j hj)).2
        rw [hr'] at this
        rw [show 2 * π * b * (x + -1 * (j + 1 / 2) * b * I) =
          ((2 * π : ℝ) : ℂ) * (b * (x + -1 * (j + 1 / 2) * b * I)) by push_cast; ring,
          re_ofReal_mul, ← mul_neg]
        exact mul_le_mul_of_nonneg_left (by linarith) Real.two_pi_pos.le
    rw [max_eq_right h, hPhi, partialProd, norm_div, Real.log_div hexp (norm_ne_zero_iff.2 h0),
      norm_exp, Real.log_exp]
    simp only [mul_zero, zero_mul, add_zero] at hlog ⊢
    exact (abs_sub _ _).trans (add_le_add hlog h1)
  · have hr' : x.re = r := by rw [hr, abs_of_nonneg h]
    have hw0 : 0 ≤ w.re := by
      refine nonneg_of_mul_nonneg_left (b := b.re) ?_ hb
      rw [hwre, add_mul, hr']
      linarith [mul_le_mul_of_nonneg_right (neg_abs_le ((n : ℝ) * b.im)) hb.le]
    rw [max_eq_left hw0] at hlog
    obtain ⟨h0, h1⟩ := hprod (f := fun j => 2 * π * b * (-x + (j + 1 / 2) * b * I)) fun j hj => by
      have := (abs_le.1 (hfac j hj)).1
      rw [hr'] at this
      rw [show 2 * π * b * (-x + (j + 1 / 2) * b * I) =
        ((2 * π : ℝ) : ℂ) * -(b * (x + -1 * (j + 1 / 2) * b * I)) by push_cast; ring,
        re_ofReal_mul, neg_re, ← mul_neg]
      exact mul_le_mul_of_nonneg_left (by linarith) Real.two_pi_pos.le
    have e : ∏ j ∈ range n, (1 + exp (2 * π * b * (x - (j + 1 / 2) * b * I))) =
        partialProd (-1) b n x := prod_congr rfl fun j _ => by ring_nf
    rw [FurtherTheorems.StateIntegral.prod_one_add_exp_neg, e] at h0 h1
    have hp := norm_ne_zero_iff.2 (right_ne_zero_of_mul h0)
    have key : (-(2 * π * b * (n * x - n ^ 2 / 2 * b * I))).re =
        2 * π * w.re * w.im - 2 * π * x.re * x.im := by
      rw [hwre, hwim, show -(2 * π * b * (n * x - n ^ 2 / 2 * b * I)) =
        ((-(2 * π * n) : ℝ) : ℂ) * (b * x) + ((π * n ^ 2 : ℝ) : ℂ) * (b * b * I) by
          push_cast
          ring, add_re, re_ofReal_mul, re_ofReal_mul]
      simp
      ring
    rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 (exp_ne_zero _)) hp, norm_exp, Real.log_exp,
      key] at h1
    rw [max_eq_left h, hPhi, norm_div, Real.log_div hexp hp, norm_exp, Real.log_exp]
    refine (le_of_eq ?_).trans ((abs_sub _ _).trans (add_le_add hlog h1))
    congr 1
    ring

/-- Between the real line and the contour the quantum dilogarithm does not vanish. -/
theorem faddeevPhiC_ne_zero (hb : 0 < b.re) (hδ : 0 ≤ δ) (h : δ * |b.im| < b.re)
    (h' : ε + δ * |(b + b⁻¹).im / 2| < (b + b⁻¹).re / 2) (h0 : 0 ≤ x.im)
    (hx : x.im ≤ ε + δ * |x.re|) : faddeevPhiC b x ≠ 0 := fun e => by
  obtain ⟨m, n, e⟩ := (FurtherNotions.faddeevPhiC_eq_zero_iff_of_nonneg hb h0).1 e
  exact ne_pole hb hδ h h' hx m n e

/-- **The growth of the quantum dilogarithm below its poles.**  Between the real line and a line
that is turned up at both ends and passes below the poles, the logarithm of its absolute value is
within a constant of `-2 π max (Re x, 0) Im x`, with the same constant for all parameters near a
given one. -/
theorem exists_abs_log_norm_faddeevPhiC_le (hb : 0 < b.re) (hδ : 0 ≤ δ) (h : δ * |b.im| < b.re)
    (h' : ε + δ * |(b + b⁻¹).im / 2| < (b + b⁻¹).re / 2) :
    ∃ C : ℝ, ∀ᶠ a in 𝓝 b, ∀ x : ℂ, 0 ≤ x.im → x.im ≤ ε + δ * |x.re| →
      |Real.log ‖faddeevPhiC a x‖ + 2 * π * max x.re 0 * x.im| ≤ C := by
  have hinv := AndersenKashaev.inv_re_pos hb
  have hw := AndersenKashaev.width_pos hb
  have hwc := QuantisationTheory.FiveTwo.continuousAt_width hb
  have hre : ContinuousAt (fun a : ℂ => a.re) b := by fun_prop
  obtain ⟨s, hs, hs1⟩ := exists_between
    ((div_lt_one hw).2 (by rw [width]; linarith) : b.re / width b < 1)
  obtain ⟨r, C₀, hr, hC₀⟩ := AndersenKashaev.exists_abs_re_faddeevPhiLog_le_nhds hb hs1
  obtain ⟨R, C₁, hC₁⟩ := exists_abs_log_norm_le_of_le (κ := (b.re - δ * |b.im|) / 2)
    (M := ‖b‖ + 1) (C₀ := C₀) (by linarith) hδ ε
  set K : Set ℂ := (Set.Icc (-R) R ×ℂ Set.Icc 0 (|ε| + δ * |R|)) ∩ {x | x.im ≤ ε + δ * |x.re|}
  have hK : IsCompact K := (isCompact_Icc.reProdIm isCompact_Icc).inter_right
    (isClosed_le continuous_im (by fun_prop))
  have hF (x : ℂ) (hx : x ∈ K) : ContinuousAt (fun p : ℂ × ℂ =>
      |Real.log ‖faddeevPhiC p.1 p.2‖ + 2 * π * max p.2.re 0 * p.2.im|) (b, x) := by
    have h1 := (FurtherNotions.differentiableAt_faddeevPhiC hb (ne_pole hb hδ h h' hx.2)).continuousAt
    have h2 := norm_ne_zero_iff.2 (faddeevPhiC_ne_zero hb hδ h h' hx.1.2.1 hx.2)
    exact ((h1.norm.log h2).add (by fun_prop)).abs
  obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn (f := fun x : ℂ =>
    |Real.log ‖faddeevPhiC b x‖ + 2 * π * max x.re 0 * x.im|) fun x hx =>
      (ContinuousAt.comp (f := fun x : ℂ => (b, x)) (hF x hx) (by fun_prop)).continuousWithinAt
  have h1 : ∀ᶠ a in 𝓝 b, ∀ x ∈ K,
      |Real.log ‖faddeevPhiC a x‖ + 2 * π * max x.re 0 * x.im| < C₂ + 1 :=
    hK.eventually_forall_of_forall_eventually fun x hx => by
      exact (hF x hx).eventually_lt continuousAt_const (by
        have := hC₂ x hx
        rw [Real.norm_eq_abs, abs_abs] at this
        linarith)
  refine ⟨max C₁ (C₂ + 1), ?_⟩
  filter_upwards [h1, Metric.closedBall_mem_nhds b hr,
    (by fun_prop : ContinuousAt (fun a : ℂ => ‖a‖) b).eventually_lt continuousAt_const
      (lt_add_one ‖b‖),
    ContinuousAt.eventually_lt continuousAt_const
      (by fun_prop : ContinuousAt (fun a : ℂ => a.re - δ * |a.im|) b)
      (by linarith : (b.re - δ * |b.im|) / 2 < b.re - δ * |b.im|),
    hre.eventually_lt (hwc.const_mul s) ((div_lt_iff₀ hw).1 hs)] with a ha1 ha2 ha3 ha4 ha5 x h0 hx
  rcases le_total R |x.re| with hR | hR
  · refine le_max_of_le_left (hC₁ a ha3.le ha4.le (fun z hz => (hC₀ a ha2).2 z ?_) x hR h0 hx)
    linarith
  · refine le_max_of_le_right (ha1 x ⟨⟨abs_le.1 hR, h0, hx.trans ?_⟩, hx⟩).le
    exact add_le_add (le_abs_self ε) (mul_le_mul_of_nonneg_left (hR.trans (le_abs_self R)) hδ)

end Supplements.StateIntegral
