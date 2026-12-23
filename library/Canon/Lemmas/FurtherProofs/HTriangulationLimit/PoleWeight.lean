import Canon.Lemmas.QuantisationTheory.FiveTwoPartition.Fourier

/-!
# The weight of a tetrahedron near the pole of its dilogarithm

For `b > 0` let `h = (b + b⁻¹) / 2`.  The weight of a tetrahedron whose first angle `πa` tends to
zero acquires a simple pole: it is bounded by `1 / |u + iha|` times an exponential, and near the
origin it is asymptotic to a multiple of `1 / (u + iha)`.

## Main results

* `FurtherProofs.HTriangulationLimit.exists_norm_positiveWeight_mul_le`
* `FurtherProofs.HTriangulationLimit.exists_tendsto_positiveWeight`
-/

noncomputable section

open Complex Filter QuantisationTheory.FiveTwo QuantumTeichmuller
open scoped Real Topology

namespace FurtherProofs.HTriangulationLimit

/-- Away from the origin a complex number in the unit disc with small argument is not near `1`. -/
theorem half_norm_le_norm_one_sub_exp {x a : ℝ} (hx : x ≤ 0) (ha : 0 ≤ a) (ha1 : a ≤ 1 / 2) :
    ‖(x : ℂ) + a * I‖ ≤ 2 * (1 + |x|) * ‖1 - exp (2 * π * (x + a * I))‖ := by
  set r := Real.exp (2 * π * x) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
  have hs : 2 * a ≤ Real.sin (π * a) := by
    have := Real.mul_le_sin (x := π * a) (by positivity) (by nlinarith [Real.pi_pos])
    refine le_trans (le_of_eq ?_) this
    field_simp
  have hn : ‖1 - exp (2 * π * (x + a * I))‖ ^ 2 = (1 - r) ^ 2 + 4 * r * Real.sin (π * a) ^ 2 := by
    have e : exp (2 * π * (x + a * I)) =
        r * (Real.cos (2 * (π * a)) + Real.sin (2 * (π * a)) * I) := by
      rw [hr, ofReal_exp, ofReal_cos, ofReal_sin, ← exp_mul_I, ← exp_add]
      push_cast
      ring_nf
    rw [e, ← normSq_eq_norm_sq, normSq_apply]
    simp only [sub_re, one_re, mul_re, ofReal_re, add_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, add_im, mul_im, zero_add, zero_mul, sub_zero, sub_im, one_im, zero_sub]
    rw [Real.cos_two_mul, Real.sin_two_mul]
    linear_combination (-4 * r + 4 * r ^ 2 * Real.cos (π * a) ^ 2) * Real.sin_sq_add_cos_sq (π * a)
  have hx1 : |x| ≤ (1 + |x|) * (1 - r) := by
    have h1 := Real.add_one_le_exp (-(2 * π * x))
    rw [Real.exp_neg, ← hr] at h1
    have h2 : (1 + |x|) * r ≤ 1 := by
      rw [← le_div_iff₀ hr0, one_div]
      rw [abs_of_nonpos hx]
      nlinarith [Real.pi_gt_three]
    nlinarith
  have hz : ‖(x : ℂ) + a * I‖ ^ 2 = x ^ 2 + a ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp
    ring
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [hz, mul_pow, hn]
  have hx2 : x ^ 2 ≤ ((1 + |x|) * (1 - r)) ^ 2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg x) hx1 2
  have hx3 : 1 ≤ (1 + |x|) ^ 2 := by nlinarith [abs_nonneg x]
  have hs2 : (2 * a) ^ 2 ≤ Real.sin (π * a) ^ 2 := pow_le_pow_left₀ (by positivity) hs 2
  have key : a ^ 2 ≤ 3 * (1 - r) ^ 2 + 16 * r * Real.sin (π * a) ^ 2 := by
    have h4 : 16 * r * (2 * a) ^ 2 ≤ 16 * r * Real.sin (π * a) ^ 2 :=
      mul_le_mul_of_nonneg_left hs2 (by positivity)
    rcases le_total r (1 / 2) with h | h
    · nlinarith
    · nlinarith [sq_nonneg (1 - r), sq_nonneg a]
  have k2 : a ^ 2 ≤ (1 + |x|) ^ 2 * (3 * (1 - r) ^ 2 + 16 * r * Real.sin (π * a) ^ 2) :=
    key.trans (le_mul_of_one_le_left (by positivity) hx3)
  nlinarith

/-- The distance of `1` from the exponential, with its growth on the right. -/
theorem norm_le_mul_norm_one_sub_exp {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1 / 2) (u : ℝ) :
    ‖(u : ℂ) + a * I‖ ≤ 2 * (1 + |u|) * Real.exp (-(2 * π * max u 0)) *
      ‖1 - exp (2 * π * (u + a * I))‖ := by
  rcases le_total u 0 with hu | hu
  · rw [max_eq_right hu, mul_zero, neg_zero, Real.exp_zero, mul_one]
    exact half_norm_le_norm_one_sub_exp hu ha ha1
  have h := half_norm_le_norm_one_sub_exp (x := -u) (by linarith) ha ha1
  have e1 : ‖((-u : ℝ) : ℂ) + a * I‖ = ‖(u : ℂ) + a * I‖ := by
    rw [← norm_neg, ← norm_conj ((u : ℂ) + a * I)]
    congr 1
    simp [add_comm]
  have e2 : ‖1 - exp (2 * π * (u + a * I))‖ =
      Real.exp (2 * π * u) * ‖1 - exp (2 * π * (((-u : ℝ) : ℂ) + a * I))‖ := by
    have h1 : ‖1 - exp (2 * π * (((-u : ℝ) : ℂ) + a * I))‖ =
        ‖1 - exp (-(2 * π * (u + a * I)))‖ := by
      rw [← norm_conj (1 - exp (-(2 * π * (u + a * I))))]
      simp only [map_sub, map_one, ← exp_conj, map_neg, map_mul, map_ofNat, conj_ofReal, map_add,
        conj_I]
      congr 3
      push_cast
      ring
    have h2 : Real.exp (2 * π * u) = ‖exp (2 * π * (u + a * I))‖ := by
      rw [norm_exp]
      simp
    rw [h1, h2, ← norm_mul, mul_sub, mul_one, ← exp_add, add_neg_cancel, exp_zero, norm_sub_rev]
  rw [e1, abs_neg] at h
  rw [e2, max_eq_left hu, mul_assoc (2 * (1 + |u|)), ← mul_assoc (Real.exp _), ← Real.exp_add,
    neg_add_cancel, Real.exp_zero, one_mul]
  exact h

variable {b : ℝ}

/-- The half width for `b > 0`. -/
theorem halfWidth_ofReal_eq : halfWidth (b : ℂ) = (b + b⁻¹) / 2 := by
  simp [halfWidth, AndersenKashaev.width, ← ofReal_inv]

/-- The modulus of the weight at `x₀ = 0`. -/
theorem norm_positiveWeight (b : ℂ) (a c u : ℝ) : ‖positiveWeight b a c u 0‖ =
    Real.exp (2 * π * halfWidth b * c * u) / ‖dilogAt b u (a - 1)‖ := by
  rw [positiveWeight, norm_div, norm_exp]
  simp

variable (hb : 0 < b)
include hb

/-- Near its zero `-ih` the dilogarithm is `1 - exp (2πbζ)` times a value without zeros. -/
theorem dilogAt_sub_one_eq {a : ℝ} (ha : 0 < a) (hab : halfWidth (b : ℂ) * a < b⁻¹) (s : ℝ) :
    dilogAt b s (a - 1) = (1 - exp (2 * π * ((b * s : ℝ) + (b * halfWidth (b : ℂ) * a : ℝ) * I))) *
      faddeevPhiC b (s + (halfWidth (b : ℂ) * a + (b - b⁻¹) / 2 : ℝ) * I) := by
  have hw := halfWidth_ofReal_eq (b := b)
  have hb' : 0 < b⁻¹ := inv_pos.2 hb
  have hh : 0 < halfWidth (b : ℂ) := (isParameter_ofReal hb).halfWidth_pos
  have hbc : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.ne'
  have key := (AndersenKashaev.faddeevPhiC_sub_half (b := (b : ℂ))
    (z := s + (halfWidth (b : ℂ) * a - b⁻¹ / 2 : ℝ) * I) (by simpa using hb)).1 (by
      rw [← ofReal_inv, ofReal_re]
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_one, mul_zero, add_zero,
        zero_add]
      rw [abs_lt]
      constructor <;> nlinarith)
  have e1 : ((s : ℂ) + (halfWidth (b : ℂ) * a - b⁻¹ / 2 : ℝ) * I - b / 2 * I) =
      s + halfWidth (b : ℂ) * (a - 1 : ℝ) * I := by
    rw [hw]
    push_cast
    ring
  have e2 : ((s : ℂ) + (halfWidth (b : ℂ) * a - b⁻¹ / 2 : ℝ) * I + b / 2 * I) =
      s + (halfWidth (b : ℂ) * a + (b - b⁻¹) / 2 : ℝ) * I := by
    push_cast
    ring
  have e3 : 2 * π * (b : ℂ) * (s + (halfWidth (b : ℂ) * a - b⁻¹ / 2 : ℝ) * I) =
      2 * π * ((b * s : ℝ) + (b * halfWidth (b : ℂ) * a : ℝ) * I) - π * I := by
    push_cast
    field_simp
    ring
  rw [dilogAt, ← e1, key, e2, e3, exp_sub, exp_pi_mul_I]
  congr 1
  ring

/-- **The bound near the pole**, uniform in the angle. -/
theorem exists_norm_positiveWeight_mul_le {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    ∃ K κ a₀ : ℝ, 0 < K ∧ 0 < κ ∧ 0 < a₀ ∧ ∀ a, 0 < a → a ≤ a₀ → ∀ u : ℝ,
      ‖positiveWeight b a c u 0‖ * ‖(u : ℂ) + (halfWidth (b : ℂ) * a : ℝ) * I‖ ≤
        K * Real.exp (-κ * |u|) := by
  have hP := isParameter_ofReal hb
  have hw := halfWidth_ofReal_eq (b := b)
  set h := halfWidth (b : ℂ) with hh
  have h0 : 0 < h := hP.halfWidth_pos
  have hb' : 0 < b⁻¹ := inv_pos.2 hb
  set d := (b - b⁻¹) / 2 with hd
  set n := min b b⁻¹ with hn
  have hn0 : 0 < n := lt_min hb hb'
  have hnb : n ≤ b := min_le_left _ _
  have hnb' : n ≤ b⁻¹ := min_le_right _ _
  obtain ⟨K, hK, hle⟩ := hP.exists_bound_faddeevPhiC (Y := h - n / 2) (by linarith)
  set m := min c ((1 - c) / 2) with hm
  have hm0 : 0 < m := lt_min hc (by linarith)
  have hπ := Real.pi_pos
  refine ⟨K * (2 * (1 / b + 1 / (π * h * m))), π * h * m, min ((1 - c) / 2) (n / (2 * h)),
    by positivity, by positivity, lt_min (by linarith) (by positivity), fun a ha ha0 u => ?_⟩
  have ha1 : a ≤ (1 - c) / 2 := ha0.trans (min_le_left _ _)
  have ha2 : h * a ≤ n / 2 := by
    have := ha0.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hha : 0 < h * a := mul_pos h0 ha
  have hY : |h * a + d| ≤ h - n / 2 := by
    rw [abs_le]
    constructor <;> linarith
  have hΦ := (hle (u + (h * a + d : ℝ) * I) (by simpa using hY)).2
  have hΦ0 : faddeevPhiC b (u + (h * a + d : ℝ) * I) ≠ 0 := hP.faddeevPhiC_ne_zero (by
    have := hY.trans_lt (by linarith : h - n / 2 < h)
    simpa using this)
  have hu := norm_le_mul_norm_one_sub_exp (a := b * h * a) (by positivity) (by
    have h1 : b * (h * a) ≤ b * (b⁻¹ / 2) := mul_le_mul_of_nonneg_left (by linarith) hb.le
    have h2 : b * (b⁻¹ / 2) = 1 / 2 := by field_simp
    linarith) (b * u)
  have hz0 : ((b * u : ℝ) : ℂ) + (b * h * a : ℝ) * I = b * (u + (h * a : ℝ) * I) := by
    push_cast
    ring
  have hz : 0 < ‖(u : ℂ) + (h * a : ℝ) * I‖ := norm_pos_iff.2 fun h => by
    have := congrArg im h
    simp at this
    rcases this with h | h <;> simp_all
  set Q := ‖1 - exp (2 * π * ((b * u : ℝ) + (b * h * a : ℝ) * I))‖ with hQ
  rw [hz0, norm_mul, Complex.norm_real, Real.norm_of_nonneg hb.le] at hu
  have h1 : 0 < Q := by
    by_contra h
    rw [le_antisymm (not_lt.1 h) (norm_nonneg _), mul_zero] at hu
    exact absurd (mul_pos hb hz) (not_lt.2 hu)
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add, norm_inv] at hΦ
  rw [norm_positiveWeight, dilogAt_sub_one_eq hb ha (by linarith), norm_mul, div_mul_eq_mul_div,
    div_le_iff₀ (mul_pos h1 (norm_pos_iff.2 hΦ0)), ← hh]
  have hΦ' : 1 ≤ K * Real.exp (2 * π * max u 0 * (h * a + d)) *
      ‖faddeevPhiC b (u + (h * a + d : ℝ) * I)‖ := by
    rwa [inv_le_iff_one_le_mul₀ (norm_pos_iff.2 hΦ0)] at hΦ
  have hu' : ‖(u : ℂ) + (h * a : ℝ) * I‖ ≤
      2 * (1 / b + |u|) * Real.exp (-(2 * π * (b * max u 0))) * Q := by
    have e1 : max (b * u) 0 = b * max u 0 := by
      rw [mul_max_of_nonneg _ _ hb.le, mul_zero]
    have e2 : |b * u| = b * |u| := by rw [abs_mul, abs_of_pos hb]
    rw [e1, e2] at hu
    refine le_of_mul_le_mul_left (hu.trans_eq ?_) hb
    field_simp
  -- the exponents
  have hexp : Real.exp (2 * π * h * c * u) *
      ((1 / b + |u|) * Real.exp (-(2 * π * (b * max u 0)))) *
      Real.exp (2 * π * max u 0 * (h * a + d)) ≤
      (1 / b + 1 / (π * h * m)) * Real.exp (-(π * h * m) * |u|) := by
    have h4 : 0 < π * h * m := by positivity
    have h2 : 1 / b + |u| ≤ (1 / b + 1 / (π * h * m)) * Real.exp (π * h * m * |u|) := by
      have h3 := Real.add_one_le_exp (π * h * m * |u|)
      calc 1 / b + |u| ≤ (1 / b + 1 / (π * h * m)) * (π * h * m * |u| + 1) := by
            have : 1 / (π * h * m) * (π * h * m * |u|) = |u| := by field_simp
            have h5 : 0 ≤ 1 / b * (π * h * m * |u|) := by positivity
            have h6 : 0 < 1 / (π * h * m) := by positivity
            linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
    have h5 : 2 * π * h * c * u + -(2 * π * (b * max u 0)) + 2 * π * max u 0 * (h * a + d) ≤
        -(2 * (π * h * m)) * |u| := by
      rcases le_total u 0 with hu0 | hu0
      · rw [max_eq_right hu0, abs_of_nonpos hu0]
        have := mul_le_mul_of_nonneg_left (min_le_left c ((1 - c) / 2))
          (mul_nonneg (mul_pos hπ h0).le (neg_nonneg.2 hu0))
        rw [← hm] at this
        linarith
      · rw [max_eq_left hu0, abs_of_nonneg hu0]
        have h6 := mul_le_mul_of_nonneg_left (min_le_right c ((1 - c) / 2))
          (mul_nonneg (mul_pos hπ h0).le hu0)
        rw [← hm] at h6
        have h7 := mul_le_mul_of_nonneg_left ha1 (mul_nonneg (mul_pos hπ h0).le hu0)
        have h8 : d = b - h := by rw [hd, hw]; ring
        rw [h8]
        linarith
    calc _ = (1 / b + |u|) * Real.exp (2 * π * h * c * u + -(2 * π * (b * max u 0)) +
          2 * π * max u 0 * (h * a + d)) := by
          rw [Real.exp_add, Real.exp_add]
          ring
      _ ≤ (1 / b + 1 / (π * h * m)) * Real.exp (π * h * m * |u|) *
            Real.exp (-(2 * (π * h * m)) * |u|) :=
          mul_le_mul h2 (Real.exp_le_exp.2 h5) (Real.exp_pos _).le (by positivity)
      _ = _ := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
  set N := ‖faddeevPhiC b (u + (h * a + d : ℝ) * I)‖ with hN
  calc Real.exp (2 * π * h * c * u) * ‖(u : ℂ) + (h * a : ℝ) * I‖
      ≤ Real.exp (2 * π * h * c * u) *
          (2 * (1 / b + |u|) * Real.exp (-(2 * π * (b * max u 0))) * Q) *
          (K * Real.exp (2 * π * max u 0 * (h * a + d)) * N) :=
        (mul_le_mul_of_nonneg_left hu' (Real.exp_pos _).le).trans
          (le_mul_of_one_le_right (by positivity) hΦ')
    _ = 2 * K * (Real.exp (2 * π * h * c * u) *
          ((1 / b + |u|) * Real.exp (-(2 * π * (b * max u 0)))) *
          Real.exp (2 * π * max u 0 * (h * a + d))) * (Q * N) := by ring
    _ ≤ 2 * K * ((1 / b + 1 / (π * h * m)) * Real.exp (-(π * h * m) * |u|)) * (Q * N) := by
        gcongr
    _ = _ := by ring

/-- **The pole**: the rescaled weight tends to a multiple of `1 / (v + ih)`. -/
theorem exists_tendsto_positiveWeight (c : ℝ) : ∃ C : ℂ, C ≠ 0 ∧ ∀ v : ℝ,
    Tendsto (fun a : ℝ => (a : ℂ) * positiveWeight b a c (a * v) 0) (𝓝[>] 0)
      (𝓝 (C * ((v : ℂ) + halfWidth (b : ℂ) * I)⁻¹)) := by
  have hP := isParameter_ofReal hb
  have hw := halfWidth_ofReal_eq (b := b)
  have hb' : 0 < b⁻¹ := inv_pos.2 hb
  set h := halfWidth (b : ℂ) with hh
  have h0 : 0 < h := hP.halfWidth_pos
  set d := (b - b⁻¹) / 2 with hd
  have hd1 : |d| < h := by
    rw [abs_lt]
    constructor <;> linarith
  have hΦ : faddeevPhiC b (d * I) ≠ 0 := hP.faddeevPhiC_ne_zero (by simpa using hd1)
  refine ⟨-(exp (weightPhase (2 * h) 0 c * I) / (2 * π * b * faddeevPhiC b (d * I))),
    neg_ne_zero.2 (div_ne_zero (exp_ne_zero _) (by simp [hΦ, hb.ne'])), fun v => ?_⟩
  have hv : (v : ℂ) + h * I ≠ 0 := fun H => by
    have := congrArg im H
    simp at this
    exact h0.ne' this
  -- the pole of the exponential
  have h1 : Tendsto (fun a : ℝ => (a : ℂ) / (1 - exp (2 * π * (a * (b * (v + h * I))))))
      (𝓝[>] 0) (𝓝 (-(2 * π * (b * (v + h * I)))⁻¹)) := by
    have hd : HasDerivAt (fun z : ℂ => 1 - exp (2 * π * (z * (b * (v + h * I)))))
        (-(2 * π * (b * (v + h * I)))) 0 := by
      refine ((((hasDerivAt_id' (0 : ℂ)).mul_const ((b : ℂ) * (v + h * I))).const_mul
        (2 * π : ℂ)).cexp.const_sub 1).congr_deriv ?_
      simp
    have ht : Tendsto (fun a : ℝ => (a : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨(continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left
        nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun t ht => by
          simpa using (ne_of_gt (show (0 : ℝ) < t from ht))⟩
    have H := ((hasDerivAt_iff_tendsto_slope.1 hd).comp ht).inv₀
      (neg_ne_zero.2 (mul_ne_zero (by simp) (mul_ne_zero (ofReal_ne_zero.2 hb.ne') hv)))
    rw [inv_neg] at H
    refine H.congr fun a => ?_
    simp [slope_def_field]
  have h2 : Tendsto (fun a : ℝ => exp (2 * π * h * c * (a * v) + weightPhase (2 * h) a c * I) /
      faddeevPhiC b (a * v + (h * a + d : ℝ) * I)) (𝓝[>] 0)
      (𝓝 (exp (weightPhase (2 * h) 0 c * I) / faddeevPhiC b (d * I))) := by
    have hc : ContinuousAt (fun a : ℝ => faddeevPhiC b (a * v + (h * a + d : ℝ) * I)) 0 := by
      refine ContinuousAt.comp (g := faddeevPhiC b) ?_ (by fun_prop)
      refine (hP.differentiableAt_faddeevPhiC ?_).continuousAt
      simpa using hd1
    have hn : ContinuousAt
        (fun a : ℝ => exp (2 * π * h * c * (a * v) + weightPhase (2 * h) a c * I)) 0 := by
      unfold weightPhase
      fun_prop
    have H := (hn.tendsto.div hc.tendsto (by simpa using hΦ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simp only [ofReal_zero, zero_mul, mul_zero, zero_add] at H
    exact H
  refine ((h1.mul h2).congr' ?_).trans_eq ?_
  · filter_upwards [Ioo_mem_nhdsGT (show 0 < b⁻¹ / h by positivity)] with a ha
    rw [positiveWeight, dilogAt_sub_one_eq hb ha.1 ((lt_div_iff₀' h0).1 ha.2), ← hh]
    rw [div_mul_div_comm, mul_div_assoc']
    congr 2
    · congr 1
      push_cast
      ring_nf
    · push_cast
      ring_nf
    · rw [ofReal_mul]
  · have := ofReal_ne_zero.2 hb.ne'
    field_simp

end FurtherProofs.HTriangulationLimit

end
