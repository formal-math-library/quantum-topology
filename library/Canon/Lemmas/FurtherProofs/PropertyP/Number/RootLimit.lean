/-
Square roots with limits on half planes.
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Topology

/-!
# Square roots of functions with limits

A continuous function on a half plane whose square is exponentially near a constant is exponentially
near a square root of the constant.

## Main results

* `FurtherProofs.PropertyP.exists_norm_sub_le_of_sq`: one function.
* `FurtherProofs.PropertyP.exists_norm_sub_le_of_norm_sq_sub_le`: three functions, with errors
  which are bounded by their size.
-/

open Set Filter Topology

namespace FurtherProofs.PropertyP

/-- A square root of a function with a limit has a limit. -/
theorem exists_norm_sub_le_of_sq {f : ℂ → ℂ} {q : ℂ} {σ T K ε : ℝ} (hε : 0 < ε)
    (hf : ContinuousOn f {z | T < σ * z.re})
    (hK : ∀ z : ℂ, T < σ * z.re → ‖f z ^ 2 - q‖ ≤ K * Real.exp (-(ε * (σ * z.re)))) :
    ∃ (c : ℂ) (T' K' : ℝ), c ^ 2 = q ∧ ∀ z : ℂ, T' < σ * z.re →
      ‖f z - c‖ ≤ K' * Real.exp (-(ε / 2 * (σ * z.re))) := by
  obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq q two_pos
  have he : ∀ x : ℝ, Real.exp (-(ε * x)) = Real.exp (-(ε / 2 * x)) * Real.exp (-(ε / 2 * x)) :=
    fun x => by
      rw [← Real.exp_add]
      ring_nf
  by_cases hc : c = 0
  · refine ⟨0, T, √|K|, by rw [hc], fun z hz => abs_le_of_sq_le_sq' ?_ (by positivity) |>.2⟩
    have h1 := (hK z hz).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_nonneg _))
    rw [hc, zero_pow two_ne_zero, sub_zero, norm_pow, he] at h1
    rw [sub_zero, mul_pow, Real.sq_sqrt (abs_nonneg K), sq (Real.exp _)]
    exact h1
  have hc0 : 0 < ‖c‖ := norm_pos_iff.2 hc
  obtain ⟨T', hT', hK'⟩ : ∃ T' ≥ T, ∀ x > T', K * Real.exp (-(ε * x)) < ‖c‖ ^ 2 := by
    have h1 : Tendsto (fun x : ℝ => K * Real.exp (-(ε * x))) atTop (𝓝 (K * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hε)).const_mul K
    rw [mul_zero] at h1
    obtain ⟨T', h2⟩ := eventually_atTop.1 (h1.eventually_lt_const (show 0 < ‖c‖ ^ 2 by positivity))
    exact ⟨max T T', le_max_left _ _, fun x hx => h2 x ((le_max_right _ _).trans hx.le)⟩
  have hS : IsPreconnected {z : ℂ | T' < σ * z.re} :=
    (convex_halfSpace_gt (σ • Complex.reLm).isLinear T').isPreconnected
  have hf' := hf.mono fun z (hz : T' < σ * z.re) => hT'.trans_lt hz
  have h1 : ∀ z : ℂ, T' < σ * z.re → ‖f z - c‖ * ‖f z + c‖ ≤ K * Real.exp (-(ε * (σ * z.re))) :=
    fun z hz => by
      rw [← norm_mul]
      convert hK z (hT'.trans_lt hz) using 2
      ring
  -- one of the two roots is nearer
  have h2 : ∀ d : ℂ, d ^ 2 = c ^ 2 → (∀ z : ℂ, T' < σ * z.re →
      ‖f z - d‖ * ‖f z + d‖ ≤ K * Real.exp (-(ε * (σ * z.re)))) →
      (∀ z : ℂ, T' < σ * z.re → ‖f z - d‖ ≤ ‖f z + d‖) → ∃ (d : ℂ) (T' K' : ℝ), d ^ 2 = c ^ 2 ∧
        ∀ z : ℂ, T' < σ * z.re → ‖f z - d‖ ≤ K' * Real.exp (-(ε / 2 * (σ * z.re))) :=
    fun d hd h3 h4 => by
      refine ⟨d, T', |K| * Real.exp (-(ε / 2 * T')) / ‖c‖, hd, fun z hz => ?_⟩
      replace hd : ‖d‖ = ‖c‖ := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 hd with rfl | rfl
        exacts [rfl, norm_neg c]
      have h5 : ‖c‖ ≤ ‖f z + d‖ := by
        have h6 := norm_sub_le (f z + d) (f z - d)
        rw [show f z + d - (f z - d) = 2 * d by ring, norm_mul, Complex.norm_ofNat, hd] at h6
        linarith [h4 z hz]
      have h6 := (mul_le_mul_of_nonneg_left h5 (norm_nonneg (f z - d))).trans (h3 z hz)
      have h7 : Real.exp (-(ε / 2 * (σ * z.re))) ≤ Real.exp (-(ε / 2 * T')) :=
        Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hz.le (by positivity)))
      rw [div_mul_eq_mul_div, le_div_iff₀ hc0]
      refine h6.trans ?_
      rw [he, mul_assoc]
      exact mul_le_mul (le_abs_self K) (mul_le_mul_of_nonneg_right h7 (Real.exp_nonneg _))
        (by positivity) (abs_nonneg K)
  by_cases h3 : ∀ z : ℂ, T' < σ * z.re → ‖f z - c‖ ≤ ‖f z + c‖
  · exact h2 c rfl h1 h3
  · push Not at h3
    obtain ⟨a, ha, ha'⟩ := h3
    refine h2 (-c) (neg_sq c) (fun z hz => ?_) fun z hz => ?_
    · rw [sub_neg_eq_add, ← sub_eq_add_neg, mul_comm]
      exact h1 z hz
    · rw [sub_neg_eq_add, ← sub_eq_add_neg]
      by_contra! h4
      obtain ⟨x, hx, h5⟩ := hS.intermediate_value₂ hz ha (hf'.sub continuousOn_const).norm
        (hf'.add continuousOn_const).norm h4.le ha'.le
      have h6 := (h1 x hx).trans_lt (hK' _ hx)
      have h7 := norm_sub_le (f x + c) (f x - c)
      rw [show f x + c - (f x - c) = 2 * c by ring, norm_mul, Complex.norm_ofNat] at h7
      simp only [Pi.sub_apply, Pi.add_apply] at h5
      nlinarith [norm_nonneg (f x + c)]

/-- A vector of functions whose squares have limits has a limit. -/
theorem exists_norm_sub_le_of_norm_sq_sub_le {f : ℂ → Fin 3 → ℂ} {N : ℂ → ℝ} {q : Fin 3 → ℂ}
    {σ T C K ε : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) (hK : 0 ≤ K) (hf : Continuous f) (hN : ∀ z, 0 ≤ N z)
    (h1 : ∀ z : ℂ, T < σ * z.re →
      N z ≤ C * (‖f z‖ + K * Real.exp (-(ε * (σ * z.re))) * N z))
    (h2 : ∀ z : ℂ, T < σ * z.re →
      ‖f z ^ 2 - q‖ ≤ K * Real.exp (-(ε * (σ * z.re))) * N z ^ 2) :
    ∃ (c : Fin 3 → ℂ) (T' K' : ℝ), ∀ z : ℂ, T' < σ * z.re →
      N z ≤ K' * ‖c‖ ∧ ‖f z - c‖ ≤ K' * Real.exp (-(ε / 2 * (σ * z.re))) := by
  have he := fun x : ℝ => Real.exp_pos (-(ε * x))
  obtain ⟨T₁, hT₁, h3⟩ : ∃ T₁ ≥ T, ∀ x > T₁,
      K * (C + (2 * C) ^ 2) * Real.exp (-(ε * x)) < 1 / 2 := by
    have h3 : Tendsto (fun x : ℝ => K * (C + (2 * C) ^ 2) * Real.exp (-(ε * x))) atTop
        (𝓝 (K * (C + (2 * C) ^ 2) * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hε)).const_mul _
    rw [mul_zero] at h3
    obtain ⟨T', h4⟩ := eventually_atTop.1 (h3.eventually_lt_const one_half_pos)
    exact ⟨max T T', le_max_left _ _, fun x hx => h4 x ((le_max_right _ _).trans hx.le)⟩
  -- the functions are bounded
  have h4 : ∀ z : ℂ, T₁ < σ * z.re → N z ≤ 2 * C * ‖f z‖ ∧
      ‖f z ^ 2 - q‖ ≤ K * (8 * C ^ 2 * ‖q‖) * Real.exp (-(ε * (σ * z.re))) ∧
        ‖f z‖ ^ 2 ≤ 2 * ‖q‖ := fun z hz => by
    have h5 := h3 _ hz
    have h6 := h1 z (hT₁.trans_lt hz)
    have h7 := h2 z (hT₁.trans_lt hz)
    set e := Real.exp (-(ε * (σ * z.re))) with hedef
    have he := he (σ * z.re)
    have h8 : N z ≤ 2 * C * ‖f z‖ := by
      have h9 : K * C * e ≤ 1 / 2 := by
        nlinarith [mul_nonneg (mul_nonneg hK (sq_nonneg (2 * C))) he.le]
      nlinarith [hN z]
    have h9 : K * e * N z ^ 2 ≤ K * e * (2 * C * ‖f z‖) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hN z) h8 2) (by positivity)
    have h10 : ‖f z‖ ^ 2 ≤ ‖f z ^ 2 - q‖ + ‖q‖ := by
      refine (Real.le_sqrt (norm_nonneg _) (by positivity)).1 ?_
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun l => Real.le_sqrt_of_sq_le ?_
      exact (norm_pow (f z l) 2).symm.trans_le ((norm_le_pi_norm (f z ^ 2) l).trans
        (norm_le_norm_sub_add _ _))
    have h11 : K * (2 * C) ^ 2 * e ≤ 1 / 2 := by
      nlinarith [mul_nonneg (mul_nonneg hK hC) he.le]
    have h12 : ‖f z‖ ^ 2 ≤ 2 * ‖q‖ := by
      nlinarith [mul_le_mul_of_nonneg_right h11 (sq_nonneg ‖f z‖)]
    refine ⟨h8, ?_, h12⟩
    nlinarith [mul_le_mul_of_nonneg_left h12 (show 0 ≤ K * e * (2 * C) ^ 2 by positivity)]
  choose c T' K' hc h7 using fun l => exists_norm_sub_le_of_sq hε (f := fun z => f z l) (q := q l)
    ((continuous_apply l).comp hf).continuousOn fun z hz => (norm_le_pi_norm (f z ^ 2 - q) l).trans
      (h4 z hz).2.1
  refine ⟨c, T₁ + ∑ l, |T' l - T₁|, 3 * C + ∑ l, |K' l|, fun z hz => ?_⟩
  have h8 : ∀ (g : Fin 3 → ℝ) l, |g l| ≤ ∑ l, |g l| := fun g l =>
    Finset.single_le_sum (f := fun l => |g l|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l)
  obtain ⟨h9, -, h10⟩ := h4 z ((le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
    abs_nonneg _)).trans_lt hz)
  have h11 : 0 ≤ ∑ l, |K' l| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  constructor
  · have h12 : ‖q‖ ≤ ‖c‖ ^ 2 := (pi_norm_le_iff_of_nonneg (sq_nonneg _)).2 fun l => by
      rw [← hc, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm c l) 2
    have h13 : ‖f z‖ ≤ 3 / 2 * ‖c‖ := by nlinarith [norm_nonneg (f z), norm_nonneg c]
    nlinarith [mul_le_mul_of_nonneg_left h13 hC, mul_nonneg h11 (norm_nonneg c)]
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => (h7 l z ?_).trans
      (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    · linarith [h8 (fun l => T' l - T₁) l, le_abs_self (T' l - T₁)]
    · linarith [h8 K' l, le_abs_self (K' l)]

end FurtherProofs.PropertyP
