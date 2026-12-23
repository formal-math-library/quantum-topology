/-
Cutoffs on the logarithmic scale.
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Cutoffs on the logarithmic scale

The cutoffs `χ (log s / n)` tend to one on the half-line while the integrals of `s (h')²` tend to
zero.

## Main results

* `FurtherTheorems.NahmPole.exists_logCutoff`: the cutoffs.
-/

open Set Real MeasureTheory
open scoped ContDiff

noncomputable section

namespace FurtherTheorems.NahmPole

/-- **Cutoffs on the logarithmic scale.**  There are test functions on the half-line that are one on
`[1, 2]`, are supported in `[exp (-2 n), exp (2 n)]` and have derivatives at most `M / (n s)`. -/
theorem exists_logCutoff : ∃ M : ℝ, ∀ n : ℝ, 1 ≤ n → ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧
    tsupport h ⊆ Icc (exp (-2 * n)) (exp (2 * n)) ∧ (∀ s ∈ Icc (1 : ℝ) 2, h s = 1) ∧
    ∀ s, 0 < s → |deriv h s| ≤ M / (n * s) := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχ : ContDiff ℝ ∞ χ := χ.contDiff
  obtain ⟨M, hM⟩ := (hχ.continuous_deriv (by simp)).bounded_above_of_compact_support
    χ.hasCompactSupport.deriv
  refine ⟨M, fun n hn => ?_⟩
  have hn0 : 0 < n := one_pos.trans_le hn
  set h : ℝ → ℝ := fun s => if 0 < s then χ (log s / n) else 0
  have hpos : ∀ s, 0 < s → h s = χ (log s / n) := fun s hs => if_pos hs
  have hsupp : tsupport h ⊆ Icc (exp (-2 * n)) (exp (2 * n)) := by
    refine closure_minimal (fun s hs => ?_) isClosed_Icc
    have h0 : 0 < s := by_contra fun h0 => hs (if_neg h0)
    have h1 : log s / n ∈ Metric.ball (0 : ℝ) 2 := by
      rw [← χ.support_eq]
      exact fun h1 => hs ((hpos s h0).trans h1)
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt, lt_div_iff₀ hn0, div_lt_iff₀ hn0] at h1
    exact ⟨(le_log_iff_exp_le h0).1 h1.1.le, (log_le_iff_le_exp h0).1 h1.2.le⟩
  have hev : ∀ s, 0 < s → h =ᶠ[nhds s] fun s => χ (log s / n) := fun s hs => by
    filter_upwards [lt_mem_nhds hs] with y hy using hpos y hy
  refine ⟨h, contDiff_iff_contDiffAt.2 fun s => ?_, hsupp, fun s hs => ?_, fun s hs => ?_⟩
  · by_cases hs : 0 < s
    · exact (hχ.contDiffAt.comp s ((contDiffAt_log.2 hs.ne').div_const n)).congr_of_eventuallyEq
        (hev s hs)
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.1 fun h => hs ((exp_pos _).trans_le (hsupp h).1))
  · have hs0 : 0 < s := one_pos.trans_le hs.1
    rw [hpos s hs0]
    refine χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 ?_)
    have h1 := log_nonneg hs.1
    have h2 := log_le_sub_one_of_pos hs0
    rw [Real.norm_of_nonneg (by positivity)]
    exact (div_le_one hn0).2 (by linarith [hs.2])
  · have hd : HasDerivAt h (deriv χ (log s / n) * (s⁻¹ / n)) s :=
      (((hχ.differentiable (by simp) _).hasDerivAt.comp s ((hasDerivAt_log hs.ne').div_const
        n)).congr_of_eventuallyEq (hev s hs))
    rw [hd.deriv, abs_mul, abs_of_pos (by positivity : 0 < s⁻¹ / n), div_eq_mul_inv M]
    refine mul_le_mul (hM _) (le_of_eq ?_) (by positivity) ((norm_nonneg _).trans (hM 0))
    rw [mul_inv, div_eq_inv_mul]

/-- A power times a decaying exponential is bounded. -/
theorem exists_rpow_mul_exp_le {p : ℝ} (hp : 0 ≤ p) :
    ∃ K, ∀ s, 0 < s → s ^ p * (1 + s) ^ 2 * exp (-2 * s) ≤ K := by
  set N := ⌈p⌉₊ + 2
  refine ⟨N.factorial * exp 1, fun s hs => ?_⟩
  have h1 : s ^ p ≤ (1 + s) ^ ⌈p⌉₊ := by
    rw [← rpow_natCast]
    exact (rpow_le_rpow hs.le (by linarith) hp).trans
      (rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil p))
  have h2 : (1 + s) ^ N ≤ N.factorial * exp (1 + s) := by
    have := pow_div_factorial_le_exp (1 + s) (by positivity) N
    rwa [div_le_iff₀' (by positivity)] at this
  calc s ^ p * (1 + s) ^ 2 * exp (-2 * s)
      ≤ (1 + s) ^ ⌈p⌉₊ * (1 + s) ^ 2 * exp (-2 * s) := by gcongr
    _ = (1 + s) ^ N * exp (-2 * s) := by rw [← pow_add]
    _ ≤ N.factorial * exp (1 + s) * exp (-2 * s) := by gcongr
    _ = N.factorial * exp (1 - s) := by rw [mul_assoc, ← exp_add]; ring_nf
    _ ≤ N.factorial * exp 1 := by gcongr; linarith

/-- **No weighted Hardy inequality at the exponent of an indicial root or beyond.** -/
theorem not_forall_integral_le {p : ℝ} (hp : 0 ≤ p) (C : ℝ) : ¬∀ h : ℝ → ℝ, ContDiff ℝ ∞ h →
    HasCompactSupport h → tsupport h ⊆ Ioi 0 →
    ∫ s, s ^ (p + 1) * exp (-2 * s) * h s ^ 2 ≤
      C * ∫ s, s ^ (p + 1) * (1 + s) ^ 2 * exp (-2 * s) * deriv h s ^ 2 := by
  intro H
  obtain ⟨M, hM⟩ := exists_logCutoff
  obtain ⟨K, hK⟩ := exists_rpow_mul_exp_le hp
  have key : ∀ n : ℝ, 1 ≤ n → exp (-4) ≤ |C| * (M ^ 2 * K * 4) * n⁻¹ := by
    intro n hn
    have hn0 : 0 < n := one_pos.trans_le hn
    obtain ⟨h, hh, hs, h1, hd⟩ := hM n hn
    have hc : HasCompactSupport h := isCompact_Icc.of_isClosed_subset (isClosed_tsupport h) hs
    have hpos : tsupport h ⊆ Ioi 0 := hs.trans fun s hs => (exp_pos _).trans_le hs.1
    have hz : ∀ s, ¬0 < s → h s = 0 ∧ deriv h s = 0 := fun s hs0 => by
      have h0 : s ∉ tsupport h := fun h => hs0 (hpos h)
      exact ⟨image_eq_zero_of_notMem_tsupport h0,
        (notMem_tsupport_iff_eventuallyEq.1 h0).deriv_eq.trans (deriv_const s 0)⟩
    have hl : exp (-4) ≤ ∫ s, s ^ (p + 1) * exp (-2 * s) * h s ^ 2 := by
      have hi : Integrable fun s => s ^ (p + 1) * exp (-2 * s) * h s ^ 2 := by
        refine Continuous.integrable_of_hasCompactSupport ?_ ?_
        · exact ((continuous_id.rpow_const fun _ => Or.inr (by positivity)).mul (by fun_prop)).mul
            (hh.continuous.pow 2)
        · exact HasCompactSupport.mul_left (hc.comp_left (g := fun y => y ^ 2) (by simp))
      calc exp (-4) = ∫ s in Icc (1 : ℝ) 2, exp (-4) := by simp; norm_num
        _ ≤ ∫ s in Icc (1 : ℝ) 2, s ^ (p + 1) * exp (-2 * s) * h s ^ 2 := by
          refine setIntegral_mono_on (by simp) hi.integrableOn measurableSet_Icc fun s hs => ?_
          rw [h1 s hs, one_pow, mul_one]
          exact (exp_le_exp.2 (by linarith [hs.2])).trans
            (le_mul_of_one_le_left (exp_pos _).le (one_le_rpow hs.1 (by positivity)))
        _ ≤ _ := setIntegral_le_integral hi (ae_of_all _ fun s => by
          by_cases hs0 : 0 < s
          · simp only [Pi.zero_apply]; positivity
          · simp [(hz s hs0).1])
    have hn : ∀ s, 0 ≤ s ^ (p + 1) * (1 + s) ^ 2 * exp (-2 * s) * deriv h s ^ 2 := fun s => by
      by_cases hs0 : 0 < s
      · positivity
      · simp [(hz s hs0).2]
    have h0 : 0 ≤ ∫ s, s ^ (p + 1) * (1 + s) ^ 2 * exp (-2 * s) * deriv h s ^ 2 :=
      integral_nonneg hn
    have hr : ∫ s, s ^ (p + 1) * (1 + s) ^ 2 * exp (-2 * s) * deriv h s ^ 2 ≤
        M ^ 2 * K * 4 * n⁻¹ := by
      set a := exp (-2 * n)
      set b := exp (2 * n)
      have ha : 0 < a := exp_pos _
      have hb : 0 < b := exp_pos _
      have hab : a ≤ b := exp_le_exp.2 (by linarith)
      have hi : IntegrableOn (fun s => M ^ 2 * K * n⁻¹ ^ 2 * s⁻¹) (Icc a b) :=
        ((continuousOn_inv₀.mono fun s hs => (ha.trans_le hs.1).ne').const_mul _).integrableOn_Icc
      calc _ ≤ ∫ s, (Icc a b).indicator (fun s => M ^ 2 * K * n⁻¹ ^ 2 * s⁻¹) s := by
            refine integral_mono_of_nonneg (ae_of_all _ hn)
              ((integrable_indicator_iff measurableSet_Icc).2 hi) (ae_of_all _ fun s => ?_)
            by_cases hsI : s ∈ Icc a b
            · have hs0 : 0 < s := ha.trans_le hsI.1
              have hd2 : deriv h s ^ 2 ≤ (M / (n * s)) ^ 2 := sq_le_sq' (abs_le.1 (hd s hs0)).1
                (abs_le.1 (hd s hs0)).2
              rw [indicator_of_mem hsI]
              calc s ^ (p + 1) * (1 + s) ^ 2 * exp (-2 * s) * deriv h s ^ 2
                  ≤ s ^ (p + 1) * (1 + s) ^ 2 * exp (-2 * s) * (M / (n * s)) ^ 2 := by gcongr
                _ = M ^ 2 * (s ^ p * (1 + s) ^ 2 * exp (-2 * s)) * n⁻¹ ^ 2 * s⁻¹ := by
                  rw [rpow_add_one hs0.ne']
                  field_simp
                _ ≤ M ^ 2 * K * n⁻¹ ^ 2 * s⁻¹ := by gcongr; exact hK s hs0
            · rw [indicator_of_notMem hsI]
              have h0 : s ∉ tsupport h := fun h => hsI (hs h)
              simp [(notMem_tsupport_iff_eventuallyEq.1 h0).deriv_eq]
        _ = M ^ 2 * K * n⁻¹ ^ 2 * (4 * n) := by
            rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
              ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const_mul,
              integral_inv_of_pos ha hb, ← exp_sub, log_exp]
            ring
        _ = _ := by field_simp
    calc exp (-4) ≤ _ := hl
      _ ≤ C * _ := H h hh hc hpos
      _ ≤ |C| * _ := mul_le_mul_of_nonneg_right (le_abs_self C) h0
      _ ≤ |C| * (M ^ 2 * K * 4 * n⁻¹) := by gcongr
      _ = _ := by ring
  have hlim := tendsto_inv_atTop_zero.const_mul (|C| * (M ^ 2 * K * 4))
  rw [mul_zero] at hlim
  exact (exp_pos (-4)).not_ge (ge_of_tendsto hlim ((Filter.eventually_ge_atTop 1).mono key))

end FurtherTheorems.NahmPole
