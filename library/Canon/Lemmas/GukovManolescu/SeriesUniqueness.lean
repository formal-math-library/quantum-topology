import Canon.Lemmas.GukovManolescu.SeriesValue
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# A series is determined by its values near `q = 1`

Series in rational powers of `q` that converge in the unit disc and have the same values at
`q = e^h`, for `h < 0` near `0`, are equal: their values are equal at all `h < 0`, and the leading
term of a series can be read off as `h → -∞`.

## Main results

* `GukovManolescu.tendsto_exp_mul_evalExp`: the leading term.
* `GukovManolescu.eq_of_evalExp_eq`: the series are equal.
-/

open Filter Set
open scoped Topology

namespace GukovManolescu

/-- The leading term of a series at `q = e ^ (-x)`, `x → ∞`. -/
theorem tendsto_exp_mul_evalExp {f : HahnSeries ℚ ℚ} (hf : ConvergesInUnitDisc f) :
    Tendsto (fun x : ℝ => Real.exp (f.order * x) * evalExp f (-x)) atTop
      (𝓝 (f.coeff f.order)) := by
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun (x : ℝ) (e : ℚ) => (f.coeff e : ℝ) * Real.exp ((f.order - e) * x))
    (g := fun e : ℚ => if e = f.order then (f.coeff f.order : ℝ) else 0)
    (bound := fun e : ℚ => Real.exp f.order * (|(f.coeff e : ℝ)| * Real.exp ((e : ℝ) * (-1))))
    ((hf.summable_abs_mul_exp (by norm_num)).mul_left _) (fun e => ?_) ?_
  · rw [tsum_ite_eq] at h
    refine h.congr fun x => ?_
    rw [evalExp_eq_tsum_exp, ← tsum_mul_left]
    refine tsum_congr fun e => ?_
    rw [mul_left_comm, ← Real.exp_add]
    ring_nf
  · split_ifs with he
    · rw [he]
      simp
    · rcases lt_or_gt_of_ne he with he | he
      · rw [HahnSeries.coeff_eq_zero_of_lt_order he]
        simp
      · have h1 : ((f.order : ℝ) - e) < 0 := sub_neg.2 (by exact_mod_cast he)
        have h2 := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg h1)).const_mul
          (f.coeff e : ℝ)
        rw [mul_zero] at h2
        exact h2
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx e
    rcases lt_or_ge e f.order with he | he
    · rw [HahnSeries.coeff_eq_zero_of_lt_order he]
      simp
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp, mul_left_comm, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg _)
      have h1 : ((f.order : ℝ) - e) ≤ 0 := sub_nonpos.2 (by exact_mod_cast he)
      nlinarith

/-- **A series in `q` that converges in the unit disc is determined by its values near `q = 1`.** -/
theorem eq_of_evalExp_eq {f g : HahnSeries ℚ ℚ} (hf : ConvergesInUnitDisc f)
    (hg : ConvergesInUnitDisc g) (h : ∀ᶠ x in 𝓝[<] (0 : ℝ), evalExp f x = evalExp g x) :
    f = g := by
  have hfg : ConvergesInUnitDisc (f - g) := fun r hr => by
    refine ((hf r hr).sub (hg r hr)).congr fun e => ?_
    rw [HahnSeries.coeff_sub]
    push_cast
    ring
  have hval : ∀ x : ℝ, x < 0 → evalExp (f - g) x = evalExp f x - evalExp g x := fun x hx => by
    have hs : ∀ {k : HahnSeries ℚ ℚ}, ConvergesInUnitDisc k →
        Summable fun e : ℚ => (k.coeff e : ℝ) * Real.exp ((e : ℝ) * x) := fun hk => by
      refine (hk (Real.exp x) ⟨Real.exp_pos x, Real.exp_lt_one_iff.2 hx⟩).congr fun e => ?_
      rw [← Real.exp_mul, mul_comm x]
    rw [evalExp_eq_tsum_exp, evalExp_eq_tsum_exp, evalExp_eq_tsum_exp,
      ← (hs hf).tsum_sub (hs hg)]
    refine tsum_congr fun e => ?_
    rw [HahnSeries.coeff_sub]
    push_cast
    ring
  have hzero : ∀ x : ℝ, x < 0 → evalExp (f - g) x = 0 := by
    have hU : IsOpen {z : ℂ | z.re < 0} := isOpen_lt Complex.continuous_re continuous_const
    have h1 : AnalyticOnNhd ℂ (evalExp (f - g)) {z : ℂ | z.re < 0} :=
      hfg.differentiableOn_evalExp.analyticOnNhd hU
    obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > (0 : ℝ), ∀ x ∈ Ioo (-δ) 0, evalExp f x = evalExp g x := by
      obtain ⟨l, hl, hl'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 h
      exact ⟨-l, neg_pos.2 hl, fun x hx => hl' (by simpa using hx)⟩
    have hz₀ : ((-δ / 2 : ℝ) : ℂ) ∈ {z : ℂ | z.re < 0} := by
      show ((-δ / 2 : ℝ) : ℂ).re < 0
      rw [Complex.ofReal_re]
      linarith
    have hfreq : ∃ᶠ z in 𝓝[≠] ((-δ / 2 : ℝ) : ℂ), evalExp (f - g) z = 0 := by
      have ht : Tendsto (fun y : ℝ => (y : ℂ)) (𝓝[≠] (-δ / 2)) (𝓝[≠] ((-δ / 2 : ℝ) : ℂ)) :=
        tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto _).mono_left
          nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun y hy h =>
            hy (Complex.ofReal_injective h)⟩
      refine ht.frequently (Eventually.frequently ?_)
      have hmem : Ioo (-δ) 0 ∈ 𝓝 (-δ / 2) := Ioo_mem_nhds (by linarith) (by linarith)
      filter_upwards [nhdsWithin_le_nhds hmem] with y hy
      rw [← ofReal_evalExp, hval y hy.2, hδ' y hy, sub_self, Complex.ofReal_zero]
    intro x hx
    have h3 := h1.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_halfSpace_re_lt 0).isPreconnected hz₀ hfreq
      (show ((x : ℝ) : ℂ) ∈ {z : ℂ | z.re < 0} by simpa using hx)
    rw [← ofReal_evalExp, Pi.zero_apply] at h3
    exact_mod_cast h3
  have hlim := tendsto_exp_mul_evalExp hfg
  have h0 : ((f - g).coeff (f - g).order : ℝ) = 0 := by
    refine tendsto_nhds_unique (hlim.congr' ?_) tendsto_const_nhds
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [hzero (-x) (by linarith), mul_zero]
  exact sub_eq_zero.1 (HahnSeries.coeff_order_eq_zero.1 (by exact_mod_cast h0))

end GukovManolescu
