/-
A change of depth that makes room for a lens.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A change of depth

The depths from `0` on are moved onto those from a small height on, without a change from a given
depth on.

## Main definitions

* `FurtherTheory.FRSGluing.lensDepth d c h`: the change of depth.

## Main results

* `FurtherTheory.FRSGluing.exists_lensDepth`: for small `c` it is strictly increasing.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace FurtherTheory.FRSGluing

/-- The depths moved by `c * h` near `0` and not at all from the depth `d` on. -/
def lensDepth (d c h t : ℝ) : ℝ :=
  t + c * h * (1 - Real.smoothTransition (t / d))

variable {d c h t : ℝ}

theorem lensDepth_of_nonpos (hd : 0 < d) (ht : t ≤ 0) : lensDepth d c h t = t + c * h := by
  rw [lensDepth, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht hd.le),
    sub_zero, mul_one]

theorem lensDepth_zero (d c h : ℝ) : lensDepth d c h 0 = c * h := by
  simp [lensDepth]

theorem lensDepth_of_ge (hd : 0 < d) (ht : d ≤ t) : lensDepth d c h t = t := by
  rw [lensDepth, Real.smoothTransition.one_of_one_le ((one_le_div hd).2 ht), sub_self, mul_zero,
    add_zero]

theorem lensDepth_height_zero (d c t : ℝ) : lensDepth d c 0 t = t := by
  simp [lensDepth]

theorem contDiff_lensDepth (d c : ℝ) : ContDiff ℝ ∞ fun p : ℝ × ℝ => lensDepth d c p.1 p.2 :=
  contDiff_snd.add ((contDiff_const.mul contDiff_fst).mul (contDiff_const.sub
    (Real.smoothTransition.contDiff.comp (contDiff_snd.div_const d))))

theorem continuous_lensDepth (d c : ℝ) : Continuous fun p : ℝ × ℝ => lensDepth d c p.1 p.2 :=
  (contDiff_lensDepth d c).continuous

/-- Every depth from the height on is reached. -/
theorem exists_lensDepth_eq (hd : 0 < d) {τ : ℝ} (hc : 0 ≤ c * h) (hτ : c * h ≤ τ) :
    ∃ t, 0 ≤ t ∧ lensDepth d c h t = τ := by
  have h0 : 0 ≤ max d τ := hd.le.trans (le_max_left _ _)
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc h0
    ((continuous_lensDepth d c).comp (continuous_const.prodMk continuous_id)).continuousOn
    (show τ ∈ Icc (lensDepth d c h 0) (lensDepth d c h (max d τ)) by
      rw [lensDepth_zero, lensDepth_of_ge hd (le_max_left _ _)]
      exact ⟨hτ, le_max_right _ _⟩)
  exact ⟨t, ht.1, e⟩

/-- The transition function is Lipschitz. -/
theorem exists_lipschitzWith_smoothTransition : ∃ L, LipschitzWith L Real.smoothTransition := by
  have hd : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff (n := 1)
  have hs : HasCompactSupport (deriv Real.smoothTransition) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1))
      fun x hx => ?_
    by_contra h
    refine hx ?_
    rcases lt_or_ge x 0 with h0 | h0
    · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds h0] with y hy
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
      rw [this.deriv_eq, deriv_const]
    · have h1 : 1 < x := not_le.1 fun h1 => h ⟨h0, h1⟩
      have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds h1] with y hy
        exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
      rw [this.deriv_eq, deriv_const]
  obtain ⟨L, hL⟩ := hs.exists_bound_of_continuous (hd.continuous_deriv le_rfl)
  refine ⟨L.toNNReal, lipschitzWith_of_nnnorm_deriv_le (hd.differentiable one_ne_zero) fun x => ?_⟩
  exact NNReal.coe_le_coe.1 ((hL x).trans (Real.le_coe_toNNReal L))

/-- **For small heights the change of depth is strictly increasing.** -/
theorem exists_lensDepth (hd : 0 < d) : ∃ c₀ > (0 : ℝ), ∀ c, 0 ≤ c → c < c₀ → ∀ h ∈ Icc (0 : ℝ) 1,
    StrictMono (lensDepth d c h) ∧ ∀ t, ∃ a > (0 : ℝ), HasDerivAt (lensDepth d c h) a t := by
  obtain ⟨L, hL⟩ := exists_lipschitzWith_smoothTransition
  refine ⟨d / (L + 1), by positivity, fun c hc hc₀ h hh => ?_⟩
  have hL1 : (0 : ℝ) < L + 1 := by positivity
  have key : c * h * L / d < 1 := by
    rw [div_lt_one hd]
    have h1 : c * (L + 1) < d := (lt_div_iff₀ hL1).1 hc₀
    have h2 : c * L * h ≤ c * L * 1 :=
      mul_le_mul_of_nonneg_left hh.2 (mul_nonneg hc (NNReal.coe_nonneg L))
    linarith
  have hstep : ∀ s t, s ≤ t → (1 - c * h * L / d) * (t - s) ≤
      lensDepth d c h t - lensDepth d c h s := fun s t hst => by
    have h1 := hL.dist_le_mul (t / d) (s / d)
    rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hd,
      abs_of_nonneg (sub_nonneg.2 hst)] at h1
    have h2 := (le_abs_self _).trans h1
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hc hh.1)
    have h4 : c * h * (L * ((t - s) / d)) = c * h * L / d * (t - s) := by ring
    rw [h4] at h3
    simp only [lensDepth]
    linarith
  refine ⟨fun s t hst => ?_, fun t => ?_⟩
  · have h1 := hstep s t hst.le
    have h2 : 0 < (1 - c * h * L / d) * (t - s) := mul_pos (by linarith) (sub_pos.2 hst)
    linarith
  · have hdiff : DifferentiableAt ℝ (lensDepth d c h) t :=
      ((contDiff_lensDepth d c).comp (contDiff_const.prodMk contDiff_id)).differentiable
        (by simp : (∞ : WithTop ℕ∞) ≠ 0) t
    refine ⟨deriv (lensDepth d c h) t, lt_of_lt_of_le (sub_pos.2 key) ?_, hdiff.hasDerivAt⟩
    refine ge_of_tendsto (hdiff.hasDerivAt.tendsto_slope.mono_left
      (nhdsWithin_mono t (s := Ioi t) fun s hs => (show t < s from hs).ne')) ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 hs)]
    exact hstep t s hs.le

end FurtherTheory.FRSGluing

end
