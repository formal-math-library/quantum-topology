/-
The Gauss double integral of a horizontal segment with a string of a string link, for stretched
heights.
-/
import Canon.Lemmas.Analysis.GaussLinking.StretchHorizontal
import Canon.Lemmas.Kontsevich.PushOff.EdgePairing

/-!
# Horizontal segments beside a string

A push-off of a string is closed up by two horizontal segments and a translate of the push-off. The
segments contribute nothing to the Gauss double integral with the string when the heights are
stretched.

## Main definitions

* `Kontsevich.PushOff.segment`: a horizontal segment.

## Main results

* `Kontsevich.PushOff.tendsto_arcPairing_segment`: the Gauss double integral of a horizontal segment
  with a string.
-/

noncomputable section

namespace Kontsevich.PushOff

open Milnor Milnor.StringPicture Set Filter Topology MeasureTheory

variable {m : ℕ} {M : StringPicture m} {T : TangleB m 0} {a b : Fin M.c → ℝ}

/-- The horizontal segment of length `d` in the direction of the second coordinate from the point
over `x` at the height `h₀`. -/
def segment (x : ℂ) (d h₀ s : ℝ) : ℝ × ℝ × ℝ :=
  (x.re, x.im + d * s, h₀)

/-- **A horizontal segment and a string.** The Gauss double integral tends to zero when the heights
are stretched, if the string meets the plane of the segment only in the line of the segment. -/
theorem tendsto_arcPairing_segment (hP : M.PresentsBy T a b) (hmono : Monotone M.strand)
    (hsurj : Function.Surjective M.strand) (i : Fin m) {ξ : ℝ → ℂ} (hξ : ContDiff ℝ 1 ξ) {x : ℂ}
    {d h₀ : ℝ} (hre : ∀ v ∈ Icc (0 : ℝ) 1, T.arcHeight i v = h₀ → (ξ v).re = x.re)
    (hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, T.arcHeight i v = h₀ →
      (ξ v).im ≠ x.im + d * s) :
    Tendsto (fun S => GaussLinking.arcPairing (segment x d (S * h₀)) (stringCurve T i ξ S)) atTop
      (𝓝 0) := by
  set y : ℝ → ℂ := fun s => x + d * s * Complex.I with hy
  have hyre : ∀ s, (y s).re = x.re := fun s => by simp [hy]
  have hyim : ∀ s, (y s).im = x.im + d * s := fun s => by simp [hy]
  have hyc : Continuous y := by fun_prop
  have hseg : ∀ S s, segment x d (S * h₀) s = ((y s).re, (y s).im, S * h₀) := fun S s => by
    rw [hyre, hyim, segment]
  have hhc : Continuous (T.arcHeight i) := (TangleB.contDiff_arcHeight T i).continuous
  have hK2 : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  -- the points of the segment keep a distance from the string
  obtain ⟨c, hc, hsep⟩ : ∃ c > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      c ^ 2 ≤ Complex.normSq (y s - ξ v) + (h₀ - T.arcHeight i v) ^ 2 := by
    have h1 : Continuous fun q : ℝ × ℝ =>
        Complex.normSq (y q.1 - ξ q.2) + (h₀ - T.arcHeight i q.2) ^ 2 :=
      (Complex.continuous_normSq.comp ((hyc.comp continuous_fst).sub
        (hξ.continuous.comp continuous_snd))).add
        ((continuous_const.sub (hhc.comp continuous_snd)).pow 2)
    obtain ⟨r, hr, h⟩ := hK2.exists_forall_le' h1.continuousOn (a := 0) fun q hq => by
      rcases eq_or_ne (T.arcHeight i q.2) h₀ with h | h
      · have h2 : y q.1 - ξ q.2 ≠ 0 := fun h3 => hne q.1 hq.1 q.2 hq.2 h (by
          rw [← hyim, sub_eq_zero.1 h3])
        have := Complex.normSq_pos.2 h2
        positivity
      · have h2 := Complex.normSq_nonneg (y q.1 - ξ q.2)
        have h3 : 0 < (h₀ - T.arcHeight i q.2) ^ 2 := by
          have := sub_ne_zero.2 h.symm
          positivity
        linarith
    refine ⟨√r, Real.sqrt_pos.2 hr, fun s hs v hv => ?_⟩
    rw [Real.sq_sqrt hr.le]
    exact h (s, v) ⟨hs, hv⟩
  obtain ⟨B, hB⟩ : ∃ B, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ‖y q.1 - ξ q.2‖ ≤ B :=
    hK2.exists_bound_of_continuousOn
      ((hyc.comp continuous_fst).sub (hξ.continuous.comp continuous_snd)).continuousOn
  have hdisj : ∀ S : ℝ, 1 ≤ S → ∀ s ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      segment x d (S * h₀) s ≠ stringCurve T i ξ S v := fun S hS s hs v hv h => by
    have h2 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) h
    have h3 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h
    exact hne s hs v hv (mul_left_cancel₀ (one_pos.trans_le hS).ne' h3).symm h2.symm
  set w : ℂ := d * Complex.I with hw
  have hd : ∀ S s, deriv (segment x d (S * h₀)) s = (w.re, w.im, 0) := fun S s => by
    have h1 : HasDerivAt (segment x d (S * h₀)) (0, d * 1, 0) s :=
      (hasDerivAt_const s _).prodMk ((((hasDerivAt_id s).const_mul d).const_add _).prodMk
        (hasDerivAt_const s _))
    rw [h1.deriv, hw]
    simp
  have hsum : ∀ S : ℝ, 1 ≤ S → ∀ s ∈ Icc (0 : ℝ) 1, ∫ v in (0 : ℝ)..1,
      GaussLinking.gaussIntegrand (deriv (segment x d (S * h₀)) s) (deriv (stringCurve T i ξ S) v)
        (segment x d (S * h₀) s - stringCurve T i ξ S v) =
      ∑ f with M.strand f = i, edgeSign M f * ∫ v in Icc (M.lo f) (M.hi f),
        GaussLinking.gaussIntegrand (w.re, w.im, 0)
          ((edgeSlope M T a b ξ f v).re, (edgeSlope M T a b ξ f v).im, S)
          ((y s - ξ (edgeClamp M T a b f v)).re, (y s - ξ (edgeClamp M T a b f v)).im,
            S * (h₀ - v)) := fun S hS s hs => by
    have h1 := hdisj S hS s hs
    rw [hseg] at h1
    rw [hd, hseg, integral_gaussIntegrand_stringCurve hP hmono hsurj i hξ _ _ h1]
  have hsepf : ∀ f, M.strand f = i → ∀ s ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (M.lo f) (M.hi f),
      c ^ 2 ≤ Complex.normSq (y s - ξ (edgeClamp M T a b f v)) + (h₀ - v) ^ 2 :=
    fun f hf s hs v hv => by
      have h1 := hsep s hs _ (edgeClamp_mem hP f v)
      have h2 := arcHeight_edgeClamp hP hv
      rw [hf] at h2
      rwa [h2] at h1
  have hξf : ∀ f, ContinuousOn (fun v => ξ (edgeClamp M T a b f v)) (Icc (M.lo f) (M.hi f)) :=
    fun f => (hξ.continuous.comp (continuous_edgeClamp hP f)).continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (0, 0) (by simp))
  unfold GaussLinking.arcPairing
  have h0 : 𝓝 (0 : ℝ) = 𝓝 (∫ s in (0 : ℝ)..1, (0 : ℝ)) := by simp
  rw [h0]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (fun _ => ∑ f with M.strand f = i, |edgeSign M f| *
      (‖w‖ * B * (∫ y : ℝ, 2 / c * (c ^ 2 + y ^ 2)⁻¹) +
        ∫ v in Icc (M.lo f) (M.hi f), ‖w‖ * ‖edgeSlope M T a b ξ f v‖ * (c ^ 2)⁻¹))
    ?_ ?_ intervalIntegrable_const (ae_of_all _ fun s hs => ?_)
  · filter_upwards [eventually_ge_atTop 1] with S hS
    have h1 : Continuous (segment x d (S * h₀)) := by
      rw [funext (hseg S)]
      fun_prop
    have h2 : Continuous (deriv (segment x d (S * h₀))) := by
      rw [funext (hd S)]
      exact continuous_const
    rw [uIoc_of_le zero_le_one]
    exact ((GaussLinking.continuousOn_integral_gaussIntegrand (contDiff_stringCurve T i hξ S) h1 h2
      (hdisj S hS)).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [eventually_ge_atTop 1] with S hS
    refine ae_of_all _ fun s hs => ?_
    rw [uIoc_of_le zero_le_one] at hs
    rw [hsum S hS s (Ioc_subset_Icc_self hs)]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun f hf => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact GaussLinking.abs_integral_horizontal_le (hξf f) (integrableOn_edgeSlope hP hξ f) hc hS hB0
      (fun v _ => hB (s, _) ⟨Ioc_subset_Icc_self hs, edgeClamp_mem hP f v⟩)
      (hsepf f (Finset.mem_filter.1 hf).2 s (Ioc_subset_Icc_self hs))
  · rw [uIoc_of_le zero_le_one] at hs
    have hs' := Ioc_subset_Icc_self hs
    have h1 : Tendsto (fun S : ℝ => ∑ f with M.strand f = i, edgeSign M f *
        ∫ v in Icc (M.lo f) (M.hi f), GaussLinking.gaussIntegrand (w.re, w.im, 0)
          ((edgeSlope M T a b ξ f v).re, (edgeSlope M T a b ξ f v).im, S)
          ((y s - ξ (edgeClamp M T a b f v)).re, (y s - ξ (edgeClamp M T a b f v)).im,
            S * (h₀ - v))) atTop (𝓝 (∑ f with M.strand f = i, edgeSign M f * 0)) := by
      refine tendsto_finsetSum _ fun f hf => (GaussLinking.tendsto_integral_horizontal (hξf f)
        (integrableOn_edgeSlope hP hξ f) hc (hsepf f (Finset.mem_filter.1 hf).2 s hs')
        fun hv => ?_).const_mul _
      have h2 := arcHeight_edgeClamp hP hv
      rw [(Finset.mem_filter.1 hf).2] at h2
      have h3 := hre _ (edgeClamp_mem hP f h₀) h2
      simp [hw, hyre, h3]
    simp only [mul_zero, Finset.sum_const_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with S hS
    exact (hsum S hS s hs').symm

end Kontsevich.PushOff

end
