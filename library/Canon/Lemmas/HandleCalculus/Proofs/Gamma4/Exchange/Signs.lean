/-
Two functions with the same regular zeros on a connected open set have the same signs up to one
sign.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Refine.Extremum

/-!
# Signs of functions with the same regular zeros

On a preconnected open set two functions of space with the same zeros, all regular for both, are
negative at the same points, or one is negative where the other is positive. Their differentials
at zeros are then proportional with that sign.

## Main results

* `HandleCalculus.Gamma4.exists_sign_of_zeros`
-/

noncomputable section

open Set Filter Function Metric
open scoped ContDiff Topology

namespace HandleCalculus.Gamma4

variable {f g : ℂ × ℝ → ℝ}

/-- A linear form may be probed in a direction in which another does not vanish either. -/
theorem exists_apply_ne_zero {S T : (ℂ × ℝ) →L[ℝ] ℝ} (hS : S ≠ 0) (hT : T ≠ 0) :
    ∃ N, S N ≠ 0 ∧ T N ≠ 0 := by
  obtain ⟨a, ha⟩ : ∃ a, S a ≠ 0 := not_forall.1 fun h => hS (ContinuousLinearMap.ext h)
  obtain ⟨b, hb⟩ : ∃ b, T b ≠ 0 := not_forall.1 fun h => hT (ContinuousLinearMap.ext h)
  by_cases hTa : T a = 0
  · by_cases hSb : S b = 0
    · exact ⟨a + b, by simpa [hSb] using ha, by simpa [hTa] using hb⟩
    · exact ⟨b, hSb, hb⟩
  · exact ⟨a, ha, hTa⟩

/-- Near a common regular zero the signs agree up to one sign. -/
theorem eventually_sign_of_zero (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {x : ℂ × ℝ}
    (hfx : f x = 0) (hgx : g x = 0) (hdf : fderiv ℝ f x ≠ 0) (hdg : fderiv ℝ g x ≠ 0)
    (hz : ∀ᶠ p in 𝓝 x, (f p = 0 ↔ g p = 0)) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ᶠ p in 𝓝 x, (g p < 0 ↔ ε * f p < 0) := by
  obtain ⟨N, hfN, hgN⟩ := exists_apply_ne_zero hdf hdg
  set s : ℝ := if 0 < fderiv ℝ f x N then 1 else -1
  set t : ℝ := if 0 < fderiv ℝ g x N then 1 else -1
  have hs : (s = 1 ∨ s = -1) ∧ 0 < s * fderiv ℝ f x N := by
    by_cases h : 0 < fderiv ℝ f x N
    · simp [s, h]
    · simp only [s, if_neg h, true_and, or_true]
      linarith [lt_of_le_of_ne (not_lt.1 h) hfN]
  have ht : (t = 1 ∨ t = -1) ∧ 0 < t * fderiv ℝ g x N := by
    by_cases h : 0 < fderiv ℝ g x N
    · simp [t, h]
    · simp only [t, if_neg h, true_and, or_true]
      linarith [lt_of_le_of_ne (not_lt.1 h) hgN]
  have hdiff : ∀ {k : ℂ × ℝ → ℝ}, ContDiff ℝ ∞ k → ∀ q (a : ℝ),
      HasDerivAt (fun a : ℝ => k (q + a • N)) (fderiv ℝ k (q + a • N) N) a := fun hk q a =>
    (hk.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt a
      (by simpa using ((hasDerivAt_id a).smul_const N).const_add q)
  -- a ball in which both rise along `N` and whose segments stay among common zeros
  have hev : ∀ᶠ p in 𝓝 x, 0 < s * fderiv ℝ f p N ∧ 0 < t * fderiv ℝ g p N ∧
      (f p = 0 ↔ g p = 0) :=
    (((continuous_const.mul ((hf.continuous_fderiv (by simp)).clm_apply
        continuous_const)).tendsto x).eventually_const_lt hs.2).and
      ((((continuous_const.mul ((hg.continuous_fderiv (by simp)).clm_apply
        continuous_const)).tendsto x).eventually_const_lt ht.2).and hz)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  obtain ⟨δ, hδ, hδr⟩ : ∃ δ > 0, δ * ‖N‖ < r / 2 := by
    refine ⟨r / (2 * (‖N‖ + 1)), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith [norm_nonneg N]
  have hseg : ∀ q ∈ ball x (r / 2), ∀ a ∈ Icc (-δ) δ, q + a • N ∈ ball x r := fun q hq a ha => by
    rw [mem_ball_iff_norm] at hq ⊢
    have h1 : ‖a • N‖ ≤ δ * ‖N‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (abs_le.2 ha) (norm_nonneg N)
    calc ‖q + a • N - x‖ = ‖(q - x) + a • N‖ := by rw [sub_add_eq_add_sub]
      _ ≤ ‖q - x‖ + ‖a • N‖ := norm_add_le _ _
      _ < r := by linarith
  have hmono : ∀ {k : ℂ × ℝ → ℝ} (c : ℝ), ContDiff ℝ ∞ k →
      (∀ p ∈ ball x r, 0 < c * fderiv ℝ k p N) → ∀ q ∈ ball x (r / 2),
        StrictMonoOn (fun a : ℝ => c * k (q + a • N)) (Icc (-δ) δ) := fun c hk hpos q hq =>
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (continuous_const.mul (hk.continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const)))).continuousOn fun a ha => by
      rw [((hdiff hk q a).const_mul c).deriv]
      exact hpos _ (hseg q hq a (interior_subset ha))
  have hfm := hmono s hf fun p hp => (hball p hp).1
  have hgm := hmono t hg fun p hp => (hball p hp).2.1
  have h0 : x ∈ ball x (r / 2) := mem_ball_self (half_pos hr)
  have hδδ : (-δ : ℝ) < δ := by linarith
  have hend : ∀ {k : ℂ × ℝ → ℝ} (c : ℝ), ContDiff ℝ ∞ k → k x = 0 →
      StrictMonoOn (fun a : ℝ => c * k (x + a • N)) (Icc (-δ) δ) →
        ∀ᶠ q in 𝓝 x, c * k (q + (-δ) • N) < 0 ∧ 0 < c * k (q + δ • N) := by
    intro k c hk hkx hm
    have hz0 : (0 : ℝ) = c * k (x + (0 : ℝ) • N) := by simp [hkx]
    have hc : ∀ a : ℝ, Tendsto (fun q => c * k (q + a • N)) (𝓝 x) (𝓝 (c * k (x + a • N))) :=
      fun a => (continuous_const.mul
        (hk.continuous.comp (continuous_id.add continuous_const))).tendsto x
    refine (((hc _).eventually_lt_const ?_).and ((hc δ).eventually_const_lt ?_))
    · rw [hz0]
      exact hm ⟨le_rfl, hδδ.le⟩ ⟨by linarith, hδ.le⟩ (by linarith)
    · rw [hz0]
      exact hm ⟨by linarith, hδ.le⟩ ⟨hδδ.le, le_rfl⟩ hδ
  refine ⟨s * t, ?_, ?_⟩
  · rcases hs.1 with h | h <;> rcases ht.1 with h' | h' <;> simp [h, h']
  filter_upwards [ball_mem_nhds x (half_pos hr), hend s hf hfx (hfm x h0),
    hend t hg hgx (hgm x h0)] with q hq hfe hge
  -- the zero on the segment is common
  obtain ⟨a, ha, ha0⟩ : ∃ a ∈ Icc (-δ) δ, s * f (q + a • N) = 0 :=
    intermediate_value_Icc hδδ.le (continuous_const.mul (hf.continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const)))).continuousOn
      ⟨hfe.1.le, hfe.2.le⟩
  have hga : t * g (q + a • N) = 0 := by
    have hs0 : s ≠ 0 := left_ne_zero_of_mul hs.2.ne'
    rw [(hball _ (hseg q hq a ha)).2.2.1 ((mul_eq_zero.1 ha0).resolve_left hs0), mul_zero]
  have hm0 : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ.le⟩
  have key : s * f q < 0 ↔ t * g q < 0 := by
    have h1 : s * f q < 0 ↔ 0 < a := by
      have := (hfm q hq).lt_iff_lt hm0 ha
      rwa [ha0, zero_smul, add_zero] at this
    have h2 : t * g q < 0 ↔ 0 < a := by
      have := (hgm q hq).lt_iff_lt hm0 ha
      rwa [hga, zero_smul, add_zero] at this
    rw [h1, h2]
  have hzq := (hball q (ball_subset_ball (half_le_self hr.le) hq)).2.2
  rcases lt_trichotomy (f q) 0 with h | h | h <;> rcases lt_trichotomy (g q) 0 with h' | h' | h'
  all_goals first
    | exact absurd (hzq.1 h) h'.ne
    | exact absurd (hzq.1 h) h'.ne'
    | exact absurd (hzq.2 h') h.ne
    | exact absurd (hzq.2 h') h.ne'
    | (simp [h, h']; done)
    | (rcases hs.1 with e | e <;> rcases ht.1 with e' | e' <;> rw [e, e'] at key ⊢ <;>
        constructor <;> intro <;> first
          | linarith
          | linarith [key.1 (by linarith)]
          | linarith [key.2 (by linarith)])

/-- **Common regular zeros give common signs.** -/
theorem exists_sign_of_zeros (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {W : Set (ℂ × ℝ)}
    (hWo : IsOpen W) (hW : IsPreconnected W) (hz : ∀ p ∈ W, (f p = 0 ↔ g p = 0))
    (hdf : ∀ p ∈ W, f p = 0 → fderiv ℝ f p ≠ 0) (hdg : ∀ p ∈ W, f p = 0 → fderiv ℝ g p ≠ 0) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ (∀ p ∈ W, (g p < 0 ↔ ε * f p < 0)) ∧
      (∀ p ∈ W, (g p ≤ 0 ↔ ε * f p ≤ 0)) ∧
      ∀ p ∈ W, f p = 0 → ∃ l : ℝ, 0 < ε * l ∧ fderiv ℝ g p = l • fderiv ℝ f p := by
  let O : ℝ → Set (ℂ × ℝ) := fun e => {x | ∀ᶠ p in 𝓝 x, (g p < 0 ↔ e * f p < 0)}
  have hO : ∀ e, IsOpen (O e) := fun e => isOpen_setOfPred_eventually_nhds
  have hcov : W ⊆ O 1 ∪ O (-1) := fun x hx => by
    by_cases h : f x = 0
    · obtain ⟨e, rfl | rfl, he⟩ := eventually_sign_of_zero hf hg h ((hz x hx).1 h) (hdf x hx h)
        (hdg x hx h) (eventually_of_mem (hWo.mem_nhds hx) hz)
      exacts [.inl he, .inr he]
    · have hg0 : g x ≠ 0 := fun e => h ((hz x hx).2 e)
      have key : ∀ {a b : ℝ}, 0 < a * f x → 0 < b * g x →
          ∀ᶠ p in 𝓝 x, 0 < a * f p ∧ 0 < b * g p := fun ha hb =>
        ((continuous_const.mul hf.continuous).tendsto x |>.eventually_const_lt ha).and
          ((continuous_const.mul hg.continuous).tendsto x |>.eventually_const_lt hb)
      rcases Ne.lt_or_gt h with h1 | h1 <;> rcases Ne.lt_or_gt hg0 with h2 | h2
      · refine .inl ((key (a := -1) (b := -1) (by linarith) (by linarith)).mono fun p hp => ?_)
        constructor <;> intro <;> linarith [hp.1, hp.2]
      · refine .inr ((key (a := -1) (b := 1) (by linarith) (by linarith)).mono fun p hp => ?_)
        constructor <;> intro <;> linarith [hp.1, hp.2]
      · refine .inr ((key (a := 1) (b := -1) (by linarith) (by linarith)).mono fun p hp => ?_)
        constructor <;> intro <;> linarith [hp.1, hp.2]
      · refine .inl ((key (a := 1) (b := 1) (by linarith) (by linarith)).mono fun p hp => ?_)
        constructor <;> intro <;> linarith [hp.1, hp.2]
  have hdisj : W ∩ (O 1 ∩ O (-1)) = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨hxW, h1, h2⟩ := hx
    have h12 : ∀ᶠ p in 𝓝 x, f p = 0 := (h1.and h2).mono fun p hp => by
      rcases lt_trichotomy (f p) 0 with h | h | h
      · linarith [hp.2.1 (hp.1.2 (by linarith))]
      · exact h
      · linarith [hp.1.1 (hp.2.2 (by linarith))]
    have hd0 : fderiv ℝ f x = 0 := by
      rw [(show f =ᶠ[𝓝 x] fun _ => (0 : ℝ) from h12).fderiv_eq]
      simp
    exact hdf x hxW h12.self_of_nhds hd0
  obtain ⟨ε, hε, hsub⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ W ⊆ O ε := by
    rcases isPreconnected_iff_subset_of_disjoint.1 hW _ _ (hO 1) (hO (-1)) hcov hdisj with h | h
    exacts [⟨1, .inl rfl, h⟩, ⟨-1, .inr rfl, h⟩]
  have hlt : ∀ p ∈ W, (g p < 0 ↔ ε * f p < 0) := fun p hp => (hsub hp).self_of_nhds
  have hε0 : ε ≠ 0 := by rcases hε with e | e <;> norm_num [e]
  refine ⟨ε, hε, hlt, fun p hp => ?_, fun p hp h => ?_⟩
  · rw [le_iff_lt_or_eq, le_iff_lt_or_eq, hlt p hp, mul_eq_zero, ← hz p hp]
    simp [hε0]
  · have hd : DifferentiableAt ℝ f p := hf.differentiable (by simp) p
    obtain ⟨l, hl, e⟩ := exists_pos_ratio (F := fun q => ε * f q) (G := g) (x := p)
      (hd.const_mul ε) (hg.differentiable (by simp) p) (by simp [h]) ((hz p hp).1 h)
      (by rw [fderiv_const_mul hd]; exact smul_ne_zero hε0 (hdf p hp h)) (hdg p hp h)
      ((hsub hp).mono fun q hq hq' => (hq.2 hq').le)
    refine ⟨l * ε, ?_, ?_⟩
    · rcases hε with e | e <;> simp [e, hl]
    · rw [e, fderiv_const_mul hd, smul_smul]

end HandleCalculus.Gamma4

end
