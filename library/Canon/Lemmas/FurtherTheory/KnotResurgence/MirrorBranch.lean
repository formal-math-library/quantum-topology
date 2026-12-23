/-
Lateral sums of the series with a branch point at `1`.
-/
import Canon.Lemmas.KnotResurgence.HalfPlaneSums

/-!
# The branch point at `1`

The series with Borel transform `log (1 - ζ)` continues along every path missing `1`, and at the
points of the rays with arguments in `[0, π)` its lateral sums differ only on the positive axis,
by `-2πi exp (-1/τ)`.
-/

noncomputable section

open Complex Filter Set

open scoped Real Topology

namespace StatementNotions.MirrorBranch

open PowerSeries PowerSeries.LogLaplace

/-- Borel sums equal to `s` in the directions of a filter give the lateral limit `s`. -/
theorem hasLateralLimit_of_sums {f : PowerSeries ℂ} {τ s : ℂ} {l : Filter ℝ} [l.NeBot]
    (h : ∀ᶠ α in l, HasBorelSumAlong f τ α s) : HasLateralLimit f τ l s := by
  refine ⟨(h.mono fun α hα => ⟨s, hα⟩).frequently, fun ε hε => ?_⟩
  filter_upwards [h] with α hα s' hs'
  rwa [sum_unique hs' hα, sub_self, norm_zero]

/-- Sums of the logarithm at `-τ` give the lateral limit of the reflected series at `τ`. -/
theorem lateralLimit_rescale_neg {τ s : ℂ} {l : Filter ℝ} [l.NeBot]
    (h : ∀ᶠ α in l, HasBorelSumAlong logSeries (-τ) α s) :
    HasLateralLimit (rescale (-1) logSeries) τ l s :=
  hasLateralLimit_of_sums (h.mono fun _ hα => sum_rescale_neg rfl hα)

/-- The transform `log (1 - ζ)` continues along every path that misses `1`. -/
theorem continuesOutside_rescale_neg {Ω : Set ℂ} (hΩ : (1 : ℂ) ∈ Ω) :
    (rescale (-1) logSeries).ContinuesOutside Ω := by
  have hg : ∀ {g : ℂ → ℂ}, HasFPowerSeriesAt g (borelSeries logSeries) 0 →
      HasFPowerSeriesAt (fun z => g (-z)) (borelSeries (rescale (-1) logSeries)) 0 := by
    intro g hg
    refine hasFPowerSeriesAt_iff_hasSum.mpr ?_
    filter_upwards [(continuous_neg.tendsto' (0 : ℂ) 0 neg_zero).eventually
      (hasFPowerSeriesAt_iff_hasSum.mp hg)] with z hz
    refine hz.congr_fun fun n => ?_
    rw [coeff_rescale, neg_pow z]
    ring
  refine ⟨(hg hasFPowerSeriesAt_logSeries).radius_pos, fun γ h0 hγ => ?_⟩
  obtain ⟨g, hg0, hga, hgc⟩ := continuesAlong_logSeries (γ := ⟨fun t => -γ t, by fun_prop⟩)
    (by simp [h0]) fun t hc => by
      rcases eq_or_ne t 0 with rfl | ht
      · simp [h0] at hc
      · refine hγ t ht ?_
        have : γ t = 1 := by simp at hc; linear_combination -hc
        rwa [this]
  refine ⟨fun t z => g t (-z), ?_, fun t => ?_, fun t => ?_⟩
  · rw [h0]
    simp only [ContinuousMap.coe_mk, h0, neg_zero] at hg0
    exact hg hg0
  · exact (hga t).comp (f := fun z => -z) analyticAt_id.neg
  · filter_upwards [hgc t] with s hs
    exact hs.comp_tendsto (continuous_neg.tendsto _)

/-- The series `X` has the lateral limit `τ`. -/
theorem lateralLimit_X (τ : ℂ) {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝 0) :
    HasLateralLimit (PowerSeries.X : PowerSeries ℂ) τ l τ :=
  hasLateralLimit_of_sums ((((Real.continuous_cos.tendsto 0).eventually
    (lt_mem_nhds (show (0 : ℝ) < Real.cos 0 by simp))).filter_mono hl).mono fun _ hα =>
      Resurgence.HalfPlaneSums.sum_X τ hα)

/-- On the rays of argument in `[0, π)` the lateral sums of the reflected logarithm differ by
`-2πi exp (-1/τ)` on the positive axis and not elsewhere. -/
theorem exists_lateralLimits {t θ : ℝ} (ht : 0 < t) (hθ : θ ∈ Ico (0 : ℝ) π) :
    ∃ a b, HasLateralLimit (rescale (-1) logSeries) ((t : ℂ) * Circle.exp θ) (𝓝[>] 0) a ∧
      HasLateralLimit (rescale (-1) logSeries) ((t : ℂ) * Circle.exp θ) (𝓝[<] 0) b ∧
      a - b =
        if θ = 0 then -(2 * π * I) * cexp (-1 / ((t : ℂ) * Circle.exp θ)) else 0 := by
  set τ := (t : ℂ) * Circle.exp θ with hτ
  split_ifs with h
  · obtain ⟨a, b, ha, hb, hab⟩ := exists_lateralBorelSums ht
    have e : -τ = (-t : ℂ) := by simp [hτ, h]
    refine ⟨a, b, lateralLimit_rescale_neg (e ▸ ha), lateralLimit_rescale_neg (e ▸ hb), ?_⟩
    rw [hab, ← e]
    ring_nf
  · have hs : -τ ∈ slitPlane := mem_slitPlane_iff.mpr <| .inr <| by
      rw [hτ, neg_im, im_ofReal_mul, im_circle]
      exact neg_ne_zero.mpr (mul_ne_zero ht.ne' (Real.sin_pos_of_mem_Ioo
        ⟨lt_of_le_of_ne hθ.1 (Ne.symm h), hθ.2⟩).ne')
    exact ⟨laplace 1 (-τ), laplace 1 (-τ),
      lateralLimit_rescale_neg ((eventually_hasBorelSumAlong hs).filter_mono nhdsWithin_le_nhds),
      lateralLimit_rescale_neg ((eventually_hasBorelSumAlong hs).filter_mono nhdsWithin_le_nhds),
      sub_self _⟩

/-- A series has at most one lateral limit along a filter. -/
theorem lateralLimit_unique {f : PowerSeries ℂ} {τ s s' : ℂ} {l : Filter ℝ}
    (h : HasLateralLimit f τ l s) (h' : HasLateralLimit f τ l s') : s = s' := by
  by_contra hne
  have hpos : 0 < ‖s - s'‖ / 2 := by
    have := sub_ne_zero.mpr hne
    positivity
  obtain ⟨θ, ⟨x, hx⟩, h1, h2⟩ :=
    (h.1.and_eventually ((h.2 _ hpos).and (h'.2 _ hpos))).exists
  have h3 := norm_sub_le_norm_sub_add_norm_sub s x s'
  rw [norm_sub_rev s x] at h3
  linarith [h1 x hx, h2 x hx]

/-- The series `1` has the lateral limit `1`. -/
theorem lateralLimit_one (τ : ℂ) {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝 0) :
    HasLateralLimit (1 : PowerSeries ℂ) τ l 1 :=
  hasLateralLimit_of_sums ((((Real.continuous_cos.tendsto 0).eventually
    (lt_mem_nhds (show (0 : ℝ) < Real.cos 0 by simp))).filter_mono hl).mono fun _ hα =>
      sum_one τ hα)

/-- The series `1` and `X` continue along every path. -/
theorem continuesOutside_one_X (Ω : Set ℂ) :
    (1 : PowerSeries ℂ).ContinuesOutside Ω ∧
      (PowerSeries.X : PowerSeries ℂ).ContinuesOutside Ω := by
  have key : ∀ {f : PowerSeries ℂ} {g : ℂ → ℂ}, Differentiable ℂ g →
      (∀ z, HasSum (fun n => coeff n f / (n.factorial : ℂ) * z ^ n) (g z)) →
        f.ContinuesOutside Ω := by
    intro f g hg h
    have h' : HasFPowerSeriesAt g (borelSeries f) 0 :=
      hasFPowerSeriesAt_iff_hasSum.mpr (Eventually.of_forall h)
    exact ⟨h'.radius_pos, fun γ h0 _ => ⟨fun _ => g, by rw [h0]; exact h',
      fun t => hg.analyticAt (γ t), fun _ => Eventually.of_forall fun _ => EventuallyEq.rfl⟩⟩
  refine ⟨key (g := fun _ => 1) (by fun_prop) fun z => ?_, key (g := id) (by fun_prop) fun z => ?_⟩
  · simpa using hasSum_single
      (f := fun n => coeff n (1 : PowerSeries ℂ) / (n.factorial : ℂ) * z ^ n)
      0 fun n hn => by simp [coeff_one, hn]
  · simpa using hasSum_single
      (f := fun n => coeff n (PowerSeries.X : PowerSeries ℂ) / (n.factorial : ℂ) * z ^ n) 1
      fun n hn => by simp [coeff_X, hn]

/-- The logarithm itself continues along every path that misses `-1`. -/
theorem continuesOutside_logSeries {Ω : Set ℂ} (hΩ : (-1 : ℂ) ∈ Ω) :
    logSeries.ContinuesOutside Ω :=
  ⟨hasFPowerSeriesAt_logSeries.radius_pos, fun γ h0 hγ => continuesAlong_logSeries h0 fun t hc => by
    rcases eq_or_ne t 0 with rfl | ht
    · simp [h0] at hc
    · refine hγ t ht ?_
      have : γ t = -1 := by linear_combination hc
      rwa [this]⟩

/-- The constant `-2πi` at the point `1` of `mirrorX`. -/
def mirrorConstants (a b : Fin 2) (k : ℤ) : ℂ :=
  if a = 0 ∧ b = 1 ∧ k = 0 then -(2 * π * I) else 0

/-- Off the negative axis the logarithm has no jump in nearby directions. -/
theorem mem_slitPlane_upper {t θ : ℝ} (ht : 0 < t) (hθ : θ ∈ Ico (0 : ℝ) π) :
    (t : ℂ) * Circle.exp θ ∈ slitPlane := by
  rw [mem_slitPlane_iff, re_ofReal_mul, im_ofReal_mul, re_circle, im_circle]
  rcases eq_or_lt_of_le hθ.1 with h | h
  · exact .inl (by simp [← h, ht])
  · exact .inr (mul_ne_zero ht.ne' (Real.sin_pos_of_mem_Ioo ⟨h, hθ.2⟩).ne')

/-- On the positive axis the only singular point of the first series of `mirrorX` is that of the
second one at `k = 0`. -/
theorem onRay_zero (p : Resurgence.HalfPlaneSums.mirrorX.onRay 0 0) : p.1 = (1, 0) := by
  obtain ⟨⟨x, k⟩, s, hs, he⟩ := p
  simp only [Circle.exp_zero, Circle.coe_one, mul_one] at he
  have hpt : Resurgence.HalfPlaneSums.mirrorX.singularPoint 0 x k =
      (if x = 1 then 1 else 0) + 2 * π * I * k := by
    fin_cases x <;> simp [Resurgence.ExponentialFamily.singularPoint,
      Resurgence.HalfPlaneSums.mirrorX]
  rw [hpt] at he
  have hk : k = 0 := by
    have := congrArg Complex.im he
    split_ifs at this <;> simpa [Real.pi_ne_zero] using this
  subst hk
  fin_cases x
  · have := congrArg Complex.re he
    simp at this
    exact absurd this.symm hs.ne'
  · rfl

end StatementNotions.MirrorBranch

end
