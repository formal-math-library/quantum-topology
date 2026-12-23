/-
Translations of the cylinders at the ends of discs that converge, and rates at matched ends.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.NearMaps
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CylinderWindow
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Discs
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Stretch

/-!
# Matched ends

Discs that converge at all points tend at their ends to translates of cylinders, and these
translations converge to those of the limit.  So dilations near one about the punctures make the
translates equal, and two curves that tend to one translate are near each other with their
derivatives, at the rate of the setting.

## Main results

* `KnotContact.Compactness.TendstoDisc.tendsto_translation`,
  `KnotContact.Compactness.TendstoDisc.tendsto_translation_top`: the translations converge.
* `KnotContact.Gluing.exists_dilation`: dilations that make them equal.
* `KnotContact.Gluing.HasRate.isBigO_jetDist`, `KnotContact.Gluing.HasRate.isBigO_jetDist_top`: the
  rates.
-/

open Set Filter Topology Metric Bornology Asymptotics

namespace KnotContact.Gluing

open Compactness (Cylinders IsBoundedCurve IsSetting Target TendstoDisc relDist relDist_le
  relDist_le_two_mul relDist_nonneg relDist_scaleFibre_self)

variable {s s' : ℝ}

/-- Two maps that tend to translates of one map, and the quotient of the translations. -/
theorem abs_div_sub_one_le {α : Type*} {l : Filter α} [l.NeBot] {f g V : α → Phase} {ε : ℝ}
    (hs : 0 < s) (hs' : 0 < s') (hV : ∀ᶠ z in l, (V z).2 ≠ 0)
    (hf : Tendsto (fun z => relDist (f z) (scaleFibre s' (V z))) l (𝓝 0))
    (hg : Tendsto (fun z => relDist (g z) (scaleFibre s (V z))) l (𝓝 0))
    (h : ∀ᶠ z in l, relDist (f z) (g z) ≤ ε) : |s' / s - 1| ≤ ε := by
  have h1 : ∀ᶠ z in l, |s' / s - 1| ≤ 2 * relDist (f z) (scaleFibre s' (V z)) *
      (1 + (ε * (1 + relDist (g z) (scaleFibre s (V z))) + relDist (g z) (scaleFibre s (V z)))) +
        (ε * (1 + relDist (g z) (scaleFibre s (V z))) + relDist (g z) (scaleFibre s (V z))) := by
    filter_upwards [hV, h, hf.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4),
      hg.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4)] with z hVz hfg hfz hgz
    have hV1 : (scaleFibre s (V z)).2 ≠ 0 := smul_ne_zero hs.ne' hVz
    have hV2 : (scaleFibre s' (V z)).2 ≠ 0 := smul_ne_zero hs'.ne' hVz
    have hf0 : (f z).2 ≠ 0 := snd_ne_zero_of_relDist_le hV2 hfz
    have hg0 : (g z).2 ≠ 0 := snd_ne_zero_of_relDist_le hV1 hgz
    rw [← relDist_scaleFibre_self hVz s' hs]
    have h2 := relDist_le hf0 hV1 (scaleFibre s' (V z))
    have h3 := relDist_le hg0 hV1 (f z)
    have h4 := relDist_le_two_mul hf0 hV2 (hfz.trans (by norm_num))
    have h5 := relDist_nonneg (g z) (scaleFibre s (V z))
    have h6 := relDist_nonneg (f z) (scaleFibre s (V z))
    have h7 : relDist (f z) (scaleFibre s (V z)) ≤
        ε * (1 + relDist (g z) (scaleFibre s (V z))) + relDist (g z) (scaleFibre s (V z)) :=
      h3.trans (by gcongr)
    refine h2.trans (add_le_add (mul_le_mul h4 (by linarith) (by linarith)
      (mul_nonneg zero_le_two (relDist_nonneg _ _))) h7)
  have h2 := (((hf.const_mul 2).mul (((hg.const_add 1).const_mul ε).add hg |>.const_add 1)).add
    (((hg.const_add 1).const_mul ε).add hg))
  simpa using ge_of_tendsto h2 h1

/-- The dilations that make the translations equal. -/
theorem exists_dilation {κ : ℝ} (hκ : κ ≠ 0) (hs : 0 < s) {s' : ℕ → ℝ} (hs' : ∀ n, 0 < s' n)
    (h : Tendsto s' atTop (𝓝 s)) :
    ∃ d : ℕ → ℝ, (∀ n, 0 < d n ∧ s' n * d n ^ κ = s) ∧ Tendsto d atTop (𝓝 1) := by
  refine ⟨fun n => (s / s' n) ^ κ⁻¹, fun n => ⟨Real.rpow_pos_of_pos (div_pos hs (hs' n)) _, ?_⟩, ?_⟩
  · rw [← Real.rpow_mul (div_pos hs (hs' n)).le, inv_mul_cancel₀ hκ, Real.rpow_one,
      mul_div_cancel₀ _ (hs' n).ne']
  · have h1 : Tendsto (fun n => s / s' n) atTop (𝓝 1) := by
      have h1 := (tendsto_const_nhds (x := s)).div h hs.ne'
      rwa [div_self hs.ne'] at h1
    simpa using h1.rpow_const (p := κ⁻¹) (.inl one_ne_zero)

/-- The distance of two maps with their derivatives that are near a third one. -/
theorem jetDist_le {r : ℝ} (hr : 0 ≤ r) {V w u : ℂ → Phase} {z : ℂ} (hV : (V z).2 ≠ 0)
    (h : relDist (w z) (V z) ≤ 1 / 4) :
    jetDist r w u z ≤ 2 * (jetDist r V w z + jetDist r V u z) := by
  have hw : (w z).2 ≠ 0 := snd_ne_zero_of_relDist_le hV h
  have hV0 : 0 < ‖(V z).2‖ := norm_pos_iff.2 hV
  have hw0 : 0 < ‖(w z).2‖ := norm_pos_iff.2 hw
  have h1 : ‖(w z).2‖⁻¹ ≤ 2 * ‖(V z).2‖⁻¹ := by
    have h2 := norm_sub_norm_le (V z).2 (w z).2
    have h3 := Compactness.norm_snd_sub_le hV (w z)
    rw [norm_sub_rev] at h3
    rw [← div_eq_mul_inv, inv_le_comm₀ hw0 (by positivity), inv_div]
    nlinarith
  have key (P : Phase →L[ℝ] Space) : ‖P.comp (fderivWithin ℝ u upperHalf z -
      fderivWithin ℝ w upperHalf z)‖ ≤ ‖P.comp (fderivWithin ℝ w upperHalf z -
        fderivWithin ℝ V upperHalf z)‖ + ‖P.comp (fderivWithin ℝ u upperHalf z -
          fderivWithin ℝ V upperHalf z)‖ := by
    rw [add_comm, ← sub_sub_sub_cancel_right _ _ (fderivWithin ℝ V upperHalf z),
      ContinuousLinearMap.comp_sub]
    exact norm_sub_le _ _
  have h2 : ‖(u z).1 - (w z).1‖ ≤ ‖(w z).1 - (V z).1‖ + ‖(u z).1 - (V z).1‖ := by
    rw [add_comm, ← sub_sub_sub_cancel_right _ _ (V z).1]
    exact norm_sub_le _ _
  have h3 : ‖(u z).2 - (w z).2‖ ≤ ‖(w z).2 - (V z).2‖ + ‖(u z).2 - (V z).2‖ := by
    rw [add_comm, ← sub_sub_sub_cancel_right _ _ (V z).2]
    exact norm_sub_le _ _
  have h4 := key (ContinuousLinearMap.fst ℝ Space Space)
  have h5 := key (ContinuousLinearMap.snd ℝ Space Space)
  have h6 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c ≤ a + b) :
      ‖(w z).2‖⁻¹ * c ≤ 2 * (‖(V z).2‖⁻¹ * a + ‖(V z).2‖⁻¹ * b) := by
    calc ‖(w z).2‖⁻¹ * c ≤ ‖(w z).2‖⁻¹ * (a + b) := by gcongr
      _ ≤ 2 * ‖(V z).2‖⁻¹ * (a + b) := by gcongr
      _ = _ := by ring
  have h7 := h6 (norm_nonneg _) (norm_nonneg _) h3
  have h8 := h6 (norm_nonneg _) (norm_nonneg _) h5
  have h9 : ‖(ContinuousLinearMap.fst ℝ Space Space).comp (fderivWithin ℝ u upperHalf z -
      fderivWithin ℝ w upperHalf z)‖ + ‖(w z).2‖⁻¹ * ‖(ContinuousLinearMap.snd ℝ Space Space).comp
        (fderivWithin ℝ u upperHalf z - fderivWithin ℝ w upperHalf z)‖ ≤ _ := add_le_add h4 h8
  have h10 := mul_le_mul_of_nonneg_left h9 hr
  have h11 := mul_nonneg hr (norm_nonneg ((ContinuousLinearMap.fst ℝ Space Space).comp
    (fderivWithin ℝ w upperHalf z - fderivWithin ℝ V upperHalf z)))
  have h12 := mul_nonneg hr (norm_nonneg ((ContinuousLinearMap.fst ℝ Space Space).comp
    (fderivWithin ℝ u upperHalf z - fderivWithin ℝ V upperHalf z)))
  simp only [jetDist, relDist]
  linarith [norm_nonneg ((w z).1 - (V z).1), norm_nonneg ((u z).1 - (V z).1)]

/-- The half plane is seen from each real point. -/
theorem neBot_nhdsWithin_upperHalf (a : ℝ) : (𝓝[upperHalf \ {(a : ℂ)}] (a : ℂ)).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 (Metric.mem_closure_iff.2 fun ε hε => ?_)
  refine ⟨a + (ε / 2 : ℝ) * Complex.I, ⟨?_, fun h => ?_⟩, ?_⟩
  · change 0 ≤ (a + (ε / 2 : ℝ) * Complex.I : ℂ).im
    simpa using (half_pos hε).le
  · have h1 := congrArg Complex.im h
    simp at h1
    linarith
  · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith

/-- The half plane is unbounded. -/
theorem neBot_cobounded_upperHalf : (cobounded ℂ ⊓ 𝓟 upperHalf).NeBot := by
  refine inf_principal_neBot_iff.2 fun U hU => ?_
  have h1 : Tendsto (fun t : ℝ => (t : ℂ)) atTop (cobounded ℂ) :=
    tendsto_norm_atTop_iff_cobounded.1 (by simpa using tendsto_abs_atTop_atTop)
  obtain ⟨t, ht⟩ := (h1.eventually_mem hU).exists
  exact ⟨t, ht, by simp [upperHalf]⟩

variable {κ : Type*} {D : ℕ → Set ℂ} {a : ℕ → κ → ℝ} {u : ℕ → ℂ → Phase} {b : κ → ℝ}
  {w V : ℂ → Phase} {σ : ℕ → ℝ}

/-- **Translations at a puncture.**  Discs that converge at all points tend at their punctures to
translates of a cylinder which converge to that of the limit. -/
theorem _root_.KnotContact.Compactness.TendstoDisc.tendsto_translation (h : TendstoDisc D a u b w)
    (i : κ) (hV : ∀ z ∈ upperHalf, z ≠ 0 → (V z).2 ≠ 0) (hs : 0 < s) (hσ : ∀ n, 0 < σ n)
    (hD : ∀ᶠ n in atTop, ∀ᶠ z in 𝓝[upperHalf \ {(a n i : ℂ)}] (a n i : ℂ), z ∈ D n)
    (hu : ∀ᶠ n in atTop, Tendsto (fun z => relDist (u n z) (scaleFibre (σ n) (V (z - a n i))))
      (𝓝[upperHalf \ {(a n i : ℂ)}] (a n i : ℂ)) (𝓝 0))
    (hw : Tendsto (fun z => relDist (w z) (scaleFibre s (V (z - b i))))
      (𝓝[upperHalf \ {(b i : ℂ)}] (b i : ℂ)) (𝓝 0)) : Tendsto σ atTop (𝓝 s) := by
  obtain ⟨t, ht, hpt⟩ := h.near_point
  have key : Tendsto (fun n => σ n / s) atTop (𝓝 1) := by
    refine Metric.tendsto_atTop'.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((hpt (ε / 2) (half_pos hε)).and (hD.and hu))
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hN n hn.le
    have := neBot_nhdsWithin_upperHalf (a n i)
    rw [Real.dist_eq]
    refine (abs_div_sub_one_le (V := fun z => V (z - a n i)) (g := fun z => w (z - a n i + b i))
      hs (hσ n) ?_ h3 ?_ ?_).trans_lt (half_lt_self hε)
    · filter_upwards [self_mem_nhdsWithin] with z hz
      refine hV _ ?_ (sub_ne_zero.2 hz.2)
      have : 0 ≤ z.im := hz.1
      change 0 ≤ (z - a n i).im
      simpa using this
    · have h4 : Tendsto (fun z : ℂ => z - a n i + b i) (𝓝[upperHalf \ {(a n i : ℂ)}] (a n i : ℂ))
          (𝓝[upperHalf \ {(b i : ℂ)}] (b i : ℂ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Tendsto (fun z : ℂ => z - a n i + b i) (𝓝 (a n i : ℂ)) (𝓝 (a n i - a n i + b i)) :=
            (by fun_prop : Continuous fun z : ℂ => z - a n i + b i).tendsto _
          rw [sub_self, zero_add] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with z hz
          refine ⟨?_, fun h => hz.2 (sub_eq_zero.1 (add_eq_right.1 h))⟩
          have : 0 ≤ z.im := hz.1
          change 0 ≤ (z - a n i + b i).im
          simpa using this
      refine (hw.comp h4).congr fun z => ?_
      simp only [Function.comp_apply, add_sub_cancel_right]
    · filter_upwards [h2, nhdsWithin_le_nhds (closedBall_mem_nhds (a n i : ℂ) ht)] with z hz hz'
      exact h1 i z hz (mem_closedBall_iff_norm.1 hz')
  simpa [hs.ne'] using key.mul_const s

/-- **Translations at infinity** converge, too. -/
theorem _root_.KnotContact.Compactness.TendstoDisc.tendsto_translation_top [Finite κ]
    (h : TendstoDisc D a u b w) (hV : ∀ z ∈ upperHalf, z ≠ 0 → (V z).2 ≠ 0) (hs : 0 < s)
    (hσ : ∀ n, 0 < σ n) (hD : ∀ᶠ n in atTop, ∀ᶠ z in cobounded ℂ ⊓ 𝓟 upperHalf, z ∈ D n)
    (hu : ∀ᶠ n in atTop, Tendsto (fun z => relDist (u n z) (scaleFibre (σ n) (V z)))
      (cobounded ℂ ⊓ 𝓟 upperHalf) (𝓝 0))
    (hw : Tendsto (fun z => relDist (w z) (scaleFibre s (V z))) (cobounded ℂ ⊓ 𝓟 upperHalf) (𝓝 0)) :
    Tendsto σ atTop (𝓝 s) := by
  have key : Tendsto (fun n => σ n / s) atTop (𝓝 1) := by
    refine Metric.tendsto_atTop'.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((h.near 1 one_pos (ε / 2) (half_pos hε)).and (hD.and hu))
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hN n hn.le
    have := neBot_cobounded_upperHalf
    have h4 : ∀ c : ℝ, ∀ᶠ z : ℂ in cobounded ℂ ⊓ 𝓟 upperHalf, 1 ≤ ‖z - c‖ := fun c => by
      refine Eventually.filter_mono inf_le_left ?_
      have h5 : Tendsto (fun z : ℂ => ‖z - c‖) (cobounded ℂ) atTop :=
        tendsto_norm_cobounded_atTop.comp (tendsto_sub_const_cobounded _)
      exact h5.eventually_ge_atTop 1
    rw [Real.dist_eq]
    refine (abs_div_sub_one_le (V := V) (g := w) hs (hσ n) ?_ h3 hw ?_).trans_lt (half_lt_self hε)
    · filter_upwards [h4 0, mem_inf_of_right (mem_principal_self upperHalf)] with z hz hz'
      refine hV z hz' fun h => ?_
      norm_num [h] at hz
    · filter_upwards [h2, eventually_all.2 fun i => h4 (b i)] with z hz hz'
      exact h1 z hz hz'
  simpa [hs.ne'] using key.mul_const s

variable {ι : Type*} {𝒯 : Set Target} {L : Set Phase} {R δ : ℝ} {W : Cylinders ι} {T T' : Target}
  {i : ι} {r : ℝ} {f g : ℂ → Phase}

/-- **Rates at a puncture.**  Two curves that tend to the same translate of a cylinder. -/
theorem HasRate.isBigO_jetDist (h : HasRate 𝒯 L R W δ) (hW : IsSetting 𝒯 L R W) (hT : T ∈ 𝒯)
    (hT' : T' ∈ 𝒯) (hr : 0 < r) (hs : 0 < s) {c : ℝ}
    (hf : IsBoundedCurve T L R upperHalf (ball (c : ℂ) r \ {(c : ℂ)}) f)
    (hg : IsBoundedCurve T' L R upperHalf (ball (c : ℂ) r \ {(c : ℂ)}) g)
    (hf' : Tendsto (fun z => relDist (f z) (scaleFibre s (W.map i (z - c))))
      (𝓝[upperHalf \ {(c : ℂ)}] (c : ℂ)) (𝓝 0))
    (hg' : Tendsto (fun z => relDist (g z) (scaleFibre s (W.map i (z - c))))
      (𝓝[upperHalf \ {(c : ℂ)}] (c : ℂ)) (𝓝 0)) :
    (fun z => jetDist ‖z - c‖ f g z) =O[𝓝[upperHalf \ {(c : ℂ)}] (c : ℂ)] fun z => ‖z - c‖ ^ δ := by
  have h1 := (((h T hT i f r s hr hs).1 c hf hf').add
    ((h T' hT' i g r s hr hs).1 c hg hg')).const_mul_left 2
  refine IsBigO.trans (.of_norm_eventuallyLE ?_) h1
  filter_upwards [self_mem_nhdsWithin, hf'.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4)]
    with z hz hz'
  rw [Real.norm_of_nonneg]
  · refine jetDist_le (norm_nonneg _) ?_ hz'
    refine smul_ne_zero hs.ne' (hW.map_snd_ne_zero i ?_ (sub_ne_zero.2 hz.2))
    have : 0 ≤ z.im := hz.1
    change 0 ≤ (z - c).im
    simpa using this
  · unfold jetDist relDist
    positivity

/-- **Rates at infinity.** -/
theorem HasRate.isBigO_jetDist_top (h : HasRate 𝒯 L R W δ) (hW : IsSetting 𝒯 L R W) (hT : T ∈ 𝒯)
    (hT' : T' ∈ 𝒯) (hr : 0 < r) (hs : 0 < s)
    (hf : IsBoundedCurve T L R upperHalf (closedBall 0 r)ᶜ f)
    (hg : IsBoundedCurve T' L R upperHalf (closedBall 0 r)ᶜ g)
    (hf' : Tendsto (fun z => relDist (f z) (scaleFibre s (W.map i z)))
      (cobounded ℂ ⊓ 𝓟 upperHalf) (𝓝 0))
    (hg' : Tendsto (fun z => relDist (g z) (scaleFibre s (W.map i z)))
      (cobounded ℂ ⊓ 𝓟 upperHalf) (𝓝 0)) :
    (fun z => jetDist ‖z‖ f g z) =O[cobounded ℂ ⊓ 𝓟 upperHalf] fun z => ‖z‖ ^ (-δ) := by
  have h1 := (((h T hT i f r s hr hs).2 hf hf').add
    ((h T' hT' i g r s hr hs).2 hg hg')).const_mul_left 2
  refine IsBigO.trans (.of_norm_eventuallyLE ?_) h1
  filter_upwards [mem_inf_of_right (mem_principal_self upperHalf),
    hf'.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4),
    Eventually.filter_mono inf_le_left (eventually_ne_cobounded (0 : ℂ))] with z hz hz' hz0
  rw [Real.norm_of_nonneg]
  · exact jetDist_le (norm_nonneg _) (smul_ne_zero hs.ne' (hW.map_snd_ne_zero i hz hz0)) hz'
  · unfold jetDist relDist
    positivity

end KnotContact.Gluing
