/-
A loop and its disc seen from the chart of the saddle through which it passes.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Band
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Cancel.Disc

/-!
# The disc of a loop near its saddle

The section over the slab is regular and a
multiple of the equation of a loop with nothing inside, positive on the disc, and in the chart of
the saddle the disc is the disc of the model.

## Main results

* `HandleCalculus.Gamma4.SaddlePair.exists_loop_quotient`
* `HandleCalculus.Gamma4.SaddlePair.chart_mem_loop_iff`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4.SaddlePair

variable (X : SaddlePair)

/-- In the first chart the sections are the standard ones. -/
theorem sectionFun_chart_zero {w : ℂ} (hw : ‖w‖ ≤ 2) (s t : ℝ) :
    X.sectionFun s t (X.chart 0 w) = X.factor 0 * modelSection s w := by
  rw [modelSection_eq (by linarith [(abs_le.1 (Complex.abs_re_le_norm w)).1])]
  exact X.sectionFun_chart ![s, t] 0 hw

/-- The section over the slab is regular. -/
theorem fderiv_topSection_ne_zero {v : ℂ} (h : X.sectionFun (1 / 100) (-(1 / 100)) v = 0) :
    fderiv ℝ (X.sectionFun (1 / 100) (-(1 / 100))) v ≠ 0 := fun hd => by
  rcases X.eq_centre_of_sectionFun (by norm_num) (by norm_num) h hd with ⟨-, e⟩ | ⟨-, e⟩ <;>
    norm_num at e

variable {X} {c : Cut} (hL : X.IsLoop c.chart)
  (hempty : ∀ v ∈ c.chart '' ball 0 1, X.sectionFun (1 / 100) (-(1 / 100)) v ≠ 0)
include hL hempty

/-- **The top section is a positive multiple of the equation of the loop near its disc.** -/
theorem exists_loop_quotient : ∃ Λ : ℂ → ℝ, ContDiff ℝ ∞ Λ ∧
    (∀ v, X.sectionFun (1 / 100) (-(1 / 100)) v = (‖c.chart.symm v‖ ^ 2 - 1) * Λ v) ∧
    ∀ v ∈ c.chart '' closedBall 0 1, 0 < Λ v := by
  obtain ⟨Λ, hΛ, hfac, hne⟩ := exists_disc_quotient c.chart
    (X.contDiff_sectionFun (1 / 100) (-(1 / 100))) hL.sectionFun_eq_zero hempty fun v hv =>
      X.fderiv_topSection_ne_zero (hL.sectionFun_eq_zero v hv)
  refine ⟨Λ, hΛ, hfac, fun v hv => ?_⟩
  by_contra! hle
  -- otherwise the disc reaches the right branch along the axis
  obtain ⟨u, hu, hp⟩ := hL.left_mem
  have hpD : X.chart 0 ((-(1 / 10) : ℝ) : ℂ) ∈ c.chart '' closedBall 0 1 :=
    ⟨u, sphere_subset_closedBall hu, hp⟩
  have hΛp : Λ (X.chart 0 ((-(1 / 10) : ℝ) : ℂ)) < 0 := by
    by_contra! h
    obtain ⟨y, hy, hy0⟩ := ((convex_closedBall (0 : ℂ) 1).isPreconnected.image _
      c.chart.continuous.continuousOn).intermediate_value₂ hv hpD hΛ.continuous.continuousOn
      continuousOn_const hle h
    exact hne y hy hy0
  set seg : ℝ → ℂ := fun x => X.chart 0 (x : ℂ) with hseg
  have hcont : Continuous seg := (X.chart 0).continuous.comp Complex.continuous_ofReal
  have hpos : ∀ x ∈ Ioo (-(1 / 10) : ℝ) (1 / 10),
      0 < X.sectionFun (1 / 100) (-(1 / 100)) (seg x) := fun x hx => by
    rw [hseg, X.sectionFun_chart_zero (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith [hx.1, hx.2])]
    exact mul_pos (X.factor_pos 0) (modelSection_pos_of_strip (by simpa using hx.1)
      (by simpa using hx.2))
  have hball : seg '' Ioo (-(1 / 10) : ℝ) (1 / 10) ⊆ c.chart '' ball 0 1 := by
    refine (Canon.Alexander.subset_disc_or_compl c.chart
      (isPreconnected_Ioo.image _ hcont.continuousOn)
      (disjoint_left.2 ?_)).resolve_right fun h => ?_
    · rintro _ ⟨x, hx, rfl⟩ hs
      exact (hpos x hx).ne' (hL.sectionFun_eq_zero _ hs)
    · have hev : ∀ᶠ x in 𝓝[>] (-(1 / 10) : ℝ), x ∈ Ioo (-(1 / 10) : ℝ) (1 / 10) ∧ Λ (seg x) < 0 :=
        Filter.Eventually.and (Ioo_mem_nhdsGT (by norm_num)) 
          ((((hΛ.continuous.comp hcont).continuousAt).eventually_lt
          continuousAt_const hΛp).filter_mono nhdsWithin_le_nhds)
      obtain ⟨x, hx, hxΛ⟩ := hev.exists
      obtain ⟨y, hy, hyx⟩ := h (mem_image_of_mem _ hx)
      have h1 := hpos x hx
      rw [hfac, ← hyx, c.chart.symm_apply_apply] at h1
      rw [← hyx] at hxΛ
      have hy1 : 1 < ‖y‖ := by simpa using hy
      linarith [mul_neg_of_pos_of_neg (show (0 : ℝ) < ‖y‖ ^ 2 - 1 by nlinarith) hxΛ]
  refine hL.right_notMem ?_
  rw [← ((isCompact_closedBall (0 : ℂ) 1).image c.chart.continuous).isClosed.closure_eq]
  refine closure_mono (hball.trans (image_mono ball_subset_closedBall))
    (image_closure_subset_closure_image hcont ⟨1 / 10, ?_, rfl⟩)
  rw [closure_Ioo (by norm_num)]
  constructor <;> norm_num

/-- **In the chart of the saddle the disc of the loop is the disc of the model.** -/
theorem chart_mem_loop_iff {w : ℂ} (hw : ‖w‖ ≤ 2) :
    X.chart 0 w ∈ c.chart '' closedBall 0 1 ↔ w ∈ modelDisc := by
  obtain ⟨Λ, hΛ, hfac, hpos⟩ := exists_loop_quotient hL hempty
  obtain ⟨g, hg, hg0, hgb, hgm, hsign⟩ := exists_branch
  have hre : ∀ y : ℂ, ‖y‖ ≤ 2 → -2 ≤ y.re := fun y hy => by
    linarith [(abs_le.1 (Complex.abs_re_le_norm y)).1]
  have hval : ∀ y : ℂ, ‖y‖ ≤ 2 → X.sectionFun (1 / 100) (-(1 / 100)) (X.chart 0 y) =
      X.factor 0 * modelSection (1 / 100) y := fun y hy => X.sectionFun_chart_zero hy _ _
  have hon : ∀ v, X.sectionFun (1 / 100) (-(1 / 100)) v = 0 → Λ v ≠ 0 →
      v ∈ c.chart '' sphere 0 1 := fun v hv hv' => by
    rw [hfac, mul_eq_zero, or_iff_left hv', sub_eq_zero] at hv
    exact ⟨c.chart.symm v, mem_sphere_zero_iff_norm.2
      ((sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [hv]; norm_num)),
      c.chart.apply_symm_apply v⟩
  have hneg : ∀ v ∈ c.chart '' ball 0 1, X.sectionFun (1 / 100) (-(1 / 100)) v < 0 := by
    rintro _ ⟨u, hu, rfl⟩
    rw [hfac, c.chart.symm_apply_apply]
    have h1 := hpos _ (mem_image_of_mem c.chart (ball_subset_closedBall hu))
    rw [mem_ball_zero_iff] at hu
    exact mul_neg_of_neg_of_pos (by nlinarith [norm_nonneg u]) h1
  -- branches
  have hbranch : ∀ (σ : ℝ), σ ^ 2 = 1 → ∀ y : ℝ, g y ^ 2 + y ^ 2 ≤ 4 →
      X.sectionFun (1 / 100) (-(1 / 100)) (X.chart 0 ⟨σ * g y, y⟩) = 0 ∧
        (X.chart 0 ⟨σ * g y, y⟩ ∈ c.chart '' sphere 0 1 ↔
          X.chart 0 ((σ * (1 / 10) : ℝ) : ℂ) ∈ c.chart '' sphere 0 1) := by
    intro σ hσ y hy
    have hn : ∀ t : ℝ, t ^ 2 ≤ y ^ 2 → ‖(⟨σ * g t, t⟩ : ℂ)‖ ≤ 2 := fun t ht => by
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_two two_ne_zero).1 ?_
      rw [sq_norm_eq_re_im]
      simp only [mul_pow, hσ, one_mul]
      linarith [hgm t y ht]
    have hz : ∀ t : ℝ, t ^ 2 ≤ y ^ 2 →
        X.sectionFun (1 / 100) (-(1 / 100)) (X.chart 0 ⟨σ * g t, t⟩) = 0 := fun t ht => by
      rw [hval _ (hn t ht), (hsign _ (hre _ (hn t ht))).1.2, mul_zero]
      have habs : |σ| = 1 := by
        rw [← Real.sqrt_sq_eq_abs, hσ, Real.sqrt_one]
      simp only [abs_mul, habs, one_mul]
      rw [abs_of_pos (by linarith [(hgb t).2.1])]
    refine ⟨hz y le_rfl, ?_⟩
    set path := (fun t : ℝ => X.chart 0 ⟨σ * g (t * y), t * y⟩) '' Icc (0 : ℝ) 1 with hpath
    have hpc : IsPreconnected path := isPreconnected_Icc.image _
      ((X.chart 0).continuous.comp (continuous_mk (continuous_const.mul (hg.continuous.comp
        (continuous_id.mul continuous_const))) (continuous_id.mul continuous_const))).continuousOn
    have hpz : ∀ v ∈ path, X.sectionFun (1 / 100) (-(1 / 100)) v = 0 := by
      rintro _ ⟨t, ht, rfl⟩
      refine hz _ ?_
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ ht.1 ht.2)
    have h1 : X.chart 0 ⟨σ * g y, y⟩ ∈ path :=
      ⟨1, right_mem_Icc.2 zero_le_one, by simp⟩
    have h0 : X.chart 0 ((σ * (1 / 10) : ℝ) : ℂ) ∈ path :=
      ⟨0, left_mem_Icc.2 zero_le_one, congrArg (X.chart 0) (Complex.ext (by simp [hg0]) (by simp))⟩
    have hall : ∀ a ∈ path, a ∈ c.chart '' sphere 0 1 → ∀ b ∈ path, b ∈ c.chart '' sphere 0 1 := by
      intro a ha haL b hb
      by_contra hbL
      obtain ⟨d, hd, hdΛ, hdL⟩ := hpc {v | Λ v ≠ 0} (c.chart '' sphere 0 1)ᶜ
        (isOpen_ne_fun hΛ.continuous continuous_const)
        ((isCompact_sphere (0 : ℂ) 1).image c.chart.continuous).isClosed.isOpen_compl
        (fun v hv => (em (v ∈ c.chart '' sphere 0 1)).imp
          (fun h => (hpos v (image_mono sphere_subset_closedBall h)).ne') id)
        ⟨a, ha, (hpos a (image_mono sphere_subset_closedBall haL)).ne'⟩ ⟨b, hb, hbL⟩
      exact hdL (hon d (hpz d hd) hdΛ)
    exact ⟨fun h => hall _ h1 h _ h0, fun h => hall _ h0 h _ h1⟩
  have hright : X.chart 0 ((1 * (1 / 10) : ℝ) : ℂ) ∉ c.chart '' sphere 0 1 := fun h =>
    hL.right_notMem (image_mono sphere_subset_closedBall (by rwa [one_mul] at h))
  have hleft : X.chart 0 ((-1 * (1 / 10) : ℝ) : ℂ) ∈ c.chart '' sphere 0 1 := by
    rw [neg_one_mul]
    exact hL.left_mem
  obtain ⟨e0, e1⟩ := hsign w (hre w hw)
  have hgy : g w.im ^ 2 + w.im ^ 2 ≤ 4 ∨ |w.re| < g w.im := by
    refine or_iff_not_imp_right.2 fun h => ?_
    have := pow_le_pow_left₀ (by linarith [(hgb w.im).2.1] : 0 ≤ g w.im) (not_lt.1 h) 2
    rw [sq_abs] at this
    have h4 := pow_le_pow_left₀ (norm_nonneg w) hw 2
    rw [sq_norm_eq_re_im] at h4
    linarith
  rcases lt_trichotomy (modelSection (1 / 100) w) 0 with hM | hM | hM
  · -- a segment to the branch point
    have hgw := e1.1 hM
    have hy4 := hgy.resolve_right hgw.not_gt
    obtain ⟨σ, hσ, hσw⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ w.re = σ * |w.re| := by
      rcases le_total 0 w.re with h | h
      · exact ⟨1, by norm_num, by rw [abs_of_nonneg h, one_mul]⟩
      · exact ⟨-1, by norm_num, by rw [abs_of_nonpos h]; ring⟩
    set seg : ℝ → ℂ := fun r => X.chart 0 ⟨σ * r, w.im⟩ with hseg
    have hsc : Continuous seg := (X.chart 0).continuous.comp
      (continuous_mk (continuous_const.mul continuous_id) continuous_const)
    have hsn : ∀ r ∈ Ioc (g w.im) |w.re|,
        X.sectionFun (1 / 100) (-(1 / 100)) (seg r) < 0 := fun r hr => by
      have hr0 : 0 < r := lt_trans (by linarith [(hgb w.im).2.1]) hr.1
      have hn : ‖(⟨σ * r, w.im⟩ : ℂ)‖ ≤ 2 := by
        refine le_trans ?_ hw
        refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
        rw [sq_norm_eq_re_im, sq_norm_eq_re_im]
        simp only [mul_pow, hσ, one_mul]
        nlinarith [hr.2, sq_abs w.re]
      rw [hseg, hval _ hn]
      refine mul_neg_of_pos_of_neg (X.factor_pos 0) ((hsign _ (hre _ hn)).2.2 ?_)
      simp only [abs_mul, show |σ| = 1 by rw [← Real.sqrt_sq_eq_abs, hσ, Real.sqrt_one], one_mul]
      rw [abs_of_pos hr0]
      exact hr.1
    have hside := Canon.Alexander.subset_disc_or_compl c.chart
      (isPreconnected_Ioc.image seg hsc.continuousOn (s := Ioc (g w.im) |w.re|)) <|
        disjoint_left.2 fun v ⟨r, hr, hv⟩ hs => (hsn r hr).ne (hv ▸ hL.sectionFun_eq_zero v hs)
    have hwseg : X.chart 0 w ∈ seg '' Ioc (g w.im) |w.re| :=
      ⟨|w.re|, ⟨hgw, le_rfl⟩, congrArg (X.chart 0) (Complex.ext hσw.symm rfl)⟩
    obtain ⟨hz, hiff⟩ := hbranch σ hσ w.im hy4
    have hbcl : seg (g w.im) ∈ closure (seg '' Ioc (g w.im) |w.re|) :=
      image_closure_subset_closure_image hsc
        ⟨g w.im, (closure_Ioc hgw.ne).symm ▸ left_mem_Icc.2 hgw.le, rfl⟩
    rcases sq_eq_one_iff.1 hσ with rfl | rfl
    · -- right of the saddle
      rw [one_mul] at hσw
      have hw0 : ¬ w.re ≤ 0 := fun h => by
        linarith [hσw ▸ (show g w.im < |w.re| from hgw), (hgb w.im).2.1]
      refine iff_of_false (fun hm => ?_) fun hm => hw0 hm.2
      rcases hside with h | h
      · have hb : seg (g w.im) ∈ c.chart '' closedBall 0 1 := by
          rw [← ((isCompact_closedBall (0 : ℂ) 1).image c.chart.continuous).isClosed.closure_eq]
          exact closure_mono (h.trans (image_mono ball_subset_closedBall)) hbcl
        obtain ⟨u, hu, hu'⟩ := hb
        rcases (mem_closedBall_zero_iff.1 hu).lt_or_eq with h1 | h1
        · exact (hneg _ ⟨u, mem_ball_zero_iff.2 h1, hu'⟩).ne hz
        · exact hright (hiff.1 ⟨u, mem_sphere_zero_iff_norm.2 h1, hu'⟩)
      · exact disjoint_left.1 ((disjoint_image_iff c.chart.injective).2 disjoint_compl_right) hm
          (h hwseg)
    · -- left of the saddle
      have hw0 : w.re ≤ 0 := by rw [hσw]; linarith [abs_nonneg w.re]
      refine iff_of_true (image_mono ball_subset_closedBall
        (hside.resolve_right (fun h => ?_) hwseg)) ⟨hM.le, hw0⟩
      have hb : seg (g w.im) ∈ c.chart '' sphere 0 1 := hiff.2 hleft
      have hev : ∀ᶠ r in 𝓝[>] (g w.im), r ∈ Ioc (g w.im) |w.re| ∧ 0 < Λ (seg r) :=
        Filter.Eventually.and (Ioc_mem_nhdsGT hgw) ((continuousAt_const.eventually_lt
          (hΛ.continuous.comp hsc).continuousAt
          (hpos _ (image_mono sphere_subset_closedBall hb))).filter_mono nhdsWithin_le_nhds)
      obtain ⟨r, hr, hrΛ⟩ := hev.exists
      obtain ⟨u, hu, hu'⟩ := h (mem_image_of_mem _ hr)
      have h1 := hsn r hr
      rw [hfac, ← hu', c.chart.symm_apply_apply] at h1
      rw [← hu'] at hrΛ
      have hu1 : 1 < ‖u‖ := by simpa using hu
      linarith [mul_pos (show (0 : ℝ) < ‖u‖ ^ 2 - 1 by nlinarith) hrΛ]
  · have hgw := e0.1 hM
    have hy4 := hgy.resolve_right hgw.not_lt
    have hz : X.sectionFun (1 / 100) (-(1 / 100)) (X.chart 0 w) = 0 := by
      rw [hval w hw, hM, mul_zero]
    have hD : X.chart 0 w ∈ c.chart '' closedBall 0 1 ↔ X.chart 0 w ∈ c.chart '' sphere 0 1 :=
      ⟨fun h => hon _ hz (hpos _ h).ne', fun h => image_mono sphere_subset_closedBall h⟩
    rw [hD]
    rcases le_or_gt w.re 0 with h | h
    · refine iff_of_true ?_ ⟨hM.le, h⟩
      have hb := (hbranch (-1) (by norm_num) w.im hy4).2.2 hleft
      rwa [show (⟨-1 * g w.im, w.im⟩ : ℂ) = w from Complex.ext
        (by simp only; rw [← hgw, abs_of_nonpos h]; ring) rfl] at hb
    · refine iff_of_false (fun hb => hright ((hbranch 1 (by norm_num) w.im hy4).2.1 ?_))
        fun hm => h.not_ge hm.2
      rwa [show (⟨1 * g w.im, w.im⟩ : ℂ) = w from Complex.ext
        (by simp only; rw [← hgw, abs_of_pos h]; ring) rfl]
  · refine iff_of_false (fun h => ?_) fun hm => hM.not_ge hm.1
    obtain ⟨u, hu, hu'⟩ := h
    have h1 : 0 < X.sectionFun (1 / 100) (-(1 / 100)) (X.chart 0 w) := by
      rw [hval w hw]; exact mul_pos (X.factor_pos 0) hM
    rcases (mem_closedBall_zero_iff.1 hu).lt_or_eq with h' | h'
    · exact lt_asymm h1 (hneg _ ⟨u, mem_ball_zero_iff.2 h', hu'⟩)
    · exact h1.ne' (hL.sectionFun_eq_zero _ ⟨u, mem_sphere_zero_iff_norm.2 h', hu'⟩)

end HandleCalculus.Gamma4.SaddlePair

end
