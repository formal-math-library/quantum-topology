/-
Parts of discs of cobordisms reach the positive ends.
-/
import Canon.Lemmas.FurtherProofs.HolomorphicCurve.SimilarityPrinciple
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.CurveParts
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.EndGrowth

/-!
# Parts of discs reach the positive ends

There is a primitive of `dp ∧ dq` that vanishes on the cone of a cobordism.  By Stokes' theorem a
part of a disc that is bounded by points sent to zeros of this form has no area unless its covectors
are unbounded, and a disc has area on each open set.

## Main results

* `KnotContact.Cobordism.Disc.exists_fderiv_ne_zero`: discs are not constant on open sets.
* `KnotContact.Cobordism.exists_forall_reaches`: the parts reach the positive ends.
-/

open Set Metric Filter Topology Bornology
open scoped ContDiff RealInnerProductSpace
open KnotContact.Compactness (gradientSize)

noncomputable section

namespace KnotContact.Cobordism

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
  {C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁}

namespace Disc

variable (D : C.Disc) {z : ℂ}

theorem contDiffOn_upper : ContDiffOn ℝ ∞ D.toFun {z | 0 < z.im} :=
  D.isDisc.contDiffOn.mono (D.subset_puncturedHalf fun _ hz => hz)

theorem fibre_ne_zero_of_pos (hz : 0 < z.im) : (D.toFun z).2 ≠ 0 :=
  D.isDisc.fibre_ne_zero z (D.subset_puncturedHalf (M := {z | 0 < z.im}) (fun _ hz => hz) hz)

theorem holomorphic_of_pos (hz : 0 < z.im) :
    fderiv ℝ D.toFun z 1 + C.acs (D.toFun z) (fderiv ℝ D.toFun z Complex.I) = 0 := by
  have h := D.isDisc.holomorphic z
    (D.subset_puncturedHalf (M := {z | 0 < z.im}) (fun _ hz => hz) hz)
  rwa [Compactness.fderivWithin_upperHalf hz] at h

/-- The area form of a disc is nowhere negative, and it vanishes only with the derivative. -/
theorem liouvillePairing_nonneg (hz : 0 < z.im) :
    0 ≤ liouvillePairing (fderiv ℝ D.toFun z 1) (fderiv ℝ D.toFun z Complex.I) ∧
      (liouvillePairing (fderiv ℝ D.toFun z 1) (fderiv ℝ D.toFun z Complex.I) = 0 →
        fderiv ℝ D.toFun z = 0) := by
  have h1 := eq_neg_of_add_eq_zero_left (D.holomorphic_of_pos hz)
  set v := fderiv ℝ D.toFun z Complex.I with hv
  have h2 : liouvillePairing (fderiv ℝ D.toFun z 1) v =
      liouvillePairing v (C.acs (D.toFun z) v) := by
    simp [h1, liouvillePairing]
    ring
  have h3 := D.fibre_ne_zero_of_pos hz
  rw [h2]
  rcases eq_or_ne v 0 with h0 | h0
  · refine ⟨by simp [h0, liouvillePairing], fun _ => ContinuousLinearMap.ext fun w => ?_⟩
    have h4 : w = w.re • (1 : ℂ) + w.im • Complex.I := by simp
    rw [h4, map_add, map_smul, map_smul, h1, ← hv, h0]
    simp
  · exact ⟨(C.pairing_pos _ h3 v h0).le, fun h => ((C.pairing_pos _ h3 v h0).ne' h).elim⟩

/-- **Discs are not constant on open sets.** -/
theorem exists_fderiv_ne_zero {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty)
    (hU0 : ∀ z ∈ U, 0 < z.im) : ∃ z ∈ U, fderiv ℝ D.toFun z ≠ 0 := by
  by_contra! h0
  obtain ⟨z₀, hz₀⟩ := hne
  set H : Set ℂ := {z | 0 < z.im} with hH
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  set y := D.toFun z₀ with hy
  have hs := D.contDiffOn_upper
  have hne : ∀ z ∈ H, (D.toFun z).2 ≠ 0 := fun z => D.fibre_ne_zero_of_pos
  have h1 : H ⊆ {z | ∀ᶠ w in 𝓝 z, D.toFun w = y} := by
    refine (convex_halfSpace_im_gt 0).isPreconnected.subset_of_closure_inter_subset
      isOpen_setOfPred_eventually_nhds ⟨z₀, hU0 z₀ hz₀, ?_⟩ fun z hz => ?_
    · obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hU z₀ hz₀
      filter_upwards [ball_mem_nhds z₀ hε] with w hw
      exact isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball z₀ ε).isPreconnected
        (fun w hw => ((hs.contDiffAt (hHo.mem_nhds (hU0 w (hb hw)))).differentiableAt
          (by simp)).differentiableWithinAt) (fun w hw => h0 w (hb hw)) hw (mem_ball_self hε)
    · have h2 := HolomorphicCurve.eventually_eq_zero_or_ne (J := fun z => C.acs (D.toFun z))
        (h := fun z => D.toFun z - y) (C := 0) hHo ((C.contDiffOn.comp hs hne).of_le (by simp))
        (fun z hz => C.apply_apply _ (hne z hz)) ((hs.sub contDiffOn_const).of_le (by simp))
        (fun z hz => by rw [fderiv_sub_const, D.holomorphic_of_pos hz]; simp) hz.2
      rcases h2 with h2 | h2
      · exact h2.mono fun w hw => sub_eq_zero.1 hw
      · rw [eventually_nhdsWithin_iff] at h2
        obtain ⟨w, hw, hw'⟩ := ((mem_closure_iff_frequently.1 hz.1).and_eventually h2).exists
        by_contra h3
        exact hw' (fun h => h3 (h ▸ hw)) (sub_eq_zero.2 hw.self_of_nhds)
  have h2 : Tendsto (fun t : ℝ => (t : ℂ) * Complex.I) atTop (cobounded ℂ ⊓ 𝓟 upperHalf) :=
    tendsto_inf.2 ⟨tendsto_norm_atTop_iff_cobounded.1 (by simpa using tendsto_abs_atTop_atTop),
      tendsto_principal.2 ((eventually_ge_atTop 0).mono fun t ht => by simpa [upperHalf] using ht)⟩
  have h3 := (D.tendsto_norm_infinity.comp h2).eventually_gt_atTop ‖y.2‖
  obtain ⟨t, ht, ht'⟩ := (h3.and (eventually_gt_atTop 0)).exists
  have h4 := (h1 (show 0 < ((t : ℂ) * Complex.I).im by simpa using ht')).self_of_nhds
  rw [Function.comp_apply, h4] at ht
  exact ht.false

/-- A function that vanishes along the frontier of a part of a disc, with the covectors and on the
boundary, is small off compact subsets. -/
theorem isCompact_setOf_le {M : Set ℂ} (hM0 : ∀ z ∈ M, 0 < z.im) {r : ℝ}
    (hr : ∀ z ∈ M, ‖(D.toFun z).2‖ < r) {f : Phase → ℝ} (hf : Continuous f) {B : ℝ}
    (h0 : ∀ x, 0 ≤ f x) (hB : ∀ x, f x ≤ B * ‖x.2‖ ^ 2)
    (hL : ∀ x ∈ conormalCone K₀ ∪ fibreCone p₀, f x = 0)
    (hfr : ∀ z ∈ frontier M, 0 < z.im → f (D.toFun z) = 0) {ε : ℝ} (hε : 0 < ε) :
    IsCompact {z ∈ M | ε ≤ f (D.toFun z)} := by
  refine isCompact_of_isClosed_isBounded (isClosed_of_closure_subset fun a ha => ?_)
    ((D.isBounded_of_norm_lt hM0 hr).subset fun z hz => hz.1)
  have haM : a ∈ closure M := closure_mono (fun z hz => hz.1) ha
  have h1 (b : ℝ) (h : Tendsto (fun z => f (D.toFun z)) (𝓝[M] a) (𝓝 b)) : ε ≤ b := by
    by_contra! hb
    have h2 := eventually_nhdsWithin_iff.1 (h.eventually_lt_const hb)
    obtain ⟨z, hz, hz'⟩ := ((mem_closure_iff_frequently.1 ha).and_eventually h2).exists
    exact (hz' hz.1).not_ge hz.2
  have hMp := D.subset_puncturedHalf hM0
  have h2 (hap : a ∈ puncturedHalf D.puncture) : ε ≤ f (D.toFun a) := h1 _
    (hf.continuousAt.tendsto.comp ((D.isDisc.contDiffOn.continuousOn a hap).mono hMp))
  rcases (D.exists_isBigO_of_mem_closure hM0 hr haM).2 with hap | h3
  · refine ⟨by_contra fun h => hε.not_ge ((h2 hap).trans_eq ?_), h2 hap⟩
    rcases hap.1.eq_or_lt with h4 | h4
    · have h5 : a = (a.re : ℂ) := Complex.ext rfl h4.symm
      rw [h5] at hap ⊢
      exact hL _ (D.isDisc.boundary _ fun i hi => hap.2 i (congrArg _ hi))
    · exact hfr a ⟨haM, fun h' => h (interior_subset h')⟩ h4
  · refine (hε.not_ge (h1 0 (squeeze_zero (fun z => h0 _) (fun z => hB _) ?_))).elim
    simpa using (h3.pow 2).const_mul B

end Disc

/-- **Parts of discs reach the positive ends.**  Off a set `Z` that contains the cone of a
cobordism, and that is the fibre near the point, each part of a disc that is bounded by points sent
into `Z` comes arbitrarily near a positive end. -/
theorem exists_forall_reaches (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁) (hp : ∀ s, K₀ 0 s ≠ p₀) :
    ∃ Z : Set Phase, conormalCone K₀ ∪ fibreCone p₀ ⊆ Z ∧ (∀ x ∈ closure Z, x.2 ≠ 0 → x ∈ Z) ∧
      (∃ ε > 0, ∀ x ∈ Z, ‖x.1 - p₀‖ < ε → x.1 = p₀) ∧ ∀ D : C.Disc,
        (∀ U : Set ℂ, IsOpen U → U.Nonempty → (∀ z ∈ U, 0 < z.im) → ∃ z ∈ U, D.toFun z ∉ Z) ∧
        ∀ M : Set ℂ, IsOpen M → M.Nonempty → (∀ z ∈ M, 0 < z.im ∧ D.toFun z ∉ Z) →
          (∀ z ∈ frontier M, 0 < z.im → D.toFun z ∈ Z) → ∀ r : ℝ, ∃ z ∈ M, r ≤ ‖(D.toFun z).2‖ := by
  obtain ⟨X, hX, hXc, hXL⟩ := exists_radialField hp
  have hd := contDiff_formSize hX
  have hd0 (x : Phase) : 0 ≤ formSize X x := by
    unfold formSize
    positivity
  have hL : ∀ x ∈ conormalCone K₀ ∪ fibreCone p₀, x.2 ≠ 0 ∧ formSize X x = 0 := fun x hx => by
    have hx0 : x.2 ≠ 0 := by
      rcases hx with hx | hx
      exacts [hx.1, hx.2]
    obtain ⟨h1, h2⟩ := hXL x hx
    exact ⟨hx0, (formSize_eq_zero_iff hx0).2 ⟨ext_inner_right ℝ fun w => by
      rw [inner_formCovector, h2, sub_self, inner_zero_left], h1⟩⟩
  refine ⟨{x | x.2 ≠ 0 ∧ formSize X x = 0}, hL, fun x hx hx0 => ⟨hx0, closure_minimal
    (fun y hy => hy.2) (isClosed_eq hd.continuous continuous_const) hx⟩, ?_,
    fun D => ⟨fun U hU hne hU0 => ?_, fun M hM hne hM0 hfr r => ?_⟩⟩
  · have h1 : HasFDerivAt X (ContinuousLinearMap.id ℝ Space) p₀ := by
      refine (hX.differentiable (by simp) p₀).hasFDerivAt.congr_fderiv
        (ContinuousLinearMap.ext fun v => ext_inner_left ℝ fun w => ?_)
      rcases eq_or_ne w 0 with rfl | hw
      · simp
      · exact (hXL (p₀, w) (.inr ⟨rfl, hw⟩)).2 v
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 (h1.isLittleO.bound one_half_pos)
    refine ⟨ε, hε, fun x hx hx' => ?_⟩
    have h3 := h2 (y := x.1) (by rwa [dist_eq_norm])
    rw [((formSize_eq_zero_iff hx.1).1 hx.2).2, (hXL (p₀, x.2) (.inr ⟨rfl, hx.1⟩)).1, sub_zero,
      zero_sub, norm_neg, ContinuousLinearMap.id_apply] at h3
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))
  · by_contra! h
    obtain ⟨z, hz, hz0⟩ := D.exists_fderiv_ne_zero hU hne hU0
    exact hz0 ((D.liouvillePairing_nonneg (hU0 z hz)).2
      (liouvillePairing_eq_zero_of_formSize hX hU (D.contDiffOn_upper.mono hU0) h hz))
  · by_contra! hr
    have hM1 : ∀ z ∈ M, 0 < z.im := fun z hz => (hM0 z hz).1
    obtain ⟨B, hB⟩ := exists_formSize_bounds hX hXc
    obtain ⟨z, hz, hz0⟩ := D.exists_fderiv_ne_zero hM hne hM1
    refine hz0 ((D.liouvillePairing_nonneg (hM1 z hz)).2 (liouvillePairing_eq_zero_of_isCompact hX
      hXc hM (D.contDiffOn_upper.mono hM1) (fun z hz => (hd0 _).lt_of_ne' fun h => (hM0 z hz).2
        ⟨D.fibre_ne_zero_of_pos (hM1 z hz), h⟩)
      (fun ε hε => D.isCompact_setOf_le hM1 hr hd.continuous hd0 (fun x => (hB x).1)
        (fun x hx => (hL x hx).2) (fun z hz hz' => (hfr z hz hz').2) hε) (fun z hz v hv => ?_)
      (D.integrableOn_of_norm_lt hM hM1 hr) (fun z hz => (D.liouvillePairing_nonneg (hM1 z hz)).1)
      hz))
    have h1 := (ContinuousLinearMap.fst ℝ Space Space).comp (fderiv ℝ D.toFun z) |>.le_opNorm v
    have h2 := (ContinuousLinearMap.snd ℝ Space Space).comp (fderiv ℝ D.toFun z) |>.le_opNorm v
    rw [hv, mul_one] at h1 h2
    have h3 : 0 < ‖(D.toFun z).2‖ := norm_pos_iff.2 (D.fibre_ne_zero_of_pos (hM1 z hz))
    rw [gradientSize, Compactness.fderivWithin_upperHalf (hM1 z hz)]
    refine ⟨h1.trans (le_add_of_nonneg_right (by positivity)), h2.trans ?_⟩
    rw [mul_add, mul_inv_cancel_left₀ h3.ne']
    exact le_add_of_nonneg_left (by positivity)

end KnotContact.Cobordism

end
