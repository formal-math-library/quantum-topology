/-
Pieces of pages of Lefschetz functions.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.RadialFlow
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Pieces of pages of Lefschetz functions

The points of a page of a Lefschetz function which come from a critical point under a radial flow
form a circle.  It does not cut a piece off the page that stays away from the binding.

## Main result

* `FurtherProofs.ContactClass.IsRadialFlow.exists_mem_closure_eq_zero`.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace FurtherProofs.ContactClass.IsRadialFlow

variable {V : Type*} [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V] {ρ : V → ℝ} {c : ℝ} {F : V → ℂ}
  {C : Finset V} {Θ : ℝ → V → V}

/-- **First exit.**  On a piece of a page, open in the page, the norm of `F` has no minimum. -/
theorem not_isMinOn (h : IsRadialFlow ρ c F C Θ) (hρ : Continuous ρ)
    (hF : IsLefschetzFunction ρ c F C) {w : ℂ} {Q : Set V} {y : V} (hy : ρ y = c) (hFy : F y ≠ 0)
    (hray : F y * ‖w‖ = ‖F y‖ * w)
    (hQ : ∀ᶠ z in 𝓝 y, ρ z = c → F z * ‖w‖ = ‖F z‖ * w → z ∈ Q) :
    ¬IsMinOn (fun z => ‖F z‖) Q y := fun hmin => by
  refine hF.not_isLocalMaxOn y (fun hyC => (hF.lt y hyC).ne hy) hy.le ?_
  obtain ⟨U, hU, hWU, hmul⟩ := h.exists_isOpen
  have hΘ := h.contMDiff.continuous
  -- the orbits between a point near `y` and the boundary stay near the domain
  have hnear : ∀ᶠ q : ℝ × V in 𝓝 0 ×ˢ 𝓝 y, Θ q.1 q.2 ∈ U := by
    rw [← nhds_prod_eq]
    refine hΘ.continuousAt.eventually_mem (hU.mem_nhds ?_)
    simpa [h.map_zero] using hWU hy.le
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 hnear
  obtain ⟨ε, hε, hεpa⟩ := Metric.eventually_nhds_iff.1 hpa
  refine eventually_nhdsWithin_iff.2 ?_
  filter_upwards [h.eventually_exists_apply_eq hρ hy hFy hQ hε, hpb]
    with x ⟨t, htε, htc, htQ⟩ hx hxF
  rw [mem_preimage, mem_singleton_iff] at hxF
  by_contra! hlt
  rw [hy] at hlt
  have ht : t < 0 := by
    by_contra! hle
    have h1 := h.apply_le hρ htc.le (neg_nonpos.2 hle)
    rw [← h.map_add, neg_add_cancel, h.map_zero] at h1
    exact hlt.not_ge h1
  obtain ⟨a, ha, hFa, hlta⟩ := hmul x t ht.le fun s hs => hab (hεpa (by
    rw [Real.dist_eq, sub_zero, abs_of_nonpos hs.2]
    linarith [hs.1, neg_abs_le t])) hx
  have ha1 : 1 < a := hlta ht (fun hxC => hlt.not_gt (hF.lt x hxC)) (by rwa [hxF])
  rw [hxF] at hFa
  have h0 : F (Θ t x) ≠ 0 := fun h0 => hFy (by rw [hFa, h0, mul_zero])
  have h1 := hmin (htQ htc (by
    have h2 : (a : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans ha1).ne'
    refine mul_left_cancel₀ h2 ?_
    rw [← mul_assoc, ← hFa, hray, hFa, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (zero_le_one.trans ha)]
    push_cast
    ring))
  change ‖F y‖ ≤ ‖F (Θ t x)‖ at h1
  rw [hFa, norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans ha)] at h1
  exact h1.not_gt (lt_mul_of_one_lt_left (norm_pos_iff.2 h0) ha1)

/-- **No circle of vanishing cuts a piece off a page.**  A piece of the page of a critical point,
open in the page and closed in the page up to the points which come from the critical point,
reaches the zeros of `F`. -/
theorem exists_mem_closure_eq_zero [T2Space V]
    (h : IsRadialFlow ρ c F C Θ) (hc : IsCompact {x | ρ x ≤ c})
    (hρ : Continuous ρ) (hF : IsLefschetzFunction ρ c F C)
    {p : V} (hp : p ∈ C) {Q : Set V} (hne : Q.Nonempty) (hQc : ∀ y ∈ Q, ρ y = c)
    (hQray : ∀ y ∈ Q, F y * ‖F p‖ = ‖F y‖ * F p)
    (hQS : ∀ y ∈ Q, ¬Tendsto (fun t => Θ t y) atBot (𝓝 p))
    (hopen : ∀ y ∈ Q, ∀ᶠ z in 𝓝 y, ρ z = c → F z * ‖F p‖ = ‖F z‖ * F p → z ∈ Q)
    (hclosed : ∀ y ∈ closure Q, F y ≠ 0 → ¬Tendsto (fun t => Θ t y) atBot (𝓝 p) → y ∈ Q) :
    ∃ y ∈ closure Q, F y = 0 := by
  by_contra! hno
  have hFc := hF.contMDiff.continuous
  have hΘ := h.contMDiff.continuous
  have hp0 := norm_pos_iff.2 (Complex.slitPlane_ne_zero (hF.mem_slitPlane p hp))
  have hclc : ∀ y ∈ closure Q, ρ y = c := fun y hy =>
    closure_minimal (fun z hz => hQc z hz) (isClosed_eq hρ continuous_const) hy
  have hlevel : ∀ y, ρ y = c → y ∉ C := fun y hy hyC => (hF.lt y hyC).ne hy
  -- the values on the piece are larger than the critical value
  have hlt : ∀ y ∈ closure Q, ‖F p‖ < ‖F y‖ := by
    obtain ⟨y₀, hy₀, hmin⟩ := (hc.of_isClosed_subset isClosed_closure fun y hy =>
      (hclc y hy).le).exists_isMinOn hne.closure hFc.norm.continuousOn
    have hy₀S : Tendsto (fun t => Θ t y₀) atBot (𝓝 p) := by
      by_contra hS
      have hy₀Q := hclosed y₀ hy₀ (hno y₀ hy₀) hS
      exact h.not_isMinOn hρ hF (hQc _ hy₀Q) (hno y₀ hy₀) (hQray _ hy₀Q) (hopen _ hy₀Q)
        (hmin.on_subset subset_closure)
    exact fun y hy => (h.norm_lt_of_tendsto hρ hFc (hclc _ hy₀).le (hlevel _ (hclc _ hy₀))
      (hno _ hy₀) hy₀S).trans_le (hmin hy)
  -- the critical fibre off the critical point, and its part beneath the piece
  set Z : Set V := {x | ρ x ≤ c ∧ F x = F p ∧ x ≠ p} with hZdef
  have hZC : ∀ x ∈ Z, x ∉ C := fun x hx hxC =>
    hx.2.2 (hF.eq_of_mul_norm_eq hp hxC (by rw [hx.2.1, mul_comm]))
  have hZ0 : ∀ x ∈ Z, F x ≠ 0 := fun x hx => by
    rw [hx.2.1]
    exact norm_pos_iff.1 hp0
  have hback : ∀ t x, Θ (-t) (Θ t x) = x := fun t x => by
    rw [← h.map_add, neg_add_cancel, h.map_zero]
  have hray : ∀ x ∈ Z, ∀ t, ρ (Θ t x) ≤ c → F (Θ t x) * ‖F p‖ = ‖F (Θ t x)‖ * F p :=
    fun x hx t htc => by
      rcases le_total t 0 with ht | ht
      · have h1 := h.apply_mul_norm hρ hx.1 ht
        rwa [hx.2.1] at h1
      · have h1 := h.apply_mul_norm hρ htc (neg_nonpos.2 ht)
        rw [hback, hx.2.1] at h1
        rw [mul_comm, ← h1, mul_comm]
  have hne0 : ∀ x ∈ Z, ∀ t, ρ (Θ t x) ≤ c → F (Θ t x) ≠ 0 := fun x hx t htc h0 => hZ0 x hx <| by
    have := h.fixed _ htc (Or.inr h0) (-t)
    rw [hback] at this
    rwa [this]
  set R : Set V := {x | x ∈ Z ∧ ∃ t, Θ t x ∈ Q} with hRdef
  have hRopen : ∀ x ∈ R, ∀ᶠ z in 𝓝 x, z ∈ Z → z ∈ R := by
    rintro x ⟨hx, t, ht⟩
    have h1 : Continuous fun z => Θ t z := hΘ.comp (by fun_prop : Continuous fun z : V => (t, z))
    filter_upwards [h1.continuousAt.eventually (h.eventually_exists_apply_eq hρ (hQc _ ht)
      (hno _ (subset_closure ht)) (hopen _ ht) one_pos)] with z ⟨s, _, hsc, hsQ⟩ hz
    rw [← h.map_add] at hsc hsQ
    exact ⟨hz, s + t, hsQ hsc (hray z hz _ hsc.le)⟩
  have hRcl : ∀ x ∈ closure R, ρ x ≤ c ∧ F x = F p := fun x hx =>
    closure_minimal (s := R) (t := {x | ρ x ≤ c} ∩ {x | F x = F p}) (fun z hz => ⟨hz.1.1, hz.1.2.1⟩)
      ((isClosed_le hρ continuous_const).inter (isClosed_eq hFc continuous_const)) hx
  have hRclosed : ∀ x ∈ closure R, x ≠ p → x ∈ R := fun x hx hxp => by
    have hxZ : x ∈ Z := ⟨(hRcl x hx).1, (hRcl x hx).2, hxp⟩
    obtain ⟨t, ht, htc⟩ := h.exists_apply_eq_level hc hρ hF hp hxZ.1 hxZ.2.1 hxp
    have h0 := hne0 x hxZ t htc.le
    have h1 : Θ t x ∈ closure Q := mem_closure_iff_nhds.2 fun N hN => by
      have h2 : Continuous fun z => Θ t z := hΘ.comp (by fun_prop : Continuous fun z : V => (t, z))
      obtain ⟨z, ⟨s, -, hsc, hsN⟩, hzZ, r, hr⟩ := mem_closure_iff_nhds.1 hx _
        (h2.continuousAt.eventually (h.eventually_exists_apply_eq hρ htc h0 hN one_pos))
      rw [← h.map_add] at hsc hsN
      rw [h.eq_of_apply_eq hρ hsc (hQc _ hr) (hne0 z hzZ _ hsc.le)] at hsN
      exact ⟨_, hsN, hr⟩
    refine ⟨hxZ, t, hclosed _ h1 h0 fun hS => ?_⟩
    refine (h.norm_lt_of_tendsto (p := p) hρ hFc hxZ.1 (hZC x hxZ) (hZ0 x hxZ) ?_).ne
      (by rw [hxZ.2.1])
    refine (hS.comp (tendsto_atBot_add_const_right _ (-t) tendsto_id)).congr fun s => ?_
    simp only [Function.comp_apply, id, ← h.map_add, neg_add_cancel_right]
  have hRlt : ∀ x ∈ R, ρ x < c := fun x hx => hx.1.1.lt_of_ne fun h1 => by
    obtain ⟨t, ht⟩ := hx.2
    have h2 : Θ 0 x = x := h.map_zero x
    rw [← h.eq_of_apply_eq hρ (s := 0) (by rwa [h2]) (hQc _ ht)
      (by rw [h2]; exact hZ0 x hx.1), h2] at ht
    exact (hlt x (subset_closure ht)).ne (by rw [hx.1.2.1])
  have hRne : R.Nonempty := by
    obtain ⟨q, hq⟩ := hne
    obtain ⟨t, ht, htF⟩ := h.exists_apply_eq hc hρ hF hp (hQc q hq).le (hQray q hq)
      (hlt q (subset_closure hq)) (hQS q hq)
    refine ⟨Θ t q, ⟨h.apply_le hρ (hQc q hq).le ht, htF, fun h1 => ?_⟩, -t, by rwa [hback]⟩
    have h2 := hback t q
    rw [h1, h.fixed p (hF.lt p hp).le (Or.inl hp)] at h2
    exact hlevel q (hQc q hq) (h2 ▸ hp)
  -- the maximum of `ρ` on this part
  obtain ⟨x₀, hx₀, hmax⟩ := (hc.of_isClosed_subset isClosed_closure fun y hy =>
    (hRcl y hy).1).exists_isMaxOn hRne.closure hρ.continuousOn
  by_cases hx₀p : x₀ = p
  · obtain ⟨φ, -, hpφ, hφp, hφF, hmax₁, hmax₂⟩ := hF.exists_chart p hp
    have hφ0 : φ.symm 0 = p := by rw [← hφp, φ.left_inv hpφ]
    have h0φ : (0 : ℂ × ℂ) ∈ φ.target := hφp ▸ φ.map_source hpφ
    have hρφ : ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), ρ (φ.symm z) < c :=
      (hρ.continuousAt.comp (φ.continuousAt_symm h0φ)).eventually
        (gt_mem_nhds (show ρ (φ.symm 0) < c by rw [hφ0]; exact hF.lt p hp))
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
      ((φ.open_target.eventually_mem h0φ).and hρφ)
    -- each axis off the critical point lies in the part or misses it
    have haxis : ∀ e : ℂ → ℂ × ℂ, Continuous e → (∀ w, ‖e w‖ = ‖w‖) → (∀ w, (e w).1 * (e w).2 = 0) →
        (∃ w, w ≠ 0 ∧ ‖w‖ < r ∧ φ.symm (e w) ∈ R) →
          ∀ w, w ≠ 0 → ‖w‖ < r → φ.symm (e w) ∈ R := by
      rintro e he henorm hemul ⟨w₀, hw₀, hw₀r, hw₀R⟩ w hw hwr
      have hein : ∀ w, ‖w‖ < r → e w ∈ Metric.ball 0 r := fun w hw => by
        rwa [mem_ball_zero_iff, henorm]
      have hZ : ∀ w, w ≠ 0 → ‖w‖ < r → φ.symm (e w) ∈ Z := fun w hw hwr => by
        have h1 := hball _ (hein w hwr)
        refine ⟨h1.2.le, ?_, fun h2 => hw ?_⟩
        · rw [hφF _ (φ.map_target h1.1), φ.right_inv h1.1, hemul, Complex.exp_zero, mul_one]
        · rw [← norm_eq_zero, ← henorm, ← φ.right_inv h1.1, h2, hφp, norm_zero]
      have hconn : IsPreconnected ((fun q : ℝ × ℂ => φ.symm (e (q.1 • q.2))) ''
          (Ioo 0 r ×ˢ Metric.sphere 0 1)) := by
        refine (isPreconnected_Ioo.prod (isPreconnected_sphere (by simp) 0 1)).image _ ?_
        refine φ.continuousOn_symm.comp (by fun_prop) fun q hq => ?_
        refine (hball _ (hein _ ?_)).1
        rw [norm_smul, mem_sphere_zero_iff_norm.1 hq.2, mul_one, Real.norm_of_nonneg hq.1.1.le]
        exact hq.1.2
      have hpolar : ∀ w, w ≠ 0 → ‖w‖ < r → φ.symm (e w) ∈
          (fun q : ℝ × ℂ => φ.symm (e (q.1 • q.2))) '' (Ioo 0 r ×ˢ Metric.sphere 0 1) :=
        fun w hw hwr => ⟨(‖w‖, ‖w‖⁻¹ • w), ⟨⟨norm_pos_iff.2 hw, hwr⟩, by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]⟩, by
          simp only [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hw), one_smul]⟩
      have hpolar' : ∀ x ∈ (fun q : ℝ × ℂ => φ.symm (e (q.1 • q.2))) ''
          (Ioo 0 r ×ˢ Metric.sphere 0 1), x ∈ Z := by
        rintro _ ⟨q, hq, rfl⟩
        refine hZ _ (smul_ne_zero hq.1.1.ne' (Metric.ne_of_mem_sphere hq.2 one_ne_zero)) ?_
        rw [norm_smul, mem_sphere_zero_iff_norm.1 hq.2, mul_one, Real.norm_of_nonneg hq.1.1.le]
        exact hq.1.2
      rcases isPreconnected_iff_subset_of_disjoint.1 hconn (interior {x | x ∈ Z → x ∈ R})
        (closure R)ᶜ isOpen_interior isClosed_closure.isOpen_compl (fun x hx => by
          by_cases h1 : x ∈ closure R
          · exact Or.inl (mem_interior_iff_mem_nhds.2 (hRopen x (hRclosed x h1 (hpolar' x hx).2.2)))
          · exact Or.inr h1) (eq_empty_of_forall_notMem fun x hx =>
            hx.2.2 (subset_closure (interior_subset hx.2.1 (hpolar' x hx.1)))) with h1 | h1
      · exact interior_subset (h1 (hpolar w hw hwr)) (hZ w hw hwr)
      · exact (h1 (hpolar w₀ hw₀ hw₀r) (subset_closure hw₀R)).elim
    have hmaxp : ∀ x ∈ R, ρ x ≤ ρ p := fun x hx => by
      rw [← hx₀p]
      exact hmax (subset_closure hx)
    -- so `ρ` has a local maximum on an axis
    have haxis' : ∀ e : ℂ → ℂ × ℂ, Continuous e → (∀ w, ‖e w‖ = ‖w‖) →
        (∀ w, (e w).1 * (e w).2 = 0) → (∃ w, w ≠ 0 ∧ ‖w‖ < r ∧ φ.symm (e w) ∈ R) →
          IsLocalMaxOn ρ {x ∈ φ.source | ∃ w, φ x = e w} p := fun e he henorm hemul hw => by
      refine eventually_nhdsWithin_iff.2 ?_
      have h1 : ∀ᶠ x in 𝓝 p, φ x ∈ Metric.ball 0 r :=
        (φ.continuousAt hpφ).eventually_mem (by rw [hφp]; exact Metric.ball_mem_nhds 0 hr)
      filter_upwards [h1] with x hx hx'
      obtain ⟨hxφ, w, hxw⟩ := hx'
      by_cases hw0 : w = 0
      · rw [← φ.left_inv hxφ, hxw, hw0, norm_eq_zero.1 ((henorm 0).trans norm_zero), hφ0]
      · refine hmaxp _ ?_
        rw [← φ.left_inv hxφ, hxw]
        exact haxis e he henorm hemul hw w hw0 (by rwa [hxw, mem_ball_zero_iff, henorm] at hx)
    -- a point of the part near the critical point
    have hr1 : 0 < min r 1 := lt_min hr one_pos
    obtain ⟨x, hx, hxR⟩ := mem_closure_iff_nhds.1 (hx₀p ▸ hx₀) _
      (inter_mem (φ.open_source.mem_nhds hpφ) ((φ.continuousAt hpφ).preimage_mem_nhds
        (by rw [hφp]; exact Metric.ball_mem_nhds 0 hr1)))
    have hxn := mem_ball_zero_iff.1 hx.2
    have hx1 : ‖(φ x).1‖ < min r 1 := (norm_fst_le _).trans_lt hxn
    have hx2 : ‖(φ x).2‖ < min r 1 := (norm_snd_le _).trans_lt hxn
    have hmul0 : (φ x).1 * (φ x).2 = 0 := by
      have h1 := hφF x hx.1
      rw [hxR.1.2.1] at h1
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1
        (mul_left_cancel₀ (norm_pos_iff.1 hp0) (h1.symm.trans (mul_one _).symm))
      have h2 : ‖(φ x).1 * (φ x).2‖ < 1 := by
        rw [norm_mul]
        exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (hx1.trans_le (min_le_right _ _))
          (hx2.le.trans (min_le_right _ _))
      rw [hk] at h2 ⊢
      have h3 : k = 0 := by
        by_contra hk0
        have h4 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_intCast,
          Complex.norm_ofNat, Real.norm_of_nonneg Real.pi_pos.le] at h2
        nlinarith [Real.two_le_pi]
      simp [h3]
    have hφx0 : φ x ≠ 0 := fun h1 => hxR.1.2.2 (by rw [← φ.left_inv hx.1, h1, hφ0])
    rcases mul_eq_zero.1 hmul0 with h1 | h1
    · have h2 : φ x = (0, (φ x).2) := Prod.ext h1 rfl
      refine hmax₁ ((haxis' (fun w => (0, w)) (by fun_prop) (fun w => by simp [Prod.norm_def])
        (fun w => zero_mul w) ⟨(φ x).2, fun h3 => hφx0 (by rw [h2, h3]; rfl),
          hx2.trans_le (min_le_left _ _), by rwa [← h2, φ.left_inv hx.1]⟩).on_subset ?_)
      exact fun y hy => ⟨hy.1, (φ y).2, Prod.ext hy.2 rfl⟩
    · have h2 : φ x = ((φ x).1, 0) := Prod.ext rfl h1
      refine hmax₂ ((haxis' (fun w => (w, 0)) (by fun_prop) (fun w => by simp [Prod.norm_def])
        (fun w => mul_zero w) ⟨(φ x).1, fun h3 => hφx0 (by rw [h2, h3]; rfl),
          hx1.trans_le (min_le_left _ _), by rwa [← h2, φ.left_inv hx.1]⟩).on_subset ?_)
      exact fun y hy => ⟨hy.1, (φ y).1, Prod.ext rfl hy.2⟩
  · have hx₀R := hRclosed x₀ hx₀ hx₀p
    refine hF.not_isLocalMaxOn x₀ (hZC _ hx₀R.1) hx₀R.1.1 (eventually_nhdsWithin_iff.2 ?_)
    filter_upwards [hRopen _ hx₀R, hρ.continuousAt.eventually (gt_mem_nhds (hRlt _ hx₀R)),
      isOpen_ne.mem_nhds hx₀p] with z hz hzc hzp hzF
    exact hmax (subset_closure (hz ⟨hzc.le, hzF.trans hx₀R.1.2.1, hzp⟩))

end FurtherProofs.ContactClass.IsRadialFlow
