/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Weld

/-!
# Room around the coupons of a ribbon graph

Thin slabs around the squares of the coupons of a ribbon graph are embedded and disjoint, and meet
its arcs only near attached ends.

## Main definitions

* `FurtherTheorems.GraphHQFT.Thickening.slab`: the slab around the unit square.
* `FurtherTheorems.GraphHQFT.Thickening.CouponRoom`: the slabs are embedded and disjoint.

## Main results

* `FurtherTheorems.GraphHQFT.Thickening.eventually_couponRoom`: there is room around the coupons.
* `FurtherTheorems.GraphHQFT.Thickening.eventually_couponRoom_arc`: how the arcs leave the slabs.
-/

open Set Filter Function Topology RibbonGraphB
open scoped Manifold

noncomputable section

namespace FurtherTheorems.GraphHQFT.Thickening

open FurtherTheory.GraphHQFT (RibbonGraph IsThick within joint)
open FieldTheoryResults.SurgeryHQFT (box)

/-- The slab around the unit square. -/
def slab (δ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | rim (shadow p) ≤ δ ∧ |p.2.2| ≤ δ}

theorem isClosed_slab (δ : ℝ) : IsClosed (slab δ) :=
  (isClosed_le (continuous_rim.comp shadow.continuous) continuous_const).inter
    (isClosed_le (f := fun p : ℝ × ℝ × ℝ => |p.2.2|) (by fun_prop) continuous_const)

theorem mem_thickening_of_rim_lt {p : ℝ × ℝ × ℝ} {r : ℝ} (h₁ : rim (shadow p) < r)
    (h₂ : |p.2.2| < r) : p ∈ Metric.thickening r (sheet '' unitSquare) := by
  refine Metric.mem_thickening_iff.2 ⟨sheet (clip p.1, clip p.2.1),
    mem_image_of_mem _ ⟨clip_mem _, clip_mem _⟩, ?_⟩
  have h₃ := max_lt_iff.1 h₁
  exact max_lt h₃.1 (max_lt h₃.2 (by simpa [Real.dist_eq] using h₂))

theorem isCompact_slab (δ : ℝ) : IsCompact (slab δ) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_slab δ)
    (((isCompact_unitSquare.image sheet.continuous).isBounded.thickening (δ := δ + 1)).subset
      fun p hp => mem_thickening_of_rim_lt ?_ ?_)
  · linarith [hp.1]
  · linarith [hp.2]

theorem slab_mono {δ δ' : ℝ} (h : δ ≤ δ') : slab δ ⊆ slab δ' :=
  fun _ hp => ⟨hp.1.trans h, hp.2.trans h⟩

/-- Thin slabs lie in a given neighbourhood of the square. -/
theorem eventually_slab_subset {N : Set (ℝ × ℝ × ℝ)} (hN : IsOpen N) (h : sheet '' unitSquare ⊆ N) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), slab δ ⊆ N := by
  obtain ⟨r, hr, hrN⟩ :=
    (isCompact_unitSquare.image sheet.continuous).exists_thickening_subset_open hN h
  filter_upwards [Ioo_mem_nhdsGT hr] with δ hδ p hp
  exact hrN (mem_thickening_of_rim_lt (hp.1.trans_lt hδ.2) (hp.2.trans_lt hδ.2))

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)

/-- The slabs of thickness `δ` around the coupons are embedded and disjoint. -/
structure CouponRoom (δ : ℝ) : Prop where
  continuousOn : ∀ c, ContinuousOn (Γ.coupon c) (slab δ)
  injOn : ∀ c, InjOn (Γ.coupon c) (slab δ)
  disjoint : ∀ c c', c ≠ c' → Disjoint (Γ.coupon c '' slab δ) (Γ.coupon c' '' slab δ)
  isOpen_image : ∀ c N, IsOpen N → N ⊆ slab δ → IsOpen (Γ.coupon c '' N)
  notMem_boundary : ∀ c, ∀ p ∈ slab δ, Γ.coupon c p ∉ (𝓡∂ (2 + 1)).boundary W.W

theorem square_subset_box : sheet '' unitSquare ⊆ box := by
  rintro _ ⟨x, hx, rfl⟩
  exact sheet_mem_box hx

/-- **There is room around the coupons.** -/
theorem eventually_couponRoom : ∀ᶠ δ in 𝓝[>] (0 : ℝ), CouponRoom Γ δ := by
  let χ : ∀ c, ThickChart ∅ (Γ.coupon c) := fun c => (nonempty_thickChart (Γ.isThick_coupon c)).some
  have hχ : ∀ c, sheet '' unitSquare ⊆ (χ c).dom :=
    fun c => square_subset_box.trans (χ c).box_subset
  have hc : ∀ c, ContinuousOn (Γ.coupon c) (χ c).dom := fun c => by
    simpa [within_empty] using (χ c).continuousOn
  have h₁ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ c, slab δ ⊆ (χ c).dom :=
    eventually_all.2 fun c => eventually_slab_subset (χ c).isOpen_dom (hχ c)
  have h₂ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ c c', c ≠ c' →
      Disjoint (Γ.coupon c '' slab δ) (Γ.coupon c' '' slab δ) := by
    refine eventually_all.2 fun c => eventually_all.2 fun c' => ?_
    by_cases hcc : c = c'
    · exact Eventually.of_forall fun _ h => absurd hcc h
    have hK : ∀ c, IsCompact (Γ.coupon c '' (sheet '' unitSquare)) := fun c =>
      (isCompact_unitSquare.image sheet.continuous).image_of_continuousOn ((hc c).mono (hχ c))
    obtain ⟨U, V, hU, hV, hcU, hcV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact (hK c) (hK c')
      ((Γ.coupon_disjoint c c' hcc).mono (image_mono square_subset_box)
        (image_mono square_subset_box))
    filter_upwards [eventually_slab_subset ((hc c).isOpen_inter_preimage (χ c).isOpen_dom hU)
      (fun p hp => ⟨hχ c hp, hcU (mem_image_of_mem _ hp)⟩),
      eventually_slab_subset ((hc c').isOpen_inter_preimage (χ c').isOpen_dom hV)
      (fun p hp => ⟨hχ c' hp, hcV (mem_image_of_mem _ hp)⟩)] with δ h h' _
    exact hUV.mono (image_subset_iff.2 fun p hp => (h hp).2)
      (image_subset_iff.2 fun p hp => (h' hp).2)
  filter_upwards [h₁, h₂] with δ h₁ h₂
  have hw : ∀ c, ∀ p ∈ slab δ, p ∈ (χ c).dom ∩ within ∅ := fun c p hp =>
    ⟨h₁ c hp, by simp [within_empty]⟩
  refine ⟨fun c => (hc c).mono (h₁ c), fun c p hp q hq h => ?_, h₂, fun c N hN hNs => ?_,
    fun c p hp hb => ?_⟩
  · rw [← (χ c).inv_apply p (hw c p hp), h, (χ c).inv_apply q (hw c q hq)]
  · have := (χ c).isOpen_image_of_subset hN (hNs.trans (h₁ c))
    rwa [within_empty, inter_univ] at this
  · obtain ⟨i, hi, -⟩ := ((χ c).mem_boundary p (hw c p hp)).1 hb
    exact hi

/-- The ends of an arc that are on no coupon. -/
abbrev freeEnds (r : Fin Γ.arcs) : Set Bool :=
  {e | ∀ c top, (r, e) ∉ Γ.legs c top}

/-- **The arcs leave thin slabs straight**, near attached ends, and thin slabs avoid a given closed
set off the graph. -/
theorem eventually_couponRoom_arc {δ₁ : ℝ} (hδ₁ : 0 < δ₁) (hΓ : CouponRoom Γ δ₁) {B : Set W.W}
    (hB : IsClosed B) (hBΓ : Disjoint B Γ.support) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ δ₁ ∧
      (∀ c, ∀ p ∈ slab δ, Γ.coupon c p ∉ B) ∧ ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, ∀ p ∈ slab δ,
        Γ.coupon c p = Γ.arc r (mid t) → ∃ top, ∃ i : Fin (Γ.legs c top).length, ∃ e,
          (Γ.legs c top).get i = (r, e) ∧ p = weld (Γ.legs c top).length i e top (mid t) ∧
            ∀ᶠ q in 𝓝 (mid t), q ∈ within (freeEnds Γ r) ∧
              weld (Γ.legs c top).length i e top q ∈ slab δ₁ ∧
                Γ.arc r q = Γ.coupon c (weld (Γ.legs c top).length i e top q) := by
  choose d hd H using Γ.arc_eq_coupon
  obtain ⟨η, hηd, hη⟩ : ∃ η, (∀ c top i, η < d c top i) ∧ 0 < η ∧ 3 * η < δ₁ ∧ η < 1 / 2 := by
    have h₁ : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ c top i, η < d c top i :=
      eventually_all.2 fun c => eventually_all.2 fun top => eventually_all.2 fun i =>
        mem_of_superset (Ioo_mem_nhdsGT (hd c top i)) fun _ h => h.2
    have h₂ : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η ∧ 3 * η < δ₁ ∧ η < 1 / 2 := by
      filter_upwards [Ioo_mem_nhdsGT (show 0 < min (δ₁ / 3) (1 / 2) by positivity)] with η hη
      have h₃ := lt_min_iff.1 hη.2
      exact ⟨hη.1, by linarith [h₃.1], h₃.2⟩
    exact (h₁.and h₂).exists
  -- the middle parts of the arcs
  set T : Fin Γ.arcs → Set ℝ := fun r =>
    {t | t ∈ Icc 0 1 ∧ ∀ e, (∃ c top, (r, e) ∈ Γ.legs c top) → η ≤ |t - level e|} with hT
  set M : Set W.W := ⋃ r, Γ.arc r '' (mid '' T r) with hM
  have hTc : ∀ r, IsCompact (T r) := fun r => by
    refine isCompact_Icc.inter_right (t := {t | ∀ e, (∃ c top, (r, e) ∈ Γ.legs c top) →
      η ≤ |t - level e|}) ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun e => isClosed_iInter fun _ =>
      isClosed_le continuous_const (by fun_prop)
  have hMc : IsClosed M := by
    refine (isCompact_iUnion fun r => ((hTc r).image continuous_mid).image_of_continuousOn
      ((Γ.continuousOn_thick (.inl r)).mono ?_)).isClosed
    rintro _ ⟨t, ht, rfl⟩
    exact mid_mem_box ht.1
  have hMΓ : ∀ c, ∀ p ∈ sheet '' unitSquare, Γ.coupon c p ∉ B ∪ M := by
    intro c p hp h
    rcases h with h | h
    · refine disjoint_left.1 hBΓ h (.inl (mem_iUnion.2 ⟨c, p, ?_, rfl⟩))
      obtain ⟨x, hx, rfl⟩ := hp
      exact ⟨hx.1, hx.2, rfl⟩
    · obtain ⟨r, _, ⟨t, ht, rfl⟩, h⟩ := mem_iUnion.1 h
      obtain ⟨e, top, hm, he⟩ := Γ.arc_coupon r c _ (mid_mem_box ht.1) _ (square_subset_box hp) h
      have := ht.2 e ⟨c, top, hm⟩
      rw [← he] at this
      simp [mid] at this
      linarith [hη.1]
  have hN : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ c, ∀ p ∈ slab δ, Γ.coupon c p ∉ B ∪ M := by
    refine eventually_all.2 fun c => ?_
    obtain ⟨χ⟩ := nonempty_thickChart (Γ.isThick_coupon c)
    have hc : ContinuousOn (Γ.coupon c) χ.dom := by
      simpa [within_empty] using χ.continuousOn
    filter_upwards [eventually_slab_subset (hc.isOpen_inter_preimage χ.isOpen_dom
      (hB.union hMc).isOpen_compl) fun p hp => ⟨χ.box_subset (square_subset_box hp), hMΓ c p hp⟩]
      with δ hδ p hp
    exact (hδ hp).2
  filter_upwards [hN, Ioo_mem_nhdsGT hδ₁] with δ hN hδ
  refine ⟨hδ.2.le, fun c p hp h => hN c p hp (.inl h), fun r t ht c p hp h => ?_⟩
  obtain ⟨e, ⟨c', top, hm⟩, he⟩ : ∃ e, (∃ c top, (r, e) ∈ Γ.legs c top) ∧ |t - level e| < η := by
    by_contra hcon
    push Not at hcon
    exact hN c p hp (.inr (mem_iUnion.2 ⟨r, _, mem_image_of_mem _ ⟨ht, hcon⟩, h.symm⟩))
  obtain ⟨i, hi⟩ := List.get_of_mem hm
  have hnear : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (mid t), q.1 ∈ Ioo (0 : ℝ) 1 ∧ |q.2.1 - level e| < η ∧
      |q.2.2| < min 1 δ₁ := by
    refine ((isOpen_Ioo.preimage continuous_fst).inter ((isOpen_lt
      (f := fun q : ℝ × ℝ × ℝ => |q.2.1 - level e|) (by fun_prop) continuous_const).inter
        (isOpen_lt (f := fun q : ℝ × ℝ × ℝ => |q.2.2|) (by fun_prop) continuous_const))).mem_nhds
          ⟨?_, he, ?_⟩
    · norm_num [mid]
    · simpa [mid] using hδ₁
  have key : ∀ q : ℝ × ℝ × ℝ, q.1 ∈ Ioo (0 : ℝ) 1 → |q.2.1 - level e| < η → |q.2.2| < min 1 δ₁ →
      weld (Γ.legs c' top).length i e top q ∈ slab δ₁ ∧
        Γ.arc r q = Γ.coupon c' (weld (Γ.legs c' top).length i e top q) := by
    intro q h₁ h₂ h₃
    refine ⟨⟨(rim_weld_le i e top (Ioo_subset_Icc_self h₁)).trans (by linarith), ?_⟩, ?_⟩
    · rw [weld_height]
      exact h₃.le.trans (min_le_right _ _)
    · have h₄ := H c' top i q.1 (Ioo_subset_Icc_self h₁) q.2.2
        (abs_le.1 (h₃.le.trans (min_le_left _ _))) (q.2.1 - level e) (h₂.trans (hηd c' top i))
      rw [hi] at h₄
      simpa [weld] using h₄
  obtain ⟨h₁, h₂, h₃⟩ := hnear.self_of_nhds
  obtain ⟨h₄, h₅⟩ := key _ h₁ h₂ h₃
  obtain rfl : c' = c := by
    by_contra hcc
    exact (hΓ.disjoint c' c hcc).ne_of_mem (mem_image_of_mem _ h₄)
      (mem_image_of_mem _ (slab_mono hδ.2.le hp)) (h₅.symm.trans h.symm)
  refine ⟨top, i, e, hi, hΓ.injOn c' (slab_mono hδ.2.le hp) h₄ (h.trans h₅), ?_⟩
  filter_upwards [hnear] with q hq
  refine ⟨⟨fun hf => ?_, fun hf => ?_⟩, key q hq.1 hq.2.1 hq.2.2⟩
  · cases e
    · exact absurd hm (hf c' top)
    · have := (abs_lt.1 hq.2.1).1
      simp only [level, if_true] at this
      linarith [hη.2.2]
  · cases e
    · have := (abs_lt.1 hq.2.1).2
      simp only [level, Bool.false_eq_true, if_false] at this
      linarith [hη.2.2]
    · exact absurd hm (hf c' top)

end FurtherTheorems.GraphHQFT.Thickening

end
