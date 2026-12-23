/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Exterior.CouponChart

/-!
# The body of a ribbon graph

The body of a ribbon graph is the union of its thickened coupons and arcs.  In the coordinates of a
coupon it is the box and, at a port, the slab above or below the port.  In the coordinates of an arc
it is a slab outside the coupons.

## Main definitions

* `FurtherTheory.GraphHQFT.RibbonGraph.body`: the body.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.exists_body_eq_coupon`: the body near a coupon.
* `FurtherTheory.GraphHQFT.RibbonGraph.exists_body_eq_arc`: the body near an arc.
-/

open Set Filter Topology RibbonGraphB
open HQFTExterior (portRay isClosed_portRay mem_port_iff portPlace_mem_Ioo)
open FieldTheoryResults.SurgeryHQFT (box portPlace)
open FurtherTheorems.GraphHQFT (ThickChart isCompact_box within_empty box_subset_within
  isClosed_image_of_isThick)

noncomputable section

namespace FurtherTheory.GraphHQFT.RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)

/-- The **body** of a ribbon graph: the union of the thickened strata. -/
def body : Set W.W :=
  ⋃ e, Γ.thick e '' box

/-- The points of the body are on thickened coupons or arcs. -/
theorem mem_body_iff {w : W.W} :
    w ∈ Γ.body ↔ (∃ c, w ∈ Γ.coupon c '' box) ∨ ∃ r, w ∈ Γ.arc r '' box := by
  rw [body, mem_iUnion, Sum.exists, or_comm]
  rfl

/-- The body is compact. -/
theorem isCompact_body : IsCompact Γ.body :=
  isCompact_iUnion fun e => isCompact_box.image_of_continuousOn (Γ.continuousOn_thick e)

/-- Near an attached end the coordinates of an arc are on the ray at the port. -/
theorem joint_mem_portRay {n : ℕ} (i : Fin n) (e top : Bool) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    joint n i e top p.1 (p.2.1 - level e) p.2.2 ∈ portRay n i top := by
  have h₁ := hp.2.1.1
  have h₂ := hp.2.1.2
  unfold joint
  split_ifs with h
  · subst h
    refine ⟨(mem_port_iff i).2 ⟨1 - p.1, ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, rfl⟩, ?_,
      hp.2.2⟩
    cases e <;> simp [level] <;> linarith
  · refine ⟨(mem_port_iff i).2 ⟨p.1, hp.1, rfl⟩, ?_, hp.2.2⟩
    cases e <;> cases top <;> simp [level] at h ⊢ <;> linarith

/-- The points of the ray at a port near the coupon are those of the attached arc. -/
theorem exists_joint_eq {n : ℕ} (i : Fin n) (e top : Bool) {y : ℝ × ℝ × ℝ}
    (hy : y ∈ portRay n i top) (h : |y.2.1 - level top| ≤ 3) : ∃ p ∈ box,
      |p.2.1 - level e| = |y.2.1 - level top| / 3 ∧
        joint n i e top p.1 (p.2.1 - level e) p.2.2 = y := by
  obtain ⟨hx, hu, hz⟩ := hy
  obtain ⟨s, hs, hs'⟩ := (mem_port_iff i).1 hx
  have h₃ := abs_le.1 h
  by_cases he : e = top
  · subst he
    refine ⟨(1 - s, level e - (y.2.1 - level e) / 3, y.2.2), ⟨⟨by linarith [hs.2],
      by linarith [hs.1]⟩, ?_, hz⟩, ?_, ?_⟩
    · cases e <;> simp [level] at hu h₃ ⊢ <;> constructor <;> linarith
    · rw [sub_sub_cancel_left, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    · rw [joint, if_pos rfl]
      ext <;> simp [hs']
      ring
  · refine ⟨(s, level e + (y.2.1 - level top) / 3, y.2.2), ⟨hs, ?_, hz⟩, ?_, ?_⟩
    · cases e <;> cases top <;> simp [level] at he hu h₃ ⊢ <;> constructor <;> linarith
    · rw [add_sub_cancel_left, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    · rw [joint, if_neg he]
      ext <;> simp [hs']
      ring

/-- The distance from the base of a coupon. -/
theorem abs_joint_sub (n i : ℕ) (e top : Bool) (s t z : ℝ) :
    |(joint n i e top s t z).2.1 - level top| = 3 * |t| := by
  unfold joint
  split_ifs
  · rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  · rw [add_sub_cancel_left, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]

/-- A height near that of a base is near the heights of the box. -/
theorem mem_Icc_of_level {u ε : ℝ} {top : Bool} (h : |u - level top| < ε) :
    u ∈ Icc (-ε) (1 + ε) := by
  have h := abs_lt.1 h
  cases top <;> simp [level] at h ⊢ <;> constructor <;> linarith

/-- **The body near a coupon**: the box and the rays above and below the ports. -/
theorem exists_body_eq_coupon (c : Fin Γ.coupons) (C : ThickChart ∅ (Γ.coupon c))
    {y₀ : ℝ × ℝ × ℝ} (hy₀ : y₀ ∈ box) :
    ∃ N, IsOpen N ∧ N ⊆ C.dom ∧ y₀ ∈ N ∧ ∀ y ∈ N, (Γ.coupon c y ∈ Γ.body ↔
      y ∈ box ∨ ∃ top, ∃ i : Fin (Γ.legs c top).length, y ∈ portRay (Γ.legs c top).length i top) ∧
      ∀ (top : Bool) (i : Fin (Γ.legs c top).length), y ∈ portRay (Γ.legs c top).length i top →
        y₀ ∈ portRay (Γ.legs c top).length i top := by
  classical
  have hcont : ContinuousOn (Γ.coupon c) C.dom := by
    simpa [within_empty] using C.continuousOn
  have hinj : InjOn (Γ.coupon c) C.dom := by
    simpa [within_empty] using C.injOn
  -- a width of the stubs
  obtain ⟨δ, ⟨hδ0, hδ6, hdom⟩, hstubs⟩ : ∃ δ : ℝ, (0 < δ ∧ δ < 1 / 6 ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (-(3 * δ)) (1 + 3 * δ), ∀ z ∈ Icc (-1 : ℝ) 1,
        (x, u, z) ∈ C.dom) ∧
      ∀ top (i : Fin (Γ.legs c top).length), ∀ p ∈ box,
        |p.2.1 - level ((Γ.legs c top).get i).2| < 2 * δ → Γ.arc ((Γ.legs c top).get i).1 p =
          Γ.coupon c (joint (Γ.legs c top).length i ((Γ.legs c top).get i).2 top p.1
            (p.2.1 - level ((Γ.legs c top).get i).2) p.2.2) := by
    obtain ⟨r, hr, hsub⟩ := isCompact_box.exists_thickening_subset_open C.isOpen_dom C.box_subset
    have e1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ < 1 / 6 ∧ 3 * δ < r := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (show (0 : ℝ) < 1 / 6 by norm_num)), mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (show (0 : ℝ) < r / 3 by positivity))] with δ h1 h2 h3
      exact ⟨h1, h2, by linarith [mem_Iio.1 h3]⟩
    have e2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ top (i : Fin (Γ.legs c top).length), ∀ p ∈ box,
        |p.2.1 - level ((Γ.legs c top).get i).2| < 2 * δ → Γ.arc ((Γ.legs c top).get i).1 p =
          Γ.coupon c (joint (Γ.legs c top).length i ((Γ.legs c top).get i).2 top p.1
            (p.2.1 - level ((Γ.legs c top).get i).2) p.2.2) := by
      refine eventually_all.2 fun top => eventually_all.2 fun i => ?_
      obtain ⟨η, hη, H⟩ := Γ.arc_eq_coupon c top i
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (show (0 : ℝ) < η / 2 by positivity))] with δ h1 p hp ht
      have := H p.1 hp.1 p.2.2 hp.2.2 (p.2.1 - level ((Γ.legs c top).get i).2)
        (by linarith [mem_Iio.1 h1])
      rwa [add_sub_cancel] at this
    obtain ⟨δ, ⟨h1, h2, h3⟩, h4⟩ := (e1.and e2).exists
    refine ⟨δ, ⟨h1, h2, fun x hx u hu z hz => ?_⟩, h4⟩
    refine hsub (Metric.mem_thickening_iff.2 ⟨(x, max 0 (min 1 u), z),
      ⟨hx, ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, hz⟩, ?_⟩)
    rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, Real.dist_eq]
    refine max_lt hr (max_lt (abs_lt.2 ⟨?_, ?_⟩) hr) <;>
      rcases max_cases (0 : ℝ) (min 1 u) with h | h <;>
      rcases min_cases (1 : ℝ) u with h' | h' <;> linarith [hu.1, hu.2]
  -- the part of the body away from the point
  set R := (⋃ c', ⋃ _ : c' ≠ c, Γ.coupon c' '' box) ∪ ⋃ r, Γ.arc r '' {p | p ∈ box ∧
    ∀ top (i : Fin (Γ.legs c top).length), ((Γ.legs c top).get i).1 = r →
      δ ≤ |p.2.1 - level ((Γ.legs c top).get i).2|}
  have hR : IsClosed R := by
    refine (isClosed_iUnion_of_finite fun c' => isClosed_iUnion_of_finite fun _ =>
      isClosed_image_of_isThick (Γ.isThick_coupon c') isCompact_box.isClosed subset_rfl).union
      (isClosed_iUnion_of_finite fun r =>
        isClosed_image_of_isThick (Γ.isThick_arc r) ?_ fun p hp => hp.1)
    simp only [ofPred_and, ofPred_forall]
    exact isCompact_box.isClosed.inter (isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop))
  have hpR : Γ.coupon c y₀ ∉ R := by
    rintro (h | h) <;> simp only [mem_iUnion, mem_image] at h
    · obtain ⟨c', hne, y, hy, e⟩ := h
      exact (Γ.coupon_disjoint c' c hne).ne_of_mem (mem_image_of_mem _ hy)
        (mem_image_of_mem _ hy₀) e
    · obtain ⟨r, p, ⟨hp, h1⟩, h⟩ := h
      obtain ⟨e, top, hm, hpe⟩ := Γ.arc_coupon r c p hp y₀ hy₀ h
      obtain ⟨i, hi⟩ := List.get_of_mem hm
      have := h1 top i (by rw [hi])
      rw [hi, hpe, sub_self, abs_zero] at this
      linarith
  refine ⟨C.dom ∩ Γ.coupon c ⁻¹' Rᶜ ∩ {y | |y.2.1 - y₀.2.1| < δ} ∩
    {y | ∀ (top : Bool) (i : Fin (Γ.legs c top).length),
      y ∈ portRay (Γ.legs c top).length i top → y₀ ∈ portRay (Γ.legs c top).length i top}, ?_,
    fun y hy => hy.1.1.1, ⟨⟨⟨C.box_subset hy₀, hpR⟩, by simpa using hδ0⟩, fun _ _ h => h⟩,
    fun y hy => ⟨?_, hy.2⟩⟩
  · refine ((hcont.isOpen_inter_preimage C.isOpen_dom hR.isOpen_compl).inter
      (isOpen_lt (by fun_prop) continuous_const)).inter ?_
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun top => isOpen_iInter_of_finite fun i => by
      by_cases h : y₀ ∈ portRay (Γ.legs c top).length i top
      · simp [h]
      · simp only [h, imp_false]
        exact (isClosed_portRay _ i top).isOpen_compl
  obtain ⟨⟨⟨hyC, hyR⟩, hyδ⟩, hray⟩ := hy
  rw [mem_body_iff]
  constructor
  · rintro (⟨c', y', hy', e⟩ | ⟨r, p, hp, h⟩)
    · obtain rfl : c' = c := by_contra fun hne =>
        hyR (Or.inl (mem_iUnion₂.2 ⟨c', hne, y', hy', e⟩))
      exact Or.inl (hinj (C.box_subset hy') hyC e ▸ hy')
    · obtain ⟨top, i, rfl, hlt⟩ : ∃ top, ∃ i : Fin (Γ.legs c top).length,
          ((Γ.legs c top).get i).1 = r ∧ |p.2.1 - level ((Γ.legs c top).get i).2| < δ := by
        by_contra hcon
        push Not at hcon
        exact hyR (Or.inr (mem_iUnion.2 ⟨r, p, ⟨hp, hcon⟩, h⟩))
      have hr := joint_mem_portRay i ((Γ.legs c top).get i).2 top hp
      have hy := hinj hyC (hdom _ ?_ _ ?_ _ hr.2.2) (h.symm.trans (hstubs top i p hp (by linarith)))
      · exact Or.inr ⟨top, i, hy ▸ hr⟩
      · obtain ⟨s, hs, h⟩ := (mem_port_iff i).1 hr.1
        exact h ▸ Ioo_subset_Icc_self (portPlace_mem_Ioo i hs)
      · exact mem_Icc_of_level ((abs_joint_sub _ _ _ _ _ _ _).trans_lt
          (mul_lt_mul_of_pos_left hlt three_pos))
  · rintro (h | ⟨top, i, hy⟩)
    · exact Or.inl ⟨c, mem_image_of_mem _ h⟩
    · have hd := abs_lt.1 (show |y.2.1 - y₀.2.1| < δ from hyδ)
      have h : |y.2.1 - level top| < δ := by
        have hu := hy.2.1
        rw [abs_lt]
        cases top <;> simp [level] at hu ⊢ <;> constructor <;> linarith [hy₀.2.1.1, hy₀.2.1.2]
      obtain ⟨p, hp, hpy, rfl⟩ :=
        exists_joint_eq i ((Γ.legs c top).get i).2 top hy (by linarith)
      exact Or.inr ⟨_, p, hp, hstubs top i p hp (by linarith)⟩

/-- **The body near an arc** outside the coupons: the slab of the sections of the arc. -/
theorem exists_body_eq_arc (r : Fin Γ.arcs) {F : Set Bool}
    (hF : F = {e | ∀ c top, (r, e) ∉ Γ.legs c top}) (D : ThickChart F (Γ.arc r)) {y₀ : ℝ × ℝ × ℝ}
    (hy₀ : y₀ ∈ box) (hc : ∀ c, Γ.arc r y₀ ∉ Γ.coupon c '' box) :
    ∃ N, IsOpen N ∧ N ⊆ D.dom ∧ y₀ ∈ N ∧ ∀ y ∈ N ∩ within F,
      (Γ.arc r y ∈ Γ.body ↔ y ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) := by
  classical
  -- the other pieces
  set R := (⋃ c, Γ.coupon c '' box) ∪ ⋃ r', ⋃ _ : r' ≠ r, Γ.arc r' '' box
  have hR : IsClosed R := (isClosed_iUnion_of_finite fun c =>
      isClosed_image_of_isThick (Γ.isThick_coupon c) isCompact_box.isClosed subset_rfl).union
    (isClosed_iUnion_of_finite fun r' => isClosed_iUnion_of_finite fun _ =>
        isClosed_image_of_isThick (Γ.isThick_arc r') isCompact_box.isClosed subset_rfl)
  have hpR : Γ.arc r y₀ ∉ R := by
    rintro (h | h) <;> simp only [mem_iUnion] at h
    · obtain ⟨c, h⟩ := h
      exact hc c h
    · obtain ⟨r', hne, h⟩ := h
      exact (Γ.arc_disjoint r' r hne).ne_of_mem h (mem_image_of_mem _ hy₀) rfl
  have hlevel : ∀ e ∉ F, y₀.2.1 ≠ level e := by
    intro e heF hye
    rw [hF, mem_ofPred_eq] at heF
    push Not at heF
    obtain ⟨c, top, hm⟩ := heF
    obtain ⟨i, hi⟩ := List.get_of_mem hm
    have h := Γ.arc_level c top i hy₀.1 hy₀.2.2
    rw [hi, ← hye] at h
    exact hc c ⟨_, joint_mem i _ top hy₀.1 hy₀.2.2, h.symm⟩
  obtain ⟨u, hu, hue⟩ := continuousOn_iff'.1 D.continuousOn Rᶜ hR.isOpen_compl
  have hbF := box_subset_within F
  refine ⟨D.dom ∩ u ∩ {y | (false ∉ F → 0 < y.2.1) ∧ (true ∉ F → y.2.1 < 1)},
    (D.isOpen_dom.inter hu).inter ?_, fun y hy => hy.1.1,
    ⟨⟨D.box_subset hy₀, (hue.subset ⟨hpR, D.box_subset hy₀, hbF hy₀⟩).1⟩,
      fun h => hy₀.2.1.1.lt_of_ne' (hlevel false h), fun h => hy₀.2.1.2.lt_of_ne (hlevel true h)⟩,
    fun y hy => ?_⟩
  · by_cases h0 : false ∈ F <;> by_cases h1 : true ∈ F <;> simp only [h0, h1, not_true,
      not_false_iff, false_imp_iff, true_imp_iff, true_and, and_true, ofPred_true, isOpen_univ,
      ofPred_and]
    · exact isOpen_lt (by fun_prop) (by fun_prop)
    · exact isOpen_lt (by fun_prop) (by fun_prop)
    · exact (isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))
  have hyD : y ∈ D.dom ∩ within F := ⟨hy.1.1.1, hy.2⟩
  have hyR : Γ.arc r y ∉ R := (hue.symm.subset ⟨hy.1.1.2, hyD⟩).1
  rw [mem_body_iff]
  constructor
  · intro h
    obtain ⟨p, hp, hpy⟩ : Γ.arc r y ∈ Γ.arc r '' box := by
      rcases h with ⟨c, h⟩ | ⟨r', h⟩
      · exact absurd (Or.inl (mem_iUnion.2 ⟨c, h⟩)) hyR
      · by_cases hr : r' = r
        · exact hr ▸ h
        · exact absurd (Or.inr (mem_iUnion₂.2 ⟨r', hr, h⟩)) hyR
    obtain rfl := D.injOn ⟨D.box_subset hp, hbF hp⟩ hyD hpy
    exact ⟨hp.1, trivial, hp.2.2⟩
  · rintro ⟨h1, -, h3⟩
    refine Or.inr ⟨r, mem_image_of_mem _ ⟨h1, ⟨?_, ?_⟩, h3⟩⟩
    · by_cases h : false ∈ F
      exacts [hy.2.1 h, (hy.1.2.1 h).le]
    · by_cases h : true ∈ F
      exacts [hy.2.2 h, (hy.1.2.2 h).le]

end FurtherTheory.GraphHQFT.RibbonGraph

end
