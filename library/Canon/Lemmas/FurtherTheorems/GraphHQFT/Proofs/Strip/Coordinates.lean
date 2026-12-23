/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Incidence

/-!
# Coordinates on the strips of a ribbon graph

The strip between a coupon and the middle of an arc has coordinates `(s, ζ)`, along the arc and
along the framing.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.Leg.strip_eq`: the strip in the coordinates of its blocks.
* `FurtherTheory.GraphHQFT.RibbonGraph.strip_cases`: where strips meet.
* `FurtherTheory.GraphHQFT.RibbonGraph.Leg.exists_coord`: the coordinates of a map to the strip.
-/

open Set RibbonGraphB
open FieldTheoryResults.SurgeryHQFT (box portPlace)

noncomputable section

namespace FurtherTheory.GraphHQFT.RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W}

/-- The coordinates `(s, ζ)` of the points of a strip. -/
def stripBox : Set (ℝ × ℝ) :=
  Icc 0 1 ×ˢ Icc (-1) 1

theorem mem_box_of_mem_stripBox {p : ℝ × ℝ} (hp : p ∈ stripBox) : (p.1, (0 : ℝ), p.2) ∈ box :=
  ⟨hp.1, by norm_num, hp.2⟩

theorem isCompact_stripBox : IsCompact stripBox :=
  isCompact_Icc.prod isCompact_Icc

/-- A point of a strip from the middle of the coupon to that of the arc. -/
theorem block_zero_arm (l : Γ.Leg) (o : Bool) {s : ℝ} (hs : s ≤ 1 / 2) (ζ : ℝ) :
    block (l.tip, o) (s, 0, ζ) =
      Γ.arc l.tip.1 (1 / 2, AffineMap.lineMap (1 / 2) (level l.tip.2) (2 * s), ζ) := by
  rw [block_arm l o hs, armBlock]
  simp

theorem block_zero_seat (l : Γ.Leg) (o : Bool) {s : ℝ} (hs : 1 / 2 ≤ s) (hs' : s ≤ 1) {ζ : ℝ}
    (hζ : ζ ∈ Icc (-1 : ℝ) 1) : ∃ q : ℝ × ℝ,
      q = (AffineMap.lineMap (1 / 2) (legPlace l.2.2 l.2.1).1.1 ((2 - 2 * s) * (2 - (2 - 2 * s))),
        AffineMap.lineMap (1 / 2) (level l.2.1) (2 - 2 * s)) ∧
        block (l.tip, o) (s, 0, ζ) = Γ.coupon l.1 (q.1, q.2, ζ) := by
  refine ⟨_, rfl, ?_⟩
  rw [block_seat l o ⟨⟨by linarith, hs'⟩, by norm_num, hζ⟩ hs, seatBlock]
  simp only
  rw [Sectors.map_arm _ _ _ ⟨by linarith, by linarith⟩, show 1 - (2 * s - 1) = 2 - 2 * s by ring]
  rfl

/-- **The strip in the coordinates of its blocks.** -/
theorem Leg.strip_eq (l : Γ.Leg) (o : Bool) :
    l.strip = (fun p : ℝ × ℝ => block (l.tip, o) (p.1, 0, p.2)) '' stripBox := by
  refine subset_antisymm ?_ ?_
  · rintro _ (⟨q, ⟨h, hz⟩, rfl⟩ | ⟨q, ⟨h₁, h₂, hz⟩, rfl⟩)
    · obtain ⟨t, ht, h⟩ := h
      obtain ⟨q', hq', e⟩ := block_zero_seat l o (s := 1 - t / 2) (by linarith [ht.2])
        (by linarith [ht.1]) hz
      refine ⟨(1 - t / 2, q.2.2), ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, hz⟩, e.trans ?_⟩
      rw [show 2 - 2 * (1 - t / 2) = t by ring] at hq'
      rw [hq'.trans h]
    · rw [← segment_eq_uIcc, segment_symm, segment_eq_image_lineMap] at h₂
      obtain ⟨t, ht, h⟩ := h₂
      refine ⟨(t / 2, q.2.2), ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hz⟩,
        (block_zero_arm l o (by linarith [ht.2]) _).trans ?_⟩
      rw [show 2 * (t / 2) = t by ring, h, ← h₁]
  · rintro _ ⟨⟨s, ζ⟩, ⟨⟨h₀, h₁⟩, hζ⟩, rfl⟩
    have h₀ : 0 ≤ s := h₀
    have h₁ : s ≤ 1 := h₁
    rcases le_total s (1 / 2) with h | h
    · refine Or.inr ⟨_, ⟨rfl, ?_, hζ⟩, (block_zero_arm l o h ζ).symm⟩
      rw [← segment_eq_uIcc, segment_symm]
      exact lineMap_mem_segment ℝ _ _ ⟨by linarith, by linarith⟩
    · obtain ⟨q, hq, e⟩ := block_zero_seat l o h h₁ hζ
      exact Or.inl ⟨_, ⟨⟨_, ⟨by linarith, by linarith⟩, hq.symm⟩, hζ⟩, e.symm⟩

theorem injOn_strip (a : Γ.Flank) :
    InjOn (fun p : ℝ × ℝ => block a (p.1, 0, p.2)) stripBox := fun p hp q hq h => by
  have := injOn_block a (mem_box_of_mem_stripBox hp) (mem_box_of_mem_stripBox hq) h
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 this
  exact Prod.ext h₁ (Prod.ext_iff.1 h₂).2

theorem continuousOn_strip (a : Γ.Flank) :
    ContinuousOn (fun p : ℝ × ℝ => block a (p.1, 0, p.2)) stripBox :=
  (continuousOn_block a).comp (by fun_prop) fun _ hp => mem_box_of_mem_stripBox hp

/-- The two sides of a strip have the same coordinates. -/
theorem block_zero_eq (h : Fin Γ.arcs × Bool) (o o' : Bool) {p : ℝ × ℝ} (hp : p ∈ stripBox) :
    block (h, o) (p.1, 0, p.2) = block (h, o') (p.1, 0, p.2) := by
  by_cases hl : ∃ l : Γ.Leg, l.tip = h
  · obtain ⟨l, rfl⟩ := hl
    rcases le_total p.1 (1 / 2) with h | h
    · rw [block_zero_arm l o h, block_zero_arm l o' h]
    · obtain ⟨q, rfl, e⟩ := block_zero_seat l o h hp.1.2 hp.2
      obtain ⟨q', rfl, e'⟩ := block_zero_seat l o' h hp.1.2 hp.2
      exact e.trans e'.symm
  · rw [block_free hl, block_free hl]
    simp [armBlock]

/-- Blocks at different places of a coupon meet in its middle or in a gap. -/
theorem seat_cases {l l' : Γ.Leg} {o o' : Bool} {p q : ℝ × ℝ × ℝ} (hp : p ∈ box) (hq : q ∈ box)
    (h : seatBlock l o p = seatBlock l' o' q) :
    l.1 = l'.1 ∧ (l = l' ∨ p.1 = 1) := by
  obtain ⟨c, l⟩ := l
  obtain ⟨c', l'⟩ := l'
  obtain ⟨hp₁, hp₂⟩ := seat_mem (Leg.sectors ⟨c, l⟩) (l, o != l.1) hp
  obtain ⟨hq₁, hq₂⟩ := seat_mem (Leg.sectors ⟨c', l'⟩) (l', o' != l'.1) hq
  obtain rfl : c = c' := by
    by_contra hc
    exact (Γ.coupon_disjoint c c' hc).ne_of_mem (mem_image_of_mem _ hp₂) (mem_image_of_mem _ hq₂) h
  refine ⟨rfl, ?_⟩
  obtain ⟨hs, ht, -⟩ := (Prod.ext_iff.1 (Γ.injOn_thick (.inr c) hp₂ hq₂ h)).imp_right Prod.ext_iff.1
  have hS : Leg.sectors (Γ := Γ) ⟨c, l'⟩ = Leg.sectors ⟨c, l⟩ := rfl
  rw [hS] at hs ht
  have h₀ : ∀ {p : ℝ × ℝ × ℝ}, 1 - p.1 = 0 → p.1 = 1 := fun h => by linarith
  rcases (Leg.sectors (Γ := Γ) ⟨c, l⟩).eq_cases _ _ _ hp₁ _ hq₁ (Prod.ext hs ht) with
    ⟨h₁, -⟩ | ⟨-, -, h₁⟩ | ⟨h₁, -, -⟩ | ⟨h₁, -⟩
  · exact Or.inl (congrArg _ (Prod.ext_iff.1 h₁).1)
  · exact Or.inl (congrArg _ h₁)
  · exact Or.inr (h₀ h₁)
  · exact Or.inr (h₀ (Prod.ext_iff.1 h₁).1)

/-- **Strips meet** in the middles of arcs and of coupons only. -/
theorem strip_cases (l l' : Γ.Leg) (o o' : Bool) {p q : ℝ × ℝ} (hp : p ∈ stripBox)
    (hq : q ∈ stripBox) (h : block (l.tip, o) (p.1, 0, p.2) = block (l'.tip, o') (q.1, 0, q.2)) :
    p.2 = q.2 ∧ ((l = l' ∧ p.1 = q.1) ∨ (p.1 = 0 ∧ q.1 = 0 ∧ l.tip.1 = l'.tip.1) ∨
      (p.1 = 1 ∧ q.1 = 1 ∧ l.1 = l'.1)) := by
  have hζ : p.2 = q.2 := (Prod.ext_iff.1 (block_eq_block (mem_box_of_mem_stripBox hp)
    (mem_box_of_mem_stripBox hq) h).1).2
  refine ⟨hζ, ?_⟩
  have same : l = l' → p.1 = q.1 := by
    rintro rfl
    rw [block_zero_eq l.tip o o' hp] at h
    exact (Prod.ext_iff.1 (injOn_strip _ hp hq h)).1
  have seat : ∀ {p : ℝ × ℝ} (l : Γ.Leg) (o : Bool), p ∈ stripBox → 1 / 2 ≤ p.1 →
      block (l.tip, o) (p.1, 0, p.2) = seatBlock l o (2 * p.1 - 1, 0, p.2) ∧
        ((2 * p.1 - 1, 0, p.2) : ℝ × ℝ × ℝ) ∈ box := fun l o hp h =>
    ⟨block_seat l o (mem_box_of_mem_stripBox hp) h,
      ⟨by linarith, by linarith [hp.1.2]⟩, by norm_num, hp.2⟩
  have both : 1 / 2 ≤ p.1 → 1 / 2 ≤ q.1 → (l = l' ∧ p.1 = q.1) ∨
      (p.1 = 1 ∧ q.1 = 1 ∧ l.1 = l'.1) := by
    intro h₁ h₂
    obtain ⟨e, hp'⟩ := seat l o hp h₁
    obtain ⟨e', hq'⟩ := seat l' o' hq h₂
    rw [e, e'] at h
    obtain ⟨hc, h' | h'⟩ := seat_cases hp' hq' h
    · exact Or.inl ⟨h', same h'⟩
    · obtain ⟨-, h'' | h''⟩ := seat_cases hq' hp' h.symm
      · exact Or.inl ⟨h''.symm, same h''.symm⟩
      · exact Or.inr ⟨by linarith, by linarith, hc⟩
  have arm : ∀ {p q : ℝ × ℝ} {l l' : Γ.Leg} {o o' : Bool}, p ∈ stripBox → q ∈ stripBox →
      block (l.tip, o) (p.1, 0, p.2) = block (l'.tip, o') (q.1, 0, q.2) → p.1 ≤ 1 / 2 →
        1 / 2 ≤ q.1 → 1 / 2 ≤ p.1 := by
    intro p q l l' o o' hp hq h h₁ h₂
    obtain ⟨e, hq'⟩ := seat l' o' hq h₂
    rw [e, block_arm l o h₁] at h
    have := (arm_seat (p := (2 * p.1, 0, p.2)) ⟨⟨by linarith [hp.1.1], by linarith⟩, by norm_num,
      hp.2⟩
      (seat_mem l'.sectors (l'.2, o' != l'.2.1) hq').2 h).1
    simp only at this
    linarith
  rcases le_total p.1 (1 / 2) with h₁ | h₁ <;> rcases le_total q.1 (1 / 2) with h₂ | h₂
  · rw [block_zero_arm l o h₁, block_zero_arm l' o' h₂] at h
    have hm : ∀ {p : ℝ × ℝ} (l : Γ.Leg), p ∈ stripBox → p.1 ≤ 1 / 2 →
        ((1 / 2, AffineMap.lineMap (1 / 2) (level l.tip.2) (2 * p.1), p.2) : ℝ × ℝ × ℝ) ∈ box :=
      fun l hp h => ⟨by norm_num, (convex_Icc (0 : ℝ) 1).lineMap_mem (by norm_num) (level_mem _)
        ⟨by linarith [hp.1.1], by linarith⟩, hp.2⟩
    have hr : l.tip.1 = l'.tip.1 := by
      by_contra hr
      exact (Γ.arc_disjoint _ _ hr).ne_of_mem (mem_image_of_mem _ (hm l hp h₁))
        (mem_image_of_mem _ (hm l' hq h₂)) h
    rw [hr] at h
    have h' : (AffineMap.lineMap (1 / 2) (level l.tip.2) (2 * p.1) : ℝ) =
        AffineMap.lineMap (1 / 2) (level l'.tip.2) (2 * q.1) :=
      (Prod.ext_iff.1 (Prod.ext_iff.1
        (Γ.injOn_thick (.inl l'.tip.1) (hm l hp h₁) (hm l' hq h₂) h)).2).1
    by_cases he : l.tip.2 = l'.tip.2
    · have hl := Leg.injective_tip (Prod.ext hr he)
      exact Or.inl ⟨hl, same hl⟩
    · refine Or.inr (Or.inl ?_)
      have h₃ := hp.1.1
      have h₄ := hq.1.1
      simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_eq_mul] at h'
      revert h' he
      cases l.tip.2 <;> cases l'.tip.2 <;> simp only [level] <;> norm_num <;> intro h' <;>
        exact ⟨by linarith, by linarith, hr⟩
  · exact (both (arm hp hq h h₁ h₂) h₂).imp_right Or.inr
  · exact (both h₁ (arm hq hp h.symm h₂ h₁)).imp_right Or.inr
  · exact (both h₁ h₂).imp_right Or.inr

/-- Blocks meet off the strips only in the middles of arcs and coupons. -/
theorem eq_of_block_eq {l l' : Γ.Leg} {o o' : Bool} {p q : ℝ × ℝ × ℝ} (hp : p ∈ box) (hq : q ∈ box)
    (h : block (l.tip, o) p = block (l'.tip, o') q) (hy : 0 < p.2.1) (hs : p.1 ∈ Ioo (0 : ℝ) 1) :
    l = l' ∧ o = o' ∧ p = q := by
  obtain ⟨h₁, h₂⟩ := block_eq_block hp hq h
  have h₂ := h₂.resolve_left hy.ne'
  obtain ⟨-, ⟨rfl, h₃⟩ | ⟨h₃, -⟩ | ⟨h₃, -⟩⟩ := strip_cases l l' o o' (p := (p.1, 0)) (q := (q.1, 0))
    ⟨hp.1, by norm_num⟩ ⟨hq.1, by norm_num⟩ (h₂ 0 (by norm_num) 0 (by norm_num))
  · refine ⟨rfl, ?_, Prod.ext h₃ h₁⟩
    have h₃ : p.1 = q.1 := h₃
    have h₄ := h₂ 1 (by norm_num) 0 (by norm_num)
    have h₅ : ((0 : ℝ) ∈ Icc (-1 : ℝ) 1) ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    rw [← h₃] at h₄
    rcases le_total p.1 (1 / 2) with h | h
    · rw [block_arm l o (p := (p.1, 1, 0)) h, block_arm l o' (p := (p.1, 1, 0)) h] at h₄
      have hm : ((2 * p.1, 1, 0) : ℝ × ℝ × ℝ) ∈ box :=
        ⟨⟨by linarith [hs.1], by linarith⟩, h₅.2, h₅.1⟩
      have := congrArg Prod.fst (Γ.injOn_thick (.inl l.tip.1) (arm_mem_box (l.tip, o) hm)
        (arm_mem_box (l.tip, o') hm) h₄)
      revert this
      cases o <;> cases o' <;> cases l.tip.2 <;> norm_num [outward]
    · have hb : ((p.1, 1, 0) : ℝ × ℝ × ℝ) ∈ box := ⟨hp.1, h₅.2, h₅.1⟩
      rw [block_seat l o hb h, block_seat l o' hb h] at h₄
      have hm : ((2 * p.1 - 1, 1, 0) : ℝ × ℝ × ℝ) ∈ box :=
        ⟨⟨by linarith, by linarith [hs.2]⟩, h₅.2, h₅.1⟩
      obtain ⟨hm₁, hm₂⟩ := seat_mem l.sectors (l.2, o != l.2.1) hm
      obtain ⟨hm₁', hm₂'⟩ := seat_mem l.sectors (l.2, o' != l.2.1) hm
      obtain ⟨h₆, h₇⟩ := Prod.ext_iff.1 (Γ.injOn_thick (.inr l.1) hm₂ hm₂' h₄)
      rcases l.sectors.eq_cases _ _ _ hm₁ _ hm₁' (Prod.ext h₆ (congrArg Prod.fst h₇)) with
        ⟨h₇, -⟩ | ⟨h₇, -⟩ | ⟨h₇, -⟩ | ⟨h₇, -⟩
      · have := congrArg Prod.snd h₇
        revert this
        cases o <;> cases o' <;> cases l.2.1 <;> simp
      · norm_num at h₇
      · have h₇ : 1 - (2 * p.1 - 1) = 0 := h₇
        linarith [hs.2]
      · have := congrArg Prod.snd h₇
        norm_num at this
  · exact (hs.1.ne' h₃).elim
  · exact (hs.2.ne h₃).elim

/-- The side of a point of the box of an arc in a block. -/
theorem fst_eq_of_arc_eq_block (l : Γ.Leg) (o : Bool) {p q : ℝ × ℝ × ℝ} (hp : p ∈ box)
    (hq : q ∈ box) (h : Γ.arc l.tip.1 p = block (l.tip, o) q) :
    p.1 = 1 / 2 + outward (o == l.tip.2) * (q.2.1 / 2) := by
  rcases le_or_gt q.1 (1 / 2) with h₀ | h₀
  · rw [block_arm l o h₀] at h
    exact congrArg Prod.fst (Γ.injOn_thick (.inl l.tip.1) hp (arm_mem_box (l.tip, o)
      (p := (2 * q.1, q.2)) ⟨⟨by linarith [hq.1.1], by linarith⟩, hq.2⟩) h)
  · exfalso
    obtain ⟨e, o', p', hp', he⟩ := Γ.exists_armBlock_eq l.tip.1 hp
    have hm : (2 * q.1 - 1, q.2) ∈ box := ⟨⟨by linarith, by linarith [hq.1.2]⟩, hq.2⟩
    rw [← he, block_seat l o hq h₀.le] at h
    obtain ⟨h₁, l', hl⟩ := arm_seat hp' (seat_mem l.sectors (l.2, o != l.2.1) hm).2 h
    have hl : l'.tip = (l.tip.1, e) := hl
    obtain ⟨s, y, z⟩ := p'
    obtain rfl : s = 1 := h₁
    rw [← hl, armBlock_eq_seatBlock l' o' hp'.2.1 hp'.2.2] at h
    have := (seat_seat (p := (0, y, z)) ⟨by norm_num, hp'.2⟩ hm h).1
    simp only at this
    linarith

/-- **The coordinates of a map to a strip.** -/
theorem Leg.exists_coord {Δ : Type*} [TopologicalSpace Δ] (l : Γ.Leg) (g : C(Δ, W.W))
    (hg : ∀ q, g q ∈ l.strip) : ∃ c : C(Δ, ℝ × ℝ), (∀ q, c q ∈ stripBox) ∧
      ∀ o q, block (l.tip, o) ((c q).1, 0, (c q).2) = g q := by
  have : CompactSpace stripBox := isCompact_iff_compactSpace.1 isCompact_stripBox
  let σ : stripBox → W.W := fun p => block (l.tip, true) (p.1.1, 0, p.1.2)
  have hσ : Topology.IsEmbedding σ :=
    ((continuousOn_iff_continuous_domRestrict.1
      (continuousOn_strip (l.tip, true))).isClosedEmbedding
      (injOn_iff_injective.1 (injOn_strip _))).isEmbedding
  have hg' : ∀ q, ∃ p, σ p = g q := fun q => by
    obtain ⟨p, hp, h⟩ := (l.strip_eq true).subset (hg q)
    exact ⟨⟨p, hp⟩, h⟩
  choose c hc using hg'
  have hcc : Continuous c := hσ.continuous_iff.2 (by
    rw [show σ ∘ c = g from funext hc]
    exact g.continuous)
  exact ⟨⟨fun q => (c q).1, by fun_prop⟩, fun q => (c q).2, fun o q =>
    (block_zero_eq l.tip o true (c q).2).trans (hc q)⟩

end FurtherTheory.GraphHQFT.RibbonGraph

end
