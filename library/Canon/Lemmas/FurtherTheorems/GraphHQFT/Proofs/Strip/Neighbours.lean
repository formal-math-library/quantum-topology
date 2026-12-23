/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Coordinates

/-!
# Neighbours among the blocks of a thickened graph

A block meets its neighbours along the strip, across the middle of the arc and across the gap next
to its place on the coupon.

## Main definitions

* `FurtherTheory.GraphHQFT.RibbonGraph.Leg.next`: the neighbour across a gap.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.block_eq_cases`: blocks meet their neighbours only.
-/

open Set RibbonGraphB
open FieldTheoryResults.SurgeryHQFT (box)
open scoped Manifold

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {n : Bool → ℕ}

theorem nextSide_nextSide (a : Port n × Bool) : nextSide (nextSide a) = a := by
  rcases way_eq_cases (nextSide a) a (s := 2) (t := 2) (by norm_num) (by norm_num)
    (way_nextSide a) with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, h⟩
  · rw [h, h]
  · norm_num at h
  · exact h.symm

/-- The two sides of a gap, as seen from the places next to it, with the bases run upwards. -/
theorem nextSide_bne (a : Port n × Bool) :
    ((nextSide a).2 != (nextSide a).1.1) = !(a.2 != a.1.1) := by
  obtain ⟨⟨top, i⟩, o⟩ := a
  cases o <;> simp only [nextSide] <;> split_ifs <;> cases top <;> rfl

/-- **All half-sectors of a coupon are neighbours of neighbours.** -/
theorem nextSide_connected {r : Port n × Bool → Port n × Bool → Prop} (hr : Equivalence r)
    (h₁ : ∀ a, r a (nextSide a)) (h₂ : ∀ l o, r (l, o) (l, !o)) (a b : Port n × Bool) : r a b := by
  have side : ∀ l o o', r (l, o) (l, o') := by
    intro l o o'
    obtain rfl | rfl : o' = o ∨ o' = !o := by cases o <;> cases o' <;> simp
    exacts [hr.refl _, h₂ _ _]
  have low : ∀ top i (hi : i < n top),
      r (⟨top, i, hi⟩, false) (⟨top, 0, i.zero_le.trans_lt hi⟩, false) := by
    intro top i
    induction i with
    | zero => exact fun _ => hr.refl _
    | succ i ih =>
      intro hi
      have := h₁ (⟨top, i + 1, hi⟩, false)
      simp only [nextSide, Nat.succ_pos, if_true, Nat.add_sub_cancel] at this
      exact hr.trans this (hr.trans (side _ _ _) (ih _))
  obtain ⟨⟨top, i, hi⟩, o⟩ := a
  obtain ⟨⟨top', j, hj⟩, o'⟩ := b
  refine hr.trans (side _ _ false) (hr.trans (low _ _ hi) (hr.trans ?_
    (hr.symm (hr.trans (side _ _ false) (low _ _ hj)))))
  obtain rfl | rfl : top' = top ∨ top' = !top := by cases top <;> cases top' <;> simp
  · exact hr.refl _
  · have := h₁ (⟨top, 0, i.zero_le.trans_lt hi⟩, false)
    simpa [nextSide, j.zero_le.trans_lt hj] using this

namespace RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W}

/-- In a closed manifold all ends of arcs are on coupons. -/
theorem exists_tip (hW : (𝓡∂ (2 + 1)).boundary W.W = ∅) (h : Fin Γ.arcs × Bool) :
    ∃ l : Γ.Leg, l.tip = h := by
  by_contra hl
  obtain ⟨U, -, hU, -, -, H⟩ := Γ.isThick_arc h.1
  have hm : ((1 / 2, level h.2, 0) : ℝ × ℝ × ℝ) ∈ box := ⟨by norm_num, level_mem _, by norm_num⟩
  have := (H _ ⟨hU hm, fun _ => hm.2.1.1, fun _ => hm.2.1.2⟩).2.1.2
    ⟨h.2, fun c top hc => hl ?_, rfl⟩
  · rwa [hW] at this
  · obtain ⟨i, hi⟩ := List.get_of_mem hc
    exact ⟨⟨c, top, i⟩, hi⟩

/-- The neighbour of a side of a strip across the gap of the coupon. -/
def Leg.next (a : Γ.Leg × Bool) : Γ.Leg × Bool :=
  let b := nextSide (a.1.2, a.2 != a.1.2.1)
  (⟨a.1.1, b.1⟩, b.2 != b.1.1)

theorem Leg.next_next (a : Γ.Leg × Bool) : Leg.next (Leg.next a) = a := by
  have h : ∀ o top : Bool, ((o != top) != top) = o := by decide
  obtain ⟨⟨c, l⟩, o⟩ := a
  simp only [Leg.next, h, Prod.mk.eta, nextSide_nextSide]

theorem Leg.next_snd (a : Γ.Leg × Bool) : (Leg.next a).2 = !a.2 := by
  have h : ∀ o top : Bool, ((o != top) != top) = o := by decide
  exact (nextSide_bne _).trans (congrArg _ (h _ _))

theorem armBlock_eq_cases {a b : Γ.Flank} {p q : ℝ × ℝ × ℝ} (hp : p ∈ box) (hq : q ∈ box)
    (h : armBlock a p = armBlock b q) : (b.1 = a.1 ∧ (b.2 = a.2 ∨ p.2.1 = 0)) ∨
      (p.1 = 0 ∧ q.1 = 0 ∧ b.1 = (a.1.1, !a.1.2) ∧ (b.2 = !a.2 ∨ p.2.1 = 0)) := by
  obtain ⟨⟨r, e⟩, o⟩ := a
  obtain ⟨⟨r', e'⟩, o'⟩ := b
  have hp' := arm_mem_box ((r, e), o) hp
  have hq' := arm_mem_box ((r', e'), o') hq
  obtain rfl : r = r' := by
    by_contra hr
    exact (Γ.arc_disjoint r r' hr).ne_of_mem (mem_image_of_mem _ hp') (mem_image_of_mem _ hq') h
  obtain ⟨hs, ht, -⟩ := (Prod.ext_iff.1 (Γ.injOn_thick (.inl r) hp' hq' h)).imp_right Prod.ext_iff.1
  obtain ⟨⟨h₀, -⟩, ⟨h₁, -⟩, -⟩ := hp
  obtain ⟨⟨h₀', -⟩, ⟨h₁', -⟩, -⟩ := hq
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_eq_mul] at hs ht
  revert hs ht
  cases e <;> cases e' <;> cases o <;> cases o' <;> simp [level, outward] <;> intro hs ht <;>
    first | linarith | (constructor <;> first | linarith | (constructor <;> linarith))

theorem seatBlock_eq_cases {l l' : Γ.Leg} {o o' : Bool} {p q : ℝ × ℝ × ℝ} (hp : p ∈ box)
    (hq : q ∈ box) (h : seatBlock l o p = seatBlock l' o' q) : (l' = l ∧ (o' = o ∨ p.2.1 = 0)) ∨
      (p.1 = 1 ∧ q.1 = 1 ∧ l'.1 = l.1 ∧ ((l', o') = Leg.next (l, o) ∨ p.2.1 = 0)) := by
  obtain ⟨c, l⟩ := l
  obtain ⟨c', l'⟩ := l'
  obtain ⟨hp₁, hp₂⟩ := seat_mem (Leg.sectors ⟨c, l⟩) (l, o != l.1) hp
  obtain ⟨hq₁, hq₂⟩ := seat_mem (Leg.sectors ⟨c', l'⟩) (l', o' != l'.1) hq
  obtain rfl : c = c' := by
    by_contra hc
    exact (Γ.coupon_disjoint c c' hc).ne_of_mem (mem_image_of_mem _ hp₂) (mem_image_of_mem _ hq₂) h
  obtain ⟨hs, ht, -⟩ := (Prod.ext_iff.1 (Γ.injOn_thick (.inr c) hp₂ hq₂ h)).imp_right Prod.ext_iff.1
  have hb : ∀ o o' top : Bool, (o != top) = (o' != top) → o' = o := by decide
  have hb' : ∀ o top : Bool, ((o != top) != top) = o := by decide
  have h₀ : ∀ {x : ℝ}, 1 - x = 0 → x = 1 := fun h => by linarith
  rcases (Leg.sectors (Γ := Γ) ⟨c, l⟩).eq_cases _ _ _ hp₁ _ hq₁ (Prod.ext hs ht) with
    ⟨h₁, -⟩ | ⟨h₁, -, h₂⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂⟩
  · obtain ⟨rfl, ho⟩ := Prod.ext_iff.1 h₁
    exact Or.inl ⟨rfl, Or.inl (hb _ _ _ ho)⟩
  · obtain rfl : l = l' := h₂
    exact Or.inl ⟨rfl, Or.inr h₁⟩
  · refine Or.inr ⟨h₀ h₁, h₀ ((Prod.ext_iff.1 h₂).1.symm.trans h₁), rfl, Or.inl ?_⟩
    simp only [Leg.next, ← h₃, hb']
  · exact Or.inr ⟨h₀ (Prod.ext_iff.1 h₁).1, h₀ (Prod.ext_iff.1 h₂).1, rfl,
      Or.inr (Prod.ext_iff.1 h₁).2⟩

/-- Blocks meet in the middle of an arc. -/
theorem block_zero_not (a : Γ.Flank) (u : ℝ × ℝ) :
    block ((a.1.1, !a.1.2), !a.2) (0, u) = block a (0, u) := by
  have key : ∀ a : Γ.Flank, block a (0, u) = armBlock a (0, u) := by
    rintro ⟨h, o⟩
    by_cases hl : ∃ l : Γ.Leg, l.tip = h
    · obtain ⟨l, rfl⟩ := hl
      rw [block_arm l o (by norm_num), mul_zero]
    · exact block_free hl _
  have h : ((!a.2) == !a.1.2) = (a.2 == a.1.2) := by cases a.2 <;> cases a.1.2 <;> rfl
  rw [key, key]
  simp only [armBlock, AffineMap.lineMap_apply_zero, h]

/-- Blocks meet in the gaps of a coupon. -/
theorem block_one_next (a : Γ.Leg × Bool) {u : ℝ × ℝ} (hu : u ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    block ((Leg.next a).1.tip, (Leg.next a).2) (1, u) = block (a.1.tip, a.2) (1, u) := by
  have hb : ∀ o top : Bool, ((o != top) != top) = o := by decide
  have h₁ : (2 * 1 - 1 : ℝ) = 1 := by norm_num
  have h₂ : (1, u) ∈ box := ⟨by norm_num, hu⟩
  rw [block_seat _ _ h₂ (by norm_num), block_seat _ _ h₂ (by norm_num)]
  simp only [seatBlock, Leg.next, hb, h₁, sub_self]
  have := (Leg.sectors a.1).map_next (a.1.2, a.2 != a.1.2.1) u.1 hu.1
  rw [← this]
  rfl

/-- **Blocks meet their neighbours only**: across the strip, in the middle of the arc and in the
gaps of the coupon.  In the middle line of a coupon all its blocks meet. -/
theorem block_eq_cases {a b : Γ.Flank} {p q : ℝ × ℝ × ℝ} (hp : p ∈ box) (hq : q ∈ box)
    (h : block a p = block b q) : (b.1 = a.1 ∧ (b.2 = a.2 ∨ p.2.1 = 0)) ∨
      (p.1 = 0 ∧ q.1 = 0 ∧ b.1 = (a.1.1, !a.1.2) ∧ (b.2 = !a.2 ∨ p.2.1 = 0)) ∨
      (p.1 = 1 ∧ q.1 = 1 ∧ ∃ l l' : Γ.Leg, l.tip = a.1 ∧ l'.tip = b.1 ∧ l'.1 = l.1 ∧
        ((l', b.2) = Leg.next (l, a.2) ∨ p.2.1 = 0)) := by
  have arm : ∀ {a b : Γ.Flank} {p q : ℝ × ℝ × ℝ} {l : Γ.Leg}, p ∈ box → q ∈ box → l.tip = b.1 →
      armBlock a p = seatBlock l b.2 q → b.1 = a.1 ∧ (b.2 = a.2 ∨ p.2.1 = 0) := by
    intro a b p q l hp hq hl h
    obtain ⟨h₁, l', hl'⟩ := arm_seat hp (seat_mem l.sectors (l.2, b.2 != l.2.1) hq).2 h
    obtain ⟨s, u⟩ := p
    obtain ⟨a, o⟩ := a
    obtain rfl : l'.tip = a := hl'
    obtain rfl : s = 1 := h₁
    rw [← hl]
    rcases seatBlock_eq_cases (p := (0, u)) ⟨by norm_num, hp.2⟩ hq
      ((armBlock_eq_seatBlock l' o hp.2.1 hp.2.2).symm.trans h) with ⟨rfl, h₁⟩ | ⟨h₁, -⟩
    exacts [⟨rfl, h₁⟩, (zero_ne_one h₁).elim]
  rcases block_cases a hp with ⟨s, hs, h₀, ha⟩ | ⟨l, hl, s, hs, h₀, ha⟩ <;>
    rcases block_cases b hq with ⟨s', hs', h₀', hb⟩ | ⟨l', hl', s', hs', h₀', hb⟩
  · rcases armBlock_eq_cases (p := (s, p.2)) (q := (s', q.2)) ⟨hs, hp.2⟩ ⟨hs', hq.2⟩
      ((ha _).symm.trans (h.trans (hb _))) with h | ⟨h₁, h₂, h⟩
    exacts [Or.inl h, Or.inr (Or.inl ⟨h₀.2 h₁, h₀'.2 h₂, h⟩)]
  · exact Or.inl (arm (p := (s, p.2)) (q := (s', q.2)) ⟨hs, hp.2⟩ ⟨hs', hq.2⟩ hl'
      ((ha _).symm.trans (h.trans (hb _ hq.2.1 _ hq.2.2))))
  · obtain ⟨h₁, h₂⟩ := arm (p := (s', q.2)) (q := (s, p.2)) ⟨hs', hq.2⟩ ⟨hs, hp.2⟩ hl
      ((hb _).symm.trans (h.symm.trans (ha _ hp.2.1 _ hp.2.2)))
    exact Or.inl ⟨h₁.symm, h₂.imp Eq.symm fun h₃ =>
      (congrArg Prod.fst (block_eq_block hp hq h).1).trans h₃⟩
  · rcases seatBlock_eq_cases (p := (s, p.2)) (q := (s', q.2)) ⟨hs, hp.2⟩ ⟨hs', hq.2⟩
      ((ha _ hp.2.1 _ hp.2.2).symm.trans (h.trans (hb _ hq.2.1 _ hq.2.2))) with
      ⟨rfl, h⟩ | ⟨h₁, h₂, h₃, h⟩
    · exact Or.inl ⟨hl'.symm.trans hl, h⟩
    · have h₁ : s = 1 := h₁
      have h₂ : s' = 1 := h₂
      exact Or.inr (Or.inr ⟨by linarith, by linarith, l, l', hl, hl', h₃, h⟩)

end RibbonGraph

end FurtherTheory.GraphHQFT

end
