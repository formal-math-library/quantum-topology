/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Exterior.Frontier
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Block

/-!
# How blocks of a thickened graph meet

The blocks fill the thickened graph.  They meet in points with equal coordinates away from the
strips and along the framing.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.block_eq_block`: where blocks meet.
* `FurtherTheory.GraphHQFT.RibbonGraph.iUnion_block`: the blocks fill the thickened graph.
* `FurtherTheory.GraphHQFT.RibbonGraph.block_mem_interior_iff`: its inner points.
* `FurtherTheory.GraphHQFT.RibbonGraph.block_mem_support`: the points of the graph.
-/

open Set RibbonGraphB
open FieldTheoryResults.SurgeryHQFT (box portPlace)
open scoped Manifold

noncomputable section

namespace FurtherTheory.GraphHQFT.RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W}

theorem portPlace_injective {n : ℕ} :
    Function.Injective fun i : Fin n => portPlace n i (1 / 2) := by
  intro i j h
  have hn : (0 : ℝ) < 4 * n - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast i.pos
    linarith
  have h' := (div_left_inj' hn.ne').1 h
  exact Fin.ext (by exact_mod_cast (by linarith : ((i : ℕ) : ℝ) = (j : ℕ)))

/-- An end of an arc is at one place only. -/
theorem Leg.injective_tip : Function.Injective (Leg.tip (Γ := Γ)) := by
  rintro ⟨c, top, i⟩ ⟨c', top', i'⟩ h
  have h₁ := Γ.arc_level c top i (s := 1 / 2) (z := 0) (by norm_num) (by norm_num)
  have h₂ := Γ.arc_level c' top' i' (s := 1 / 2) (z := 0) (by norm_num) (by norm_num)
  have h' : (Γ.legs c top).get i = (Γ.legs c' top').get i' := h
  rw [h'] at h₁
  have hb := joint_mem i ((Γ.legs c' top').get i').2 top (s := 1 / 2) (z := 0) (by norm_num)
    (by norm_num)
  have hb' := joint_mem i' ((Γ.legs c' top').get i').2 top' (s := 1 / 2) (z := 0) (by norm_num)
    (by norm_num)
  have he := h₁.symm.trans h₂
  obtain rfl : c = c' := by
    by_contra hc
    exact (Γ.coupon_disjoint c c' hc).ne_of_mem (mem_image_of_mem _ hb) (mem_image_of_mem _ hb') he
  have hj := Γ.injOn_thick (.inr c) hb hb' he
  have hk : ∀ (n i : ℕ) (e top : Bool),
      joint n i e top (1 / 2) 0 0 = (portPlace n i (1 / 2), level top, 0) := fun n i e top => by
    unfold joint
    split_ifs <;> norm_num
  rw [hk, hk] at hj
  obtain ⟨hp, ht, -⟩ := (Prod.ext_iff.1 hj).imp_right Prod.ext_iff.1
  obtain rfl := level_injective ht
  obtain rfl := portPlace_injective hp
  rfl

/-- A block next to a coupon in the box of the arc. -/
theorem block_arm (l : Γ.Leg) (o : Bool) {p : ℝ × ℝ × ℝ} (hp : p.1 ≤ 1 / 2) :
    block (l.tip, o) p = armBlock (l.tip, o) (2 * p.1, p.2) := by
  rw [block, dif_pos ⟨l, rfl⟩, if_pos hp]

/-- A block next to a coupon in the box of the coupon. -/
theorem block_seat (l : Γ.Leg) (o : Bool) {p : ℝ × ℝ × ℝ} (hb : p ∈ box) (hp : 1 / 2 ≤ p.1) :
    block (l.tip, o) p = seatBlock l o (2 * p.1 - 1, p.2) := by
  have h : ∃ l' : Γ.Leg, l'.tip = l.tip := ⟨l, rfl⟩
  rcases hp.eq_or_lt with hp | hp
  · rw [block_arm l o hp.ge]
    have := armBlock_eq_seatBlock l o hb.2.1 hb.2.2
    rw [show (2 * p.1 : ℝ) = 1 by linarith, show (1 - 1 : ℝ) = 0 by norm_num]
    exact this
  · rw [block, dif_pos h, if_neg (not_le.2 hp), Leg.injective_tip h.choose_spec]

theorem block_free {a : Γ.Flank} (h : ¬ ∃ l : Γ.Leg, l.tip = a.1) (p : ℝ × ℝ × ℝ) :
    block a p = armBlock a p := by
  rw [block, dif_neg h]

/-- A point of a block is in the box of the arc or of the coupon. -/
theorem block_cases (a : Γ.Flank) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    (∃ s ∈ Icc (0 : ℝ) 1, (p.1 = 0 ↔ s = 0) ∧ ∀ q, block a (p.1, q) = armBlock a (s, q)) ∨
      ∃ l : Γ.Leg, l.tip = a.1 ∧ ∃ s ∈ Icc (0 : ℝ) 1, s = 2 * p.1 - 1 ∧
        ∀ y ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1,
          block a (p.1, y, z) = seatBlock l a.2 (s, y, z) := by
  obtain ⟨⟨h₀, h₁⟩, -⟩ := hp
  by_cases h : ∃ l : Γ.Leg, l.tip = a.1
  · obtain ⟨l, hl⟩ := h
    obtain ⟨a, o⟩ := a
    obtain rfl : l.tip = a := hl
    rcases le_total p.1 (1 / 2) with h | h
    · exact Or.inl ⟨2 * p.1, ⟨by linarith, by linarith⟩, by simp, fun q => block_arm l o h⟩
    · exact Or.inr ⟨l, rfl, 2 * p.1 - 1, ⟨by linarith, by linarith⟩, rfl, fun y hy z hz =>
        block_seat l o ⟨⟨h₀, h₁⟩, hy, hz⟩ h⟩
  · exact Or.inl ⟨p.1, ⟨h₀, h₁⟩, Iff.rfl, fun q => block_free h _⟩

theorem arm_arm {a b : Γ.Flank} {p q : ℝ × ℝ × ℝ} (hp : p ∈ box) (hq : q ∈ box)
    (h : armBlock a p = armBlock b q) :
    p.2 = q.2 ∧ (p.2.1 = 0 ∨ ∀ u, armBlock a (p.1, u) = armBlock b (q.1, u)) := by
  obtain ⟨⟨r, e⟩, o⟩ := a
  obtain ⟨⟨r', e'⟩, o'⟩ := b
  have hp' := arm_mem_box ((r, e), o) hp
  have hq' := arm_mem_box ((r', e'), o') hq
  obtain rfl : r = r' := by
    by_contra hr
    exact (Γ.arc_disjoint r r' hr).ne_of_mem (mem_image_of_mem _ hp') (mem_image_of_mem _ hq') h
  obtain ⟨hs, ht, hz⟩ :=
    (Prod.ext_iff.1 (Γ.injOn_thick (.inl r) hp' hq' h)).imp_right Prod.ext_iff.1
  simp only at hs ht hz
  obtain ⟨s, y, z⟩ := p
  obtain ⟨s', y', z'⟩ := q
  obtain ⟨⟨h₀, h₁⟩, ⟨h₂, h₃⟩, -⟩ := hp
  obtain ⟨⟨h₀', h₁'⟩, ⟨h₂', h₃'⟩, -⟩ := hq
  simp only at hs ht hz h₀ h₁ h₂ h₃ h₀' h₁' h₂' h₃'
  obtain rfl : z = z' := hz
  -- the sides
  have hy : y = y' ∧ (y = 0 ∨ (o == e) = (o' == e')) := by
    revert hs
    cases (o == e) <;> cases (o' == e') <;> simp only [outward] <;> intro hs <;>
      norm_num at hs ⊢ <;> first | linarith | (constructor <;> linarith)
  obtain ⟨rfl, hy⟩ := hy
  refine ⟨rfl, hy.imp_right fun ho u => ?_⟩
  have ht' : (AffineMap.lineMap (1 / 2) (level e) s : ℝ) =
    AffineMap.lineMap (1 / 2) (level e') s' := ht
  simp only [armBlock, ho, ht']

theorem seat_seat {l l' : Γ.Leg} {o o' : Bool} {p q : ℝ × ℝ × ℝ} (hp : p ∈ box) (hq : q ∈ box)
    (h : seatBlock l o p = seatBlock l' o' q) :
    p.1 = q.1 ∧ p.2 = q.2 ∧ (p.2.1 = 0 ∨ ∀ y ∈ Icc (0 : ℝ) 1, ∀ z,
      seatBlock l o (p.1, y, z) = seatBlock l' o' (q.1, y, z)) := by
  obtain ⟨c, l⟩ := l
  obtain ⟨c', l'⟩ := l'
  obtain ⟨hp₁, hp₂⟩ := seat_mem (Leg.sectors ⟨c, l⟩) (l, o != l.1) hp
  obtain ⟨hq₁, hq₂⟩ := seat_mem (Leg.sectors ⟨c', l'⟩) (l', o' != l'.1) hq
  obtain rfl : c = c' := by
    by_contra hc
    exact (Γ.coupon_disjoint c c' hc).ne_of_mem (mem_image_of_mem _ hp₂) (mem_image_of_mem _ hq₂) h
  obtain ⟨hs, ht, hz⟩ :=
    (Prod.ext_iff.1 (Γ.injOn_thick (.inr c) hp₂ hq₂ h)).imp_right Prod.ext_iff.1
  simp only at hz
  have hS : Leg.sectors (Γ := Γ) ⟨c, l'⟩ = Leg.sectors ⟨c, l⟩ := rfl
  rw [hS] at hs ht
  rcases (Leg.sectors (Γ := Γ) ⟨c, l⟩).eq_cases _ _ _ hp₁ _ hq₁ (Prod.ext hs ht) with
    ⟨h₁, h₂⟩ | ⟨h₁, h₂, -⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂⟩
  · obtain ⟨rfl, ho⟩ := Prod.ext_iff.1 h₁
    obtain rfl : o = o' := by
      revert ho
      cases o <;> cases o' <;> cases l.1 <;> simp
    obtain ⟨h₃, h₄⟩ := Prod.ext_iff.1 h₂
    have h₃ : p.1 = q.1 := sub_right_injective h₃
    exact ⟨h₃, Prod.ext h₄ hz, Or.inr fun y hy z => by rw [h₃]⟩
  · obtain ⟨h₃, h₄⟩ := Prod.ext_iff.1 h₂
    exact ⟨sub_right_injective h₃, Prod.ext h₄ hz, Or.inl h₁⟩
  · obtain ⟨h₄, h₅⟩ := Prod.ext_iff.1 h₂
    have h₄ : p.1 = q.1 := sub_right_injective h₄
    refine ⟨h₄, Prod.ext h₅ hz, Or.inr fun y hy z => ?_⟩
    have h₁ : 1 - p.1 = 0 := h₁
    simp only [seatBlock, ← h₄, h₁, hS]
    rw [h₃, Sectors.map_next _ _ _ hy]
  · obtain ⟨h₃, h₄⟩ := Prod.ext_iff.1 h₁
    obtain ⟨h₅, h₆⟩ := Prod.ext_iff.1 h₂
    exact ⟨sub_right_injective (h₃.trans h₅.symm), Prod.ext (h₄.trans h₆.symm) hz, Or.inl h₄⟩

/-- A point in the box of an arc that is on a coupon is at the end of the arc. -/
theorem arm_seat {a : Γ.Flank} {c : Fin Γ.coupons} {p q : ℝ × ℝ × ℝ} (hp : p ∈ box) (hq : q ∈ box)
    (h : armBlock a p = Γ.coupon c q) : p.1 = 1 ∧ ∃ l : Γ.Leg, l.tip = a.1 := by
  obtain ⟨e, top, hm, he⟩ := Γ.arc_coupon _ _ _ (arm_mem_box a hp) _ hq h
  obtain ⟨i, hi⟩ := List.get_of_mem hm
  obtain ⟨⟨h₀, h₁⟩, -⟩ := hp
  have ht : (AffineMap.lineMap (1 / 2) (level a.1.2) p.1 : ℝ) = level e := he
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_eq_mul] at ht
  have key : p.1 = 1 ∧ e = a.1.2 := by
    revert ht
    cases e <;> cases a.1.2 <;> simp only [level] <;> norm_num <;> intro ht <;> linarith
  exact ⟨key.1, ⟨c, top, i⟩, by rw [Leg.tip, hi, key.2]⟩

theorem arm_seat' {a : Γ.Flank} {l : Γ.Leg} {o : Bool} {p q : ℝ × ℝ × ℝ} (hp : p ∈ box)
    (hq : q ∈ box) (h : armBlock a p = seatBlock l o q) :
    p.2 = q.2 ∧ (p.2.1 = 0 ∨ ∀ y ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1,
      armBlock a (p.1, y, z) = seatBlock l o (q.1, y, z)) := by
  obtain ⟨h₁, l', hl⟩ := arm_seat hp (seat_mem l.sectors (l.2, o != l.2.1) hq).2 h
  obtain ⟨a, o'⟩ := a
  obtain rfl : l'.tip = a := hl
  obtain ⟨s, y, z⟩ := p
  obtain rfl : s = 1 := h₁
  have h' := (armBlock_eq_seatBlock l' o' hp.2.1 hp.2.2).symm.trans h
  obtain ⟨h₂, h₃, h₄⟩ := seat_seat (p := (0, y, z)) ⟨by norm_num, hp.2⟩ hq h'
  exact ⟨h₃, h₄.imp_right fun H y hy z hz =>
    (armBlock_eq_seatBlock l' o' hy hz).trans (H y hy z)⟩

/-- **Blocks meet in points with equal coordinates** across the strips, and if they meet away from a
strip they meet in the whole half-plane across it. -/
theorem block_eq_block {a b : Γ.Flank} {p q : ℝ × ℝ × ℝ} (hp : p ∈ box) (hq : q ∈ box)
    (h : block a p = block b q) : p.2 = q.2 ∧ (p.2.1 = 0 ∨ ∀ y ∈ Icc (0 : ℝ) 1,
      ∀ z ∈ Icc (-1 : ℝ) 1, block a (p.1, y, z) = block b (q.1, y, z)) := by
  rcases block_cases a hp with ⟨s, hs, -, ha⟩ | ⟨l, -, s, hs, -, ha⟩ <;>
    rcases block_cases b hq with ⟨s', hs', -, hb⟩ | ⟨l', -, s', hs', -, hb⟩
  · obtain ⟨h₁, h₂⟩ := arm_arm (p := (s, p.2)) (q := (s', q.2)) ⟨hs, hp.2⟩ ⟨hs', hq.2⟩
      ((ha _).symm.trans (h.trans (hb _)))
    exact ⟨h₁, h₂.imp_right fun H y _ z _ => (ha _).trans ((H _).trans (hb _).symm)⟩
  · obtain ⟨h₁, h₂⟩ := arm_seat' (p := (s, p.2)) (q := (s', q.2)) ⟨hs, hp.2⟩ ⟨hs', hq.2⟩
      ((ha _).symm.trans (h.trans (hb _ hq.2.1 _ hq.2.2)))
    exact ⟨h₁, h₂.imp_right fun H y hy z hz =>
      (ha _).trans ((H y hy z hz).trans (hb y hy z hz).symm)⟩
  · obtain ⟨h₁, h₂⟩ := arm_seat' (p := (s', q.2)) (q := (s, p.2)) ⟨hs', hq.2⟩ ⟨hs, hp.2⟩
      ((hb _).symm.trans (h.symm.trans (ha _ hp.2.1 _ hp.2.2)))
    refine ⟨h₁.symm, Or.imp (fun h₀ => (congrArg Prod.fst h₁).symm.trans h₀)
      (fun H y hy z hz => ?_) h₂⟩
    exact (ha y hy z hz).trans ((H y hy z hz).symm.trans (hb _).symm)
  · obtain ⟨-, h₁, h₂⟩ := seat_seat (p := (s, p.2)) (q := (s', q.2)) ⟨hs, hp.2⟩ ⟨hs', hq.2⟩
      ((ha _ hp.2.1 _ hp.2.2).symm.trans (h.trans (hb _ hq.2.1 _ hq.2.2)))
    exact ⟨h₁, h₂.imp_right fun H y hy z hz =>
      (ha y hy z hz).trans ((H y hy z).trans (hb y hy z hz).symm)⟩

theorem injOn_armBlock (a : Γ.Flank) : InjOn (armBlock a) box := by
  rintro p hp q hq h
  have h₁ := (arm_arm hp hq h).1
  refine Prod.ext ?_ h₁
  obtain ⟨-, ht⟩ := Prod.ext_iff.1
    (Γ.injOn_thick (.inl a.1.1) (arm_mem_box a hp) (arm_mem_box a hq) h)
  have ht : (AffineMap.lineMap (1 / 2) (level a.1.2) p.1 : ℝ) =
      AffineMap.lineMap (1 / 2) (level a.1.2) q.1 := congrArg Prod.fst ht
  exact AffineMap.lineMap_injective ℝ (by cases a.1.2 <;> norm_num [level]) ht

/-- Blocks are embedded. -/
theorem injOn_block (a : Γ.Flank) : InjOn (block a) box := by
  rintro p hp q hq h
  refine Prod.ext ?_ (block_eq_block hp hq h).1
  by_cases ha : ∃ l : Γ.Leg, l.tip = a.1
  · obtain ⟨l, hl⟩ := ha
    obtain ⟨a, o⟩ := a
    obtain rfl : l.tip = a := hl
    have key : ∀ {p q : ℝ × ℝ × ℝ}, p ∈ box → q ∈ box → block (l.tip, o) p = block (l.tip, o) q →
        p.1 ≤ 1 / 2 → 1 / 2 ≤ q.1 → p.1 = q.1 := by
      intro p q hp hq h h₁ h₂
      rw [block_arm l o h₁, block_seat l o hq h₂] at h
      have hp' : (2 * p.1, p.2) ∈ box := ⟨⟨by linarith [hp.1.1], by linarith⟩, hp.2⟩
      have hq' : (2 * q.1 - 1, q.2) ∈ box := ⟨⟨by linarith, by linarith [hq.1.2]⟩, hq.2⟩
      have h₃ : 2 * p.1 = 1 := (arm_seat hp' (seat_mem l.sectors (l.2, o != l.2.1) hq').2 h).1
      rw [h₃, armBlock_eq_seatBlock l o hp.2.1 hp.2.2] at h
      have h₄ := (seat_seat (p := (0, p.2)) ⟨by norm_num, hp.2⟩ hq' h).1
      simp only at h₄
      linarith
    rcases le_total p.1 (1 / 2) with h₁ | h₁ <;> rcases le_total q.1 (1 / 2) with h₂ | h₂
    · rw [block_arm l o h₁, block_arm l o h₂] at h
      have := congrArg Prod.fst (injOn_armBlock _ (x₁ := (2 * p.1, p.2)) (x₂ := (2 * q.1, q.2))
        ⟨⟨by linarith [hp.1.1], by linarith⟩, hp.2⟩ ⟨⟨by linarith [hq.1.1], by linarith⟩, hq.2⟩ h)
      simp only at this
      linarith
    · exact key hp hq h h₁ h₂
    · exact (key hq hp h.symm h₂ h₁).symm
    · rw [block_seat l o hp h₁, block_seat l o hq h₂] at h
      have := (seat_seat (p := (2 * p.1 - 1, p.2)) (q := (2 * q.1 - 1, q.2))
        ⟨⟨by linarith, by linarith [hp.1.2]⟩, hp.2⟩ ⟨⟨by linarith, by linarith [hq.1.2]⟩, hq.2⟩ h).1
      simp only at this
      linarith
  · rw [block_free ha, block_free ha] at h
    exact congrArg Prod.fst (injOn_armBlock a hp hq h)

/-- The point of a block in the box of an arc. -/
theorem exists_block_eq_armBlock (a : Γ.Flank) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ s' ∈ Icc (0 : ℝ) 1, ∀ u, block a (s', u) = armBlock a (s, u) := by
  by_cases ha : ∃ l : Γ.Leg, l.tip = a.1
  · obtain ⟨l, hl⟩ := ha
    obtain ⟨a, o⟩ := a
    obtain rfl : l.tip = a := hl
    refine ⟨s / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, fun u => ?_⟩
    rw [block_arm l o (by simpa using by linarith [hs.2])]
    simp only
    rw [mul_div_cancel₀ _ two_ne_zero]
  · exact ⟨s, hs, fun u => block_free ha _⟩

/-- A point in the box of a coupon with an arc is in a block. -/
theorem exists_block_eq_coupon (l₀ : Γ.Leg) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    ∃ a : Γ.Flank, ∃ q ∈ box, block a q = Γ.coupon l₀.1 p := by
  obtain ⟨x, t, z⟩ := p
  obtain ⟨hx, ht, hz⟩ := hp
  obtain ⟨⟨l, o⟩, ⟨x', y⟩, ⟨hx', hy⟩, hm⟩ := l₀.sectors.exists_map_eq (x, t) ⟨hx, ht⟩
  have h₀ : 0 ≤ x' := hx'.1
  have h₁ : x' ≤ 1 := hx'.2
  let l' : Γ.Leg := ⟨l₀.1, l⟩
  have hb : (1 - x' / 2, y, z) ∈ box := ⟨⟨by linarith, by linarith⟩, hy, hz⟩
  refine ⟨(l'.tip, o != l.1), _, hb, ?_⟩
  rw [block_seat l' _ hb (by simpa using by linarith)]
  have hS : Leg.sectors (Γ := Γ) l' = l₀.sectors := rfl
  have ho : ((o != l.1) != l.1) = o := by cases o <;> cases l.1 <;> rfl
  simp only [seatBlock]
  rw [hS, show ((o != l.1) != l'.2.1) = o from ho, show 1 - (2 * (1 - x' / 2) - 1) = x' by ring]
  exact congrArg (fun q : ℝ × ℝ => Γ.coupon l₀.1 (q.1, q.2, z)) hm

/-- The sides of an arc cover its box. -/
theorem exists_armBlock_eq (r : Fin Γ.arcs) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    ∃ e o, ∃ q ∈ box, armBlock ((r, e), o) q = Γ.arc r p := by
  obtain ⟨x, t, z⟩ := p
  obtain ⟨⟨hx₀, hx₁⟩, ⟨ht₀, ht₁⟩, hz⟩ := hp
  simp only at hx₀ hx₁ ht₀ ht₁
  obtain ⟨e, s, hs, he⟩ : ∃ e : Bool, ∃ s ∈ Icc (0 : ℝ) 1,
      (AffineMap.lineMap (1 / 2) (level e) s : ℝ) = t := by
    rcases le_total t (1 / 2) with h | h
    · exact ⟨false, 1 - 2 * t, ⟨by linarith, by linarith⟩, by
        rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_eq_mul, level]
        norm_num
        ring⟩
    · exact ⟨true, 2 * t - 1, ⟨by linarith, by linarith⟩, by
        rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_eq_mul, level]
        norm_num
        ring⟩
  obtain ⟨b, y, hy, hb⟩ : ∃ b : Bool, ∃ y ∈ Icc (0 : ℝ) 1, 1 / 2 + outward b * (y / 2) = x := by
    rcases le_total x (1 / 2) with h | h
    · exact ⟨false, 1 - 2 * x, ⟨by linarith, by linarith⟩, by simp only [outward]; norm_num; ring⟩
    · exact ⟨true, 2 * x - 1, ⟨by linarith, by linarith⟩, by simp only [outward]; norm_num; ring⟩
  have : ((b == e) == e) = b := by cases b <;> cases e <;> rfl
  exact ⟨e, b == e, (s, y, z), ⟨hs, hy, hz⟩, by simp only [armBlock, this, he, hb]⟩

/-- A point in the box of an arc is in a block. -/
theorem exists_block_eq_arc (r : Fin Γ.arcs) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    ∃ a : Γ.Flank, ∃ q ∈ box, block a q = Γ.arc r p := by
  obtain ⟨e, o, q, hq, h⟩ := Γ.exists_armBlock_eq r hp
  obtain ⟨s, hs, h'⟩ := exists_block_eq_armBlock (Γ := Γ) ((r, e), o) hq.1
  exact ⟨_, (s, q.2), ⟨hs, hq.2⟩, (h' _).trans h⟩

/-- **The blocks fill the thickened graph**, if every coupon has an arc. -/
theorem iUnion_block (hΓ : ∀ c, ∃ top, Γ.legs c top ≠ []) :
    ⋃ a : Γ.Flank, block a '' box = Γ.body := by
  refine subset_antisymm (iUnion_subset fun a => ?_) fun w hw => ?_
  · rintro _ ⟨p, hp, rfl⟩
    refine Γ.mem_body_iff.2 ?_
    rcases block_cases a hp with ⟨s, hs, -, ha⟩ | ⟨l, -, s, hs, -, ha⟩
    · rw [show block a p = _ from ha p.2]
      exact Or.inr ⟨_, mem_image_of_mem _ (arm_mem_box (p := (s, p.2)) a ⟨hs, hp.2⟩)⟩
    · rw [show block a p = _ from ha _ hp.2.1 _ hp.2.2]
      exact Or.inl ⟨l.1, mem_image_of_mem _ (seat_mem l.sectors (l.2, a.2 != l.2.1)
        (p := (s, p.2)) ⟨hs, hp.2⟩).2⟩
  · rcases Γ.mem_body_iff.1 hw with ⟨c, p, hp, rfl⟩ | ⟨r, p, hp, rfl⟩
    · obtain ⟨top, h⟩ := hΓ c
      obtain ⟨a, q, hq, h⟩ := exists_block_eq_coupon ⟨c, top, 0, List.length_pos_of_ne_nil h⟩ hp
      exact mem_iUnion.2 ⟨a, q, hq, h⟩
    · obtain ⟨a, q, hq, h⟩ := exists_block_eq_arc r hp
      exact mem_iUnion.2 ⟨a, q, hq, h⟩

theorem mem_frontier_unitSquare {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    q ∈ frontier unitSquare ↔ q.1 = 0 ∨ q.1 = 1 ∨ ∃ top, q.2 = level top := by
  have hc : IsClosed unitSquare := isClosed_Icc.prod isClosed_Icc
  rw [hc.frontier_eq, unitSquare, interior_prod_eq, interior_Icc, Bool.exists_bool]
  obtain ⟨⟨h₀, h₁⟩, h₂, h₃⟩ := hq
  simp only [mem_sdiff, mem_prod, mem_Icc, mem_Ioo, h₀, h₁, h₂, h₃, and_self, true_and, level]
  constructor
  · intro h
    by_contra! h'
    exact h ⟨⟨lt_of_le_of_ne h₀ (Ne.symm h'.1), lt_of_le_of_ne h₁ h'.2.1⟩,
      lt_of_le_of_ne h₂ (Ne.symm (by simpa using h'.2.2.1)),
        lt_of_le_of_ne h₃ (by simpa using h'.2.2.2)⟩
  · rintro (h | h | h | h) ⟨⟨h₄, h₅⟩, h₆, h₇⟩ <;> first | linarith | (norm_num at h; linarith)

/-- The sides of a coupon are those of its half-sectors. -/
theorem mem_couponSides_iff {n : Bool → ℕ} (S : Sectors n) (b : Port n × Bool) {p : ℝ × ℝ}
    (hp : p ∈ unitSquare) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    ((S.map b p).1, (S.map b p).2, z) ∈ couponSides n ↔ p.2 = 1 ∨ |z| = 1 := by
  have hq := S.mapsTo b hp
  have hf := (mem_frontier_unitSquare hq).symm.trans (S.edge_iff b p hp)
  obtain ⟨x, y⟩ := p
  obtain ⟨⟨hx₀, hx₁⟩, hy⟩ := hp
  have hx₀ : 0 ≤ x := hx₀
  have hx₁ : x ≤ 1 := hx₁
  have hz' : |z| = 1 ↔ z = -1 ∨ z = 1 := by
    rw [abs_eq zero_le_one, or_comm]
  -- points on a port
  have hport : x = 1 → y < 1 → S.map b (x, y) ∉ {q | q.1 = 0 ∨ q.1 = 1} ∧ ∀ top,
      (S.map b (x, y)).2 = level top → ∃ i : Fin (n top),
        (S.map b (x, y)).1 ∈ Ioo (portPlace (n top) i 0) (portPlace (n top) i 1) := by
    rintro rfl hy'
    rw [S.map_port b y hy]
    have hm : 1 / 2 + outward b.2 * (y / 2) ∈ Ioo (0 : ℝ) 1 := by
      have := hy.1
      cases b.2 <;> simp only [outward] <;> constructor <;> norm_num <;> linarith
    have h₁ := HQFTExterior.portPlace_strictMono b.1.2 hm.1
    have h₂ := HQFTExterior.portPlace_strictMono b.1.2 hm.2
    have h₃ := portPlace_mem b.1.2 (s := 0) (by norm_num)
    have h₄ := portPlace_mem b.1.2 (s := 1) (by norm_num)
    refine ⟨fun h => h.elim (fun h => (h₃.1.trans_lt h₁).ne' h) fun h => (h₂.trans_le h₄.2).ne h,
      fun top h => ?_⟩
    obtain rfl : b.1.1 = top := level_injective h
    exact ⟨b.1.2, h₁, h₂⟩
  constructor
  · rintro ⟨-, h⟩
    by_contra! h'
    have hy' : y < 1 := lt_of_le_of_ne hy.2 h'.1
    have hn : ¬ (z = -1 ∨ z = 1) := fun h => h'.2 (hz'.2 h)
    have h₀ : x = 1 ∨ y = 1 := hf.1 (by
      rcases h with h | h | h | h | ⟨top, h, -⟩
      exacts [Or.inl h, Or.inr (Or.inl h), (hn (Or.inl h)).elim, (hn (Or.inr h)).elim,
        Or.inr (Or.inr ⟨top, h⟩)])
    obtain ⟨h₁, h₂⟩ := hport (h₀.resolve_right h'.1) hy'
    rcases h with h | h | h | h | ⟨top, h, h₃⟩
    · exact h₁ (Or.inl h)
    · exact h₁ (Or.inr h)
    · exact hn (Or.inl h)
    · exact hn (Or.inr h)
    · obtain ⟨i, hi⟩ := h₂ top h
      exact h₃ i hi
  · intro h
    refine ⟨⟨hq.1, hq.2, hz⟩, ?_⟩
    rcases h with h | h
    · obtain rfl : y = 1 := h
      rcases hf.2 (Or.inr rfl) with h | h | ⟨top, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨top, h, fun i hi => ?_⟩)))
        obtain ⟨s, hs, he⟩ := (HQFTExterior.mem_port_iff i).1 (Ioo_subset_Icc_self hi)
        obtain ⟨o, y', hy', rfl⟩ :
            ∃ o : Bool, ∃ y' ∈ Icc (0 : ℝ) 1, 1 / 2 + outward o * (y' / 2) = s := by
          rcases le_total s (1 / 2) with h | h
          · exact ⟨false, 1 - 2 * s, ⟨by linarith, by linarith [hs.1]⟩, by
              simp only [outward]; norm_num; ring⟩
          · exact ⟨true, 2 * s - 1, ⟨by linarith, by linarith [hs.2]⟩, by
              simp only [outward]; norm_num; ring⟩
        have hm : S.map (⟨top, i⟩, o) (1, y') = S.map b (x, 1) := by
          rw [S.map_port _ _ hy']
          exact Prod.ext he h.symm
        have hlt : y' < 1 := by
          refine lt_of_le_of_ne hy'.2 ?_
          rintro rfl
          have hi : (S.map b (x, 1)).1 ∈ Ioo (portPlace (n top) i 0) (portPlace (n top) i 1) := hi
          rw [← he] at hi
          cases o
          · refine lt_irrefl _ (hi.1.trans_eq ?_)
            norm_num [outward]
          · refine lt_irrefl _ (LE.le.trans_lt (le_of_eq ?_) hi.2)
            norm_num [outward]
        rcases S.eq_cases _ _ _ ⟨by norm_num, hy'⟩ _ ⟨⟨hx₀, hx₁⟩, hy⟩ hm with
          ⟨-, h⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h⟩
        · exact hlt.ne (congrArg Prod.snd h)
        · exact hlt.ne (congrArg Prod.snd h)
        · exact hlt.ne (congrArg Prod.snd h)
        · exact one_ne_zero (congrArg Prod.snd h)
    · rcases hz'.1 h with h | h
      exacts [Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr (Or.inl h)))]

/-- A block in the box of the arc is off the coupons or, at its end, in the box of a coupon. -/
theorem arm_cases (a : Γ.Flank) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (∀ u ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ c, armBlock a (s, u) ∉ Γ.coupon c '' box) ∨
      ∃ l : Γ.Leg, ∀ u ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
        armBlock a (s, u) = seatBlock l a.2 (0, u) := by
  by_cases h : ∀ u ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ c, armBlock a (s, u) ∉ Γ.coupon c '' box
  · exact Or.inl h
  push Not at h
  obtain ⟨u, hu, c, q, hq, h⟩ := h
  obtain ⟨h₁, l, hl⟩ := arm_seat (p := (s, u)) ⟨hs, hu⟩ hq h.symm
  obtain rfl : s = 1 := h₁
  obtain ⟨a, o⟩ := a
  obtain rfl : l.tip = a := hl
  exact Or.inr ⟨l, fun u hu => armBlock_eq_seatBlock l o hu.1 hu.2⟩

/-- A half-plane across a block is in the box of a coupon, or in that of an arc off the coupons. -/
theorem plane_cases (a : Γ.Flank) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (∃ s' ∈ Icc (0 : ℝ) 1,
      (∀ u ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, block a (s, u) = armBlock a (s', u)) ∧
      ∀ u ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ c, block a (s, u) ∉ Γ.coupon c '' box) ∨
      ∃ l : Γ.Leg, ∃ s' ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
        block a (s, u) = seatBlock l a.2 (s', u) := by
  rcases block_cases a (p := (s, 0, 0)) ⟨hs, by norm_num, by norm_num⟩ with
    ⟨s', hs', -, h⟩ | ⟨l, -, s', hs', -, h⟩
  · rcases arm_cases a hs' with h' | ⟨l, h'⟩
    · exact Or.inl ⟨s', hs', fun u _ => h u, fun u hu => (h u).symm ▸ h' u hu⟩
    · exact Or.inr ⟨l, 0, by norm_num, fun u hu => (h u).trans (h' u hu)⟩
  · exact Or.inr ⟨l, s', hs', fun u hu => h _ hu.1 _ hu.2⟩

/-- The inner points of the blocks are inside the thickened graph. -/
theorem block_mem_interior_iff {a : Γ.Flank} {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    block a p ∈ interior Γ.body ↔ p.2.1 < 1 ∧ |p.2.2| < 1 := by
  have hy : p.2.1 < 1 ↔ p.2.1 ≠ 1 := lt_iff_le_and_ne.trans (and_iff_right hp.2.1.2)
  have hz : |p.2.2| < 1 ↔ |p.2.2| ≠ 1 := lt_iff_le_and_ne.trans (and_iff_right (abs_le.2 hp.2.2))
  rw [hy, hz, ← not_or]
  rcases plane_cases a hp.1 with ⟨s, hs, h, h'⟩ | ⟨l, s, hs, h⟩
  · have hm := arm_mem_box (p := (s, p.2)) a ⟨hs, hp.2⟩
    have e := h _ hp.2
    rw [show block a p = _ from e]
    refine (Γ.arc_mem_interior_iff a.1.1 hm fun c hc => h' _ hp.2 c (e ▸ hc)).trans (not_congr ?_)
    have hz' : |p.2.2| = 1 ↔ p.2.2 = -1 ∨ p.2.2 = 1 := by rw [abs_eq zero_le_one, or_comm]
    rw [hz']
    have h₀ := hp.2.1.1
    constructor
    · rintro ⟨-, h | h | h | h⟩
      · refine Or.inl ?_
        revert h
        cases (a.2 == a.1.2) <;> simp only [outward] <;> intro h <;> norm_num at h <;> linarith
      · refine Or.inl ?_
        revert h
        cases (a.2 == a.1.2) <;> simp only [outward] <;> intro h <;> norm_num at h <;> linarith
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · refine fun h => ⟨hm, ?_⟩
      rcases h with h | h | h
      · simp only [h]
        cases (a.2 == a.1.2) <;> norm_num [outward]
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
  · rw [show block a p = _ from h _ hp.2]
    obtain ⟨h₁, h₂⟩ := seat_mem l.sectors (l.2, a.2 != l.2.1) (p := (s, p.2)) ⟨hs, hp.2⟩
    refine (Γ.coupon_mem_interior_iff l.1 h₂).trans (not_congr ?_)
    exact mem_couponSides_iff l.sectors _ h₁ hp.2.2

theorem coupon_mem_support_iff (c : Fin Γ.coupons) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    Γ.coupon c p ∈ Γ.support ↔ p.2.2 = 0 :=
  ⟨fun h => by_contra fun hz => Γ.thick_notMem (.inr c) hp hz h, fun h =>
    Or.inl (mem_iUnion.2 ⟨c, mem_image_of_mem _ ⟨hp.1, hp.2.1, h⟩⟩)⟩

/-- Off the coupons a half-plane across a strip meets the graph in the middle of the strip. -/
theorem armBlock_mem_support (a : Γ.Flank) {p : ℝ × ℝ × ℝ} (hp : p ∈ box)
    (h : ∀ c, armBlock a p ∉ Γ.coupon c '' box) : armBlock a p ∈ Γ.support ↔ p.2 = 0 := by
  have hm := arm_mem_box a hp
  constructor
  · rintro (hc | hr)
    · obtain ⟨c, q, hq, he⟩ := mem_iUnion.1 hc
      exact (h c ⟨q, ⟨hq.1, hq.2.1, by rw [show q.2.2 = 0 from hq.2.2]; norm_num⟩, he⟩).elim
    · obtain ⟨r, ⟨x, t, z⟩, ⟨rfl : x = 1 / 2, ht, rfl : z = 0⟩, he⟩ := mem_iUnion.1 hr
      have hq : ((1 / 2 : ℝ), t, (0 : ℝ)) ∈ box := ⟨by norm_num, ht, by norm_num⟩
      obtain rfl : r = a.1.1 := by
        by_contra hr
        exact (Γ.arc_disjoint r a.1.1 hr).ne_of_mem (mem_image_of_mem _ hq) (mem_image_of_mem _ hm)
          he
      have h₁ := Γ.injOn_thick (.inl a.1.1) hq hm he
      have h₂ : (1 / 2 : ℝ) = 1 / 2 + outward (a.2 == a.1.2) * (p.2.1 / 2) := congrArg Prod.fst h₁
      refine Prod.ext ?_ (congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h₁).symm
      show p.2.1 = 0
      revert h₂
      cases (a.2 == a.1.2) <;> simp only [outward] <;> intro h₂ <;> norm_num at h₂ <;> linarith
  · intro h₀
    exact Or.inr (mem_iUnion.2 ⟨a.1.1, _, ⟨by simp [h₀], hm.2.1, congrArg Prod.snd h₀⟩, rfl⟩)

/-- Across a block the graph is in the middle of the strip or it is the whole coupon. -/
theorem block_mem_support (a : Γ.Flank) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (∀ u ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, block a (s, u) ∈ Γ.support ↔ u.2 = 0) ∨
      ∀ u ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, block a (s, u) ∈ Γ.support ↔ u = 0 := by
  rcases plane_cases a hs with ⟨s', hs', h, h'⟩ | ⟨l, s', hs', h⟩
  · refine Or.inr fun u hu => ?_
    rw [h u hu]
    exact armBlock_mem_support a ⟨hs', hu⟩ fun c hc => h' u hu c (h u hu ▸ hc)
  · refine Or.inl fun u hu => ?_
    rw [h u hu]
    exact coupon_mem_support_iff l.1
      (seat_mem l.sectors (l.2, a.2 != l.2.1) (p := (s', u)) ⟨hs', hu⟩).2

end FurtherTheory.GraphHQFT.RibbonGraph
