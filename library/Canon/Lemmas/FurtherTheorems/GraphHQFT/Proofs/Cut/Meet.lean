/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Exterior.Frontier
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cut.Half
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cut.Sheets

/-!
# What the sheets of a cut graph cover and where they meet

The sheets cover the part of the boundary of the exterior that is on the body.  The two sheets of a
coupon meet on the edge of its rectangle.  About the middle of an arc that is not cut the sheets at
its two ends meet, and about the middle of a cut arc they meet the boundary of the manifold.

## Main results

* `FurtherTheorems.GraphHQFT.CutGraph.iUnion_range_sheet`: what they cover.
* `FurtherTheorems.GraphHQFT.CutGraph.sheet_eq_sheet`: where they meet.
* `FurtherTheorems.GraphHQFT.CutGraph.sheet_mem_boundary_iff`: where they meet the boundary.
-/

open Set Complex
open HQFTExterior (couponOuter arcOuter)
open FieldTheoryResults.SurgeryHQFT (box)
open FieldTheoryResults.CutExterior
open scoped Manifold

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-! ### The surfaces of the boxes -/

/-- The tubes cover the long sides of the halves of the box of an arc. -/
theorem exists_tubeBox_eq {b : Bool} {p : ℝ × ℝ × ℝ} (hp : p ∈ halfBox b) (hout : p ∈ arcOuter) :
    ∃ o : ℂ, 1 / 20 ≤ ‖o‖ ∧ ‖o‖ ≤ 1 / 20 + stripWidth / 2 ∧ tubeBox b o = p := by
  have hw : (stripWidth : ℝ) = 1 / 80 := rfl
  obtain ⟨⟨⟨hp₁, hp₂, hp₃⟩, hside⟩, hp₄⟩ := And.intro hout hp.2
  set v : ℂ := ⟨(p.1 - 1 / 2) / 4, -p.2.2 / 8⟩ with hv
  have hm : max |v.re| |v.im| = 1 / 8 := by
    have a : |(p.1 - 1 / 2) / 4| ≤ 1 / 8 :=
      abs_le.2 ⟨by linarith [hp₁.1], by linarith [hp₁.2]⟩
    have a' : |-p.2.2 / 8| ≤ 1 / 8 := abs_le.2 ⟨by linarith [hp₃.2], by linarith [hp₃.1]⟩
    refine le_antisymm (max_le a a') ?_
    rcases hside with h | h | h | h
    · exact le_max_of_le_left (by simp [hv, h]; norm_num)
    · exact le_max_of_le_left (by simp [hv, h]; norm_num)
    · exact le_max_of_le_right (by simp [hv, h])
    · exact le_max_of_le_right (by simp [hv, h]; norm_num)
  have hv0 : v ≠ 0 := fun e => by rw [e] at hm; norm_num at hm
  obtain ⟨s, hs₀, hs₁, hs⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 / 2 ∧ p.2.1 = 1 / 2 + sheetSign b * s := by
    cases b <;> simp only [cond_true, cond_false] at hp₄
    · exact ⟨p.2.1 - 1 / 2, by linarith, by linarith [hp₂.2], by simp [sheetSign]⟩
    · exact ⟨1 / 2 - p.2.1, by linarith, by linarith [hp₂.1], by simp [sheetSign]⟩
  set ρ := 1 / 20 + stripWidth * s with hρ
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have hρ₀ : 0 < ρ := by rw [hρ, hw]; linarith
  have hno : ‖(ρ / ‖v‖) • v‖ = ρ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hρ₀ hvn), div_mul_cancel₀ _ hvn.ne']
  refine ⟨(ρ / ‖v‖) • v, by rw [hno, hρ, hw]; linarith, by rw [hno, hρ, hw]; linarith, ?_⟩
  have hsv : squared ((ρ / ‖v‖) • v) = v := by
    rw [squared_smul (div_pos hρ₀ hvn), squared, hm]
    norm_num
  rw [tubeBox, hsv, hno, hρ, add_sub_cancel_left, mul_div_cancel_left₀ s (by rw [hw]; norm_num),
    ← hs, hv]
  exact Prod.ext (by dsimp only; ring) (Prod.ext rfl (by dsimp only; ring))

/-- Only the far end of a tube is in the first or the last level. -/
theorem tubeBox_snd_ne {b : Bool} {o : ℂ} (h : ‖o‖ < 1 / 20 + stripWidth / 2) :
    (tubeBox b o).2.1 ≠ cond b 0 1 := by
  have hw : (stripWidth : ℝ) = 1 / 80 := rfl
  intro e
  simp only [tubeBox, hw] at e h
  cases b <;> simp only [sheetSign, cond_true, cond_false] at e <;> linarith

/-- The copies of the rectangle less the holes in the box of a coupon are on its surface. -/
theorem pushBox_sheet_mem_couponOuter {r : ℕ} (hr : 0 < r) (b : Bool) {u : ℂ}
    (hu : u ∈ couponPage r) :
    pushBox hr (u, sheetSign b * (couponRamp r u / 8)) ∈ couponOuter r := by
  refine (pushBox_mem_couponOuter_iff _ _).2 ⟨hu, ?_⟩
  show 8 * |sheetSign b * (couponRamp r u / 8)| = couponRamp r u
  rw [abs_sheetSign_mul b (by linarith [(couponRamp_mem r u).1])]
  ring

namespace CutGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : CutGraph W)

/-! ### The points of a sheet -/

/-- About a slot a sheet is on a half of an arc. -/
theorem sheet_of_le (c : Fin Γ.coupons) (b : Bool) {z : couponPage (Γ.size c)}
    {j : Fin (Γ.size c)} (h : ‖(z : ℂ) - (j : ℕ)‖ ≤ 1 / 20 + stripWidth / 2) :
    Γ.sheet c b z = Γ.half (Γ.sideArc c b j) b (tubeBox b (z - (j : ℕ))) :=
  sheetMap_of_le (Γ.size_pos c) (Γ.isJoined_half c b) (z.2.2.2 j) h

/-- Away from the slots a sheet is on the coupon. -/
theorem sheet_of_forall_le (c : Fin Γ.coupons) (b : Bool) {z : couponPage (Γ.size c)}
    (h : ∀ j : Fin (Γ.size c), 1 / 20 + stripWidth / 2 ≤ ‖(z : ℂ) - (j : ℕ)‖) :
    Γ.sheet c b z = Γ.coupon c (pushBox (Γ.size_pos c) (narrowed (Γ.size c) z,
      sheetSign b * (couponRamp (Γ.size c) (narrowed (Γ.size c) z) / 8))) :=
  sheetMap_of_forall_le (Γ.size_pos c) (Γ.coupon c) (fun j => Γ.half (Γ.sideArc c b j) b) b h

/-- A point of a sheet is in the near half of a strip, on an arc, or on the narrowed rectangle. -/
theorem sheet_cases (c : Fin Γ.coupons) (b : Bool) (z : couponPage (Γ.size c)) :
    (∃ j : Fin (Γ.size c), ‖(z : ℂ) - (j : ℕ)‖ < 1 / 20 + stripWidth / 2 ∧
      Γ.sheet c b z = Γ.half (Γ.sideArc c b j) b (tubeBox b (z - (j : ℕ)))) ∨
    ((∀ j : Fin (Γ.size c), 1 / 20 + stripWidth / 2 ≤ ‖(z : ℂ) - (j : ℕ)‖) ∧
      Γ.sheet c b z = Γ.coupon c (pushBox (Γ.size_pos c) (narrowed (Γ.size c) z,
        sheetSign b * (couponRamp (Γ.size c) (narrowed (Γ.size c) z) / 8)))) := by
  by_cases h : ∃ j : Fin (Γ.size c), ‖(z : ℂ) - (j : ℕ)‖ < 1 / 20 + stripWidth / 2
  · obtain ⟨j, hj⟩ := h
    exact Or.inl ⟨j, hj, Γ.sheet_of_le c b hj.le⟩
  · push Not at h
    exact Or.inr ⟨h, Γ.sheet_of_forall_le c b h⟩

/-! ### What the sheets cover -/

/-- The long sides of arcs are those of their halves. -/
theorem exists_half_eq_arc (a : Γ.Arc) (e : Bool) {p : ℝ × ℝ × ℝ} (hp : p ∈ arcOuter) :
    ∃ b, ∃ p' ∈ halfBox b, p' ∈ arcOuter ∧ Γ.half a b p' = Γ.arc a e p := by
  obtain ⟨⟨h₁, h₂, h₃⟩, hout⟩ := hp
  by_cases ha : a ∈ Γ.cut
  · have hmem : cond e (p.2.1 / 2) ((p.2.1 + 1) / 2) ∈ Icc (0 : ℝ) 1 := by
      cases e <;> simp only [cond_true, cond_false] <;> constructor <;> linarith [h₂.1, h₂.2]
    refine ⟨e, (p.1, cond e (p.2.1 / 2) ((p.2.1 + 1) / 2), p.2.2), ⟨⟨h₁, hmem, h₃⟩, ?_⟩,
      ⟨⟨h₁, hmem, h₃⟩, hout⟩, ?_⟩
    · cases e <;> simp only [cond_true, cond_false] <;> linarith [h₂.1, h₂.2]
    · rw [Γ.half_of_mem ha]
      refine congrArg (Γ.arc a e) (Prod.ext rfl (Prod.ext ?_ rfl))
      cases e <;> simp only [cond_true, cond_false] <;> ring
  · have hee : ∀ b, Γ.half a b p = Γ.arc a e p := fun b => by
      rw [Γ.half_of_notMem ha]
      cases e <;> cases b <;> simp [Γ.arc_eq a ha]
    rcases le_total (1 / 2) p.2.1 with h | h
    · exact ⟨false, p, ⟨⟨h₁, h₂, h₃⟩, h⟩, ⟨⟨h₁, h₂, h₃⟩, hout⟩, hee _⟩
    · exact ⟨true, p, ⟨⟨h₁, h₂, h₃⟩, h⟩, ⟨⟨h₁, h₂, h₃⟩, hout⟩, hee _⟩

/-- **The sheets cover the boundary of the exterior on the body.** -/
theorem iUnion_range_sheet : ⋃ c, ⋃ b, range (Γ.sheet c b) = Γ.body ∩ Γ.exterior := by
  have hw : (stripWidth : ℝ) = 1 / 80 := rfl
  rw [body_inter_exterior]
  refine Subset.antisymm (iUnion₂_subset fun c b => ?_) (union_subset (iUnion_subset fun c => ?_)
    (iUnion₂_subset fun a e => ?_))
  · rintro _ ⟨z, rfl⟩
    rcases Γ.sheet_cases c b z with ⟨j, hj, h⟩ | ⟨hj, h⟩ <;> rw [h]
    · have h₀ := z.2.2.2 j
      obtain ⟨t, ht, h, -⟩ := Γ.exists_half_eq (Γ.sideArc c b j) b (tubeBox_mem_halfBox b h₀ hj.le)
      obtain ⟨⟨h₁, -, h₃⟩, hout⟩ := tubeBox_mem_arcOuter b h₀ hj.le
      exact Or.inr (mem_iUnion₂.2 ⟨_, _, (_, t, _), ⟨⟨h₁, ht, h₃⟩, hout⟩, h.symm⟩)
    · exact Or.inl (mem_iUnion.2 ⟨c, mem_image_of_mem _
        (pushBox_sheet_mem_couponOuter _ b (narrowed_spec z.2 hj).1)⟩)
  · rintro _ ⟨y, hy, rfl⟩
    set x := (pushBox (Γ.size_pos c)).symm y with hx
    rw [← (pushBox (Γ.size_pos c)).apply_symm_apply y, ← hx, pushBox_mem_couponOuter_iff] at hy
    obtain ⟨z, hz, hfar, hzu⟩ := exists_narrowed_eq hy.1
    set b := decide (x.2 < 0) with hb
    have hT : sheetSign b * (couponRamp (Γ.size c) x.1 / 8) = x.2 := by
      rcases lt_or_ge x.2 0 with h | h
      · rw [hb, decide_eq_true h, ← hy.2, abs_of_neg h]
        simp [sheetSign]
        ring
      · rw [hb, decide_eq_false h.not_gt, ← hy.2, abs_of_nonneg h]
        simp [sheetSign]
    refine mem_iUnion₂.2 ⟨c, b, ⟨z, hz⟩, ?_⟩
    rw [Γ.sheet_of_forall_le c b hfar, hzu, hT, show (x.1, x.2) = x from rfl, hx,
      Homeomorph.apply_symm_apply]
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨b, p', hp', hout, h⟩ := Γ.exists_half_eq_arc a e hp
    obtain ⟨o, h₀, h₁, rfl⟩ := exists_tubeBox_eq hp' hout
    set i := Γ.foot a b with hi
    have hz : ((i.2 : ℕ) : ℂ) + o - (i.2 : ℕ) = o := add_sub_cancel_left _ _
    refine mem_iUnion₂.2 ⟨i.1, b, ⟨(i.2 : ℕ) + o, mem_couponPage_of_near i.2 (by rwa [hz])
      (by rw [hz]; exact h₁.trans (by rw [hw]; norm_num))⟩, ?_⟩
    have ha : Γ.sideArc i.1 b i.2 = a := by
      cases b
      · rfl
      · exact Γ.perm.symm_apply_apply a
    rw [Γ.sheet_of_le i.1 b (j := i.2) (by rw [hz]; exact h₁), ha, ← h]
    exact congrArg (fun o => Γ.half a b (tubeBox b o)) hz

/-! ### Where the sheets meet -/

/-- **Where the sheets meet**: a point with itself in the other sheet of the coupon on the edge of
the rectangle, and the middle of an arc that is not cut from its two ends. -/
theorem sheet_eq_sheet {c c' : Fin Γ.coupons} {b b' : Bool} {z : couponPage (Γ.size c)}
    {z' : couponPage (Γ.size c')} (e : Γ.sheet c b z = Γ.sheet c' b' z') :
    (c = c' ∧ (z : ℂ) = z' ∧ (b = b' ∨ couponRamp (Γ.size c) z = 0)) ∨
      ∃ (j : Fin (Γ.size c)) (j' : Fin (Γ.size c')), ‖(z : ℂ) - (j : ℕ)‖ = 1 / 20 ∧
        (z : ℂ) - (j : ℕ) = z' - (j' : ℕ) ∧ b' = !b ∧ Γ.sideArc c b j = Γ.sideArc c' b' j' ∧
        Γ.sideArc c b j ∉ Γ.cut := by
  rcases Γ.sheet_cases c b z with ⟨j, hj, e₁⟩ | ⟨h, e₁⟩ <;>
    rcases Γ.sheet_cases c' b' z' with ⟨j', hj', e₂⟩ | ⟨h', e₂⟩ <;> rw [e₁, e₂] at e
  · have p₁ := tubeBox_mem_halfBox b (z.2.2.2 j) hj.le
    have p₂ := tubeBox_mem_halfBox b' (z'.2.2.2 j') hj'.le
    obtain ⟨ha, hp, hb⟩ := (Γ.half_eq_half_iff p₁ p₂).1 e
    obtain ⟨ho, hbb⟩ := eq_of_tubeBox_eq (z.2.2.2 j) (z'.2.2.2 j') hp
    by_cases hb' : b = b'
    · subst hb'
      have hcj : (⟨c, j⟩ : Γ.Arc) = ⟨c', j'⟩ := by
        rw [← Γ.foot_sideArc c b j, ha, Γ.foot_sideArc]
      obtain ⟨rfl, hj⟩ := Sigma.mk.inj_iff.1 hcj
      obtain rfl := eq_of_heq hj
      exact Or.inl ⟨rfl, sub_left_injective ho, Or.inl rfl⟩
    · refine Or.inr ⟨j, j', hbb.resolve_left hb', ho, ?_, ha, hb.resolve_left hb'⟩
      cases b <;> cases b' <;> simp at hb' ⊢
  · have := Γ.eq_of_half_eq_coupon (tubeBox_mem_halfBox b (z.2.2.2 j) hj.le)
      (pushBox_sheet_mem_couponOuter _ b' (narrowed_spec z'.2 h').1).1 e
    exact absurd this (tubeBox_snd_ne hj)
  · have := Γ.eq_of_half_eq_coupon (tubeBox_mem_halfBox b' (z'.2.2.2 j') hj'.le)
      (pushBox_sheet_mem_couponOuter _ b (narrowed_spec z.2 h).1).1 e.symm
    exact absurd this (tubeBox_snd_ne hj')
  · have y₁ := (pushBox_sheet_mem_couponOuter (Γ.size_pos c) b (narrowed_spec z.2 h).1).1
    have y₂ := (pushBox_sheet_mem_couponOuter (Γ.size_pos c') b' (narrowed_spec z'.2 h').1).1
    obtain rfl : c = c' := by_contra fun hne =>
      (Γ.coupon_disjoint _ _ hne).ne_of_mem (mem_image_of_mem _ y₁) (mem_image_of_mem _ y₂) e
    have hx := (pushBox (Γ.size_pos c)).injective (Γ.injOn_coupon c y₁ y₂ e)
    simp only [Prod.mk.injEq] at hx
    have hzz := narrowed_injective z.2 z'.2 h h' hx.1
    refine Or.inl ⟨rfl, hzz, ?_⟩
    rw [← hzz] at hx
    by_cases hR : couponRamp (Γ.size c) (narrowed (Γ.size c) z) = 0
    · have hfar : ∀ j : Fin (Γ.size c), 1 / 16 < ‖(z : ℂ) - (j : ℕ)‖ := fun j =>
        lt_of_not_ge fun hj => zero_ne_one
          (hR.symm.trans (couponRamp_eq_one j (((narrowed_spec z.2 h).2 j).2 hj)))
      exact Or.inr (by rwa [narrowed_of_far hfar] at hR)
    · refine Or.inl ?_
      cases b <;> cases b' <;> simp [sheetSign] at hx ⊢ <;> exact hR (by linarith [hx])

/-- The two sheets of a coupon agree on the edge of the rectangle. -/
theorem sheet_eq_of_ramp (c : Fin Γ.coupons) (b b' : Bool) {z : couponPage (Γ.size c)}
    (hR : couponRamp (Γ.size c) z = 0) : Γ.sheet c b z = Γ.sheet c b' z := by
  have hw : (stripWidth : ℝ) = 1 / 80 := rfl
  have hfar : ∀ j : Fin (Γ.size c), 1 / 16 < ‖(z : ℂ) - (j : ℕ)‖ := fun j => lt_of_not_ge fun hj =>
    zero_ne_one (hR.symm.trans (couponRamp_eq_one j hj))
  have hfar' : ∀ j : Fin (Γ.size c), 1 / 20 + stripWidth / 2 ≤ ‖(z : ℂ) - (j : ℕ)‖ := fun j =>
    le_trans (by rw [hw]; norm_num) (hfar j).le
  rw [Γ.sheet_of_forall_le c b hfar', Γ.sheet_of_forall_le c b' hfar', narrowed_of_far hfar, hR]
  simp

/-- The sheets at the two ends of an arc that is not cut agree about its middle. -/
theorem sheet_eq_of_notMem {c c' : Fin Γ.coupons} {b : Bool} {j : Fin (Γ.size c)}
    {j' : Fin (Γ.size c')} (h : Γ.sideArc c b j = Γ.sideArc c' (!b) j')
    (ha : Γ.sideArc c b j ∉ Γ.cut) {z : couponPage (Γ.size c)} {z' : couponPage (Γ.size c')}
    (hz : ‖(z : ℂ) - (j : ℕ)‖ = 1 / 20) (hzz : (z : ℂ) - (j : ℕ) = z' - (j' : ℕ)) :
    Γ.sheet c b z = Γ.sheet c' (!b) z' := by
  have hw : (stripWidth : ℝ) = 1 / 80 := rfl
  have h₁ : ‖(z : ℂ) - (j : ℕ)‖ ≤ 1 / 20 + stripWidth / 2 := by rw [hz, hw]; norm_num
  have h₂ : ‖(z' : ℂ) - (j' : ℕ)‖ ≤ 1 / 20 + stripWidth / 2 := hzz ▸ h₁
  rw [Γ.sheet_of_le c b h₁, Γ.sheet_of_le c' (!b) h₂,
    Γ.half_eq_half_iff (tubeBox_mem_halfBox b (z.2.2.2 j) h₁)
      (tubeBox_mem_halfBox (!b) (z'.2.2.2 j') h₂)]
  refine ⟨h, ?_, Or.inr ha⟩
  rw [← hzz]
  simp [tubeBox, hz]

/-- **Where a sheet meets the boundary of the manifold**: about the middle of a cut arc. -/
theorem sheet_mem_boundary_iff {c : Fin Γ.coupons} {b : Bool} {z : couponPage (Γ.size c)} :
    Γ.sheet c b z ∈ (𝓡∂ (2 + 1)).boundary W.W ↔
      ∃ j : Fin (Γ.size c), ‖(z : ℂ) - (j : ℕ)‖ = 1 / 20 ∧ Γ.sideArc c b j ∈ Γ.cut := by
  have hw : (stripWidth : ℝ) = 1 / 80 := rfl
  have hone : ∀ j : Fin (Γ.size c), ‖(z : ℂ) - (j : ℕ)‖ ≤ 1 / 20 + stripWidth / 2 →
      (Γ.sheet c b z ∈ (𝓡∂ (2 + 1)).boundary W.W ↔
        Γ.sideArc c b j ∈ Γ.cut ∧ ‖(z : ℂ) - (j : ℕ)‖ = 1 / 20) := fun j hj => by
    rw [Γ.sheet_of_le c b hj, Γ.half_mem_boundary_iff _ b (tubeBox_mem_halfBox b (z.2.2.2 j) hj)]
    refine and_congr_right' ?_
    simp only [tubeBox, hw]
    cases b <;> simp only [sheetSign, cond_true, cond_false] <;>
      constructor <;> intro h <;> linarith
  constructor
  · intro h
    rcases Γ.sheet_cases c b z with ⟨j, hj, -⟩ | ⟨hj, e⟩
    · exact ⟨j, ((hone j hj.le).1 h).symm⟩
    · rw [e] at h
      exact absurd h (Γ.coupon_notMem_boundary c
        (pushBox_sheet_mem_couponOuter _ b (narrowed_spec z.2 hj).1).1)
  · rintro ⟨j, hj, ha⟩
    exact (hone j (by rw [hj, hw]; norm_num)).2 ⟨ha, hj⟩

end CutGraph

end FurtherTheorems.GraphHQFT

end
