/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.StripIsotopy
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Thickening

/-!
# Sheets and bijections of the strips

The sheets of a ribbon graph meet in the edges of their strips, or in whole lines over the middles
of arcs and coupons.  Bijections of the strips that agree where strips meet carry over to the
sheets.

## Main definitions

* `FurtherTheory.GraphHQFT.RibbonGraph.KeepsStrips`: such bijections.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.sheet_cases`: where sheets meet.
* `FurtherTheory.GraphHQFT.RibbonGraph.KeepsStrips.sheet_eq_iff`: bijections keep this.
-/

open Set Function RibbonGraphB
open FieldTheoryResults.SurgeryHQFT (box)
open FieldTheoryResults.CutOpen (edge edge_mem chord_injective edge_cases)

noncomputable section

namespace FurtherTheory.GraphHQFT.RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W}

/-- The two sides of a strip meet in the strip and in the middle of the coupon only. -/
theorem side_eq_of_block_eq {h : Fin Γ.arcs × Bool} {o o' : Bool} {p : ℝ × ℝ × ℝ} (hp : p ∈ box)
    (h₁ : p.1 ≠ 1) (hy : p.2.1 ≠ 0) (e : block (h, o) p = block (h, o') p) : o = o' := by
  have arm : ∀ {p : ℝ × ℝ × ℝ}, p ∈ box → p.2.1 ≠ 0 →
      armBlock (h, o) p = armBlock (h, o') p → o = o' := by
    intro p hm hy e
    have h₂ := congrArg Prod.fst (Γ.injOn_thick (.inl h.1) (arm_mem_box (h, o) hm)
      (arm_mem_box (h, o') hm) e)
    simp only at h₂
    revert h₂
    cases o <;> cases o' <;> cases h.2 <;> simp [outward] <;> intro h₂ <;>
      exact hy (by linarith)
  by_cases hl : ∃ l : Γ.Leg, l.tip = h
  swap
  · rw [block_free hl, block_free hl] at e
    exact arm hp hy e
  obtain ⟨l, rfl⟩ := hl
  rcases le_total p.1 (1 / 2) with hs | hs
  · rw [block_arm l o hs, block_arm l o' hs] at e
    exact arm (p := (2 * p.1, p.2)) ⟨⟨by linarith [hp.1.1], by linarith⟩, hp.2⟩ hy e
  · rw [block_seat l o hp hs, block_seat l o' hp hs] at e
    have hm : (2 * p.1 - 1, p.2) ∈ box := ⟨⟨by linarith, by linarith [hp.1.2]⟩, hp.2⟩
    obtain ⟨hm₁, hm₂⟩ := seat_mem l.sectors (l.2, o != l.2.1) hm
    obtain ⟨hm₃, hm₄⟩ := seat_mem l.sectors (l.2, o' != l.2.1) hm
    obtain ⟨h₂, h₃, -⟩ := (Prod.ext_iff.1 (Γ.injOn_thick (.inr l.1) hm₂ hm₄ e)).imp_right
      Prod.ext_iff.1
    rcases l.sectors.eq_cases _ _ _ hm₁ _ hm₃ (Prod.ext h₂ h₃) with
      ⟨h₄, -⟩ | ⟨h₄, -⟩ | ⟨h₄, -⟩ | ⟨h₄, -⟩
    · have := congrArg Prod.snd h₄
      revert this
      cases o <;> cases o' <;> cases l.2.1 <;> simp
    · exact (hy h₄).elim
    · exact (h₁ (by simp only at h₄; linarith)).elim
    · exact (hy (congrArg Prod.snd h₄)).elim

/-- The height of a common point of blocks in the boxes of arcs. -/
theorem height_of_armBlock_eq {a b : Γ.Flank} {p q : ℝ × ℝ × ℝ} (hp : p ∈ box) (hq : q ∈ box)
    (h : armBlock a p = armBlock b q) : a.1.1 = b.1.1 ∧
      (AffineMap.lineMap (1 / 2) (level a.1.2) p.1 : ℝ) =
        AffineMap.lineMap (1 / 2) (level b.1.2) q.1 := by
  obtain ⟨⟨r, e⟩, o⟩ := a
  obtain ⟨⟨r', e'⟩, o'⟩ := b
  have hp' := arm_mem_box ((r, e), o) hp
  have hq' := arm_mem_box ((r', e'), o') hq
  obtain rfl : r = r' := by
    by_contra hr
    exact (Γ.arc_disjoint r r' hr).ne_of_mem (mem_image_of_mem _ hp') (mem_image_of_mem _ hq') h
  exact ⟨rfl, congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) (Γ.injOn_thick (.inl r) hp' hq' h)⟩

/-- The half of an arc that ends on the boundary meets other halves of arcs in the middle of the arc
only. -/
theorem free_cases {a b : Γ.Flank} (ha : ¬ ∃ l : Γ.Leg, l.tip = a.1) {p q : ℝ × ℝ × ℝ}
    (hp : p ∈ box) (hq : q ∈ box) (h : block a p = block b q) :
    (a.1 = b.1 ∧ p.1 = q.1) ∨ (p.1 = 0 ∧ q.1 = 0) := by
  by_cases he : a.1 = b.1
  · rw [block_free ha, block_free (he ▸ ha)] at h
    have h₁ := (height_of_armBlock_eq hp hq h).2
    rw [← he] at h₁
    exact .inl ⟨he, AffineMap.lineMap_injective ℝ (by cases a.1.2 <;> norm_num [level]) h₁⟩
  rcases block_cases b hq with ⟨s, hs, hs₀, hb⟩ | ⟨l, -, s, hs, -, hb⟩
  · obtain ⟨h₁, h₂⟩ := height_of_armBlock_eq hp (q := (s, q.2)) ⟨hs, hq.2⟩
      ((block_free ha p).symm.trans (h.trans (hb _)))
    have h₃ : a.1.2 ≠ b.1.2 := fun h₃ => he (Prod.ext h₁ h₃)
    have h₄ := hp.1.1
    have h₅ := hs.1
    rw [hs₀]
    refine .inr ?_
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_eq_mul] at h₂
    revert h₂ h₃
    cases a.1.2 <;> cases b.1.2 <;> simp only [level] <;> norm_num <;> intro h₂ <;>
      constructor <;> linarith
  · exact (ha (arm_seat hp (seat_mem l.sectors (l.2, b.2 != l.2.1) (p := (s, q.2)) ⟨hs, hq.2⟩).2
      ((block_free ha p).symm.trans (h.trans (hb _ hq.2.1 _ hq.2.2)))).2).elim

/-- **Strips meet** in the middles of arcs and of coupons only. -/
theorem strip_eq_cases {a b : Γ.Flank} {p q : ℝ × ℝ} (hp : p ∈ stripBox) (hq : q ∈ stripBox)
    (h : block a (p.1, 0, p.2) = block b (q.1, 0, q.2)) :
    (a.1 = b.1 ∧ p.1 = q.1) ∨ ∃ e, p.1 = level e ∧ q.1 = level e := by
  have hp' := mem_box_of_mem_stripBox hp
  have hq' := mem_box_of_mem_stripBox hq
  by_cases ha : ∃ l : Γ.Leg, l.tip = a.1
  swap
  · exact (free_cases ha hp' hq' h).imp_right fun h => ⟨false, h⟩
  by_cases hb : ∃ l : Γ.Leg, l.tip = b.1
  swap
  · exact (free_cases hb hq' hp' h.symm).imp (fun h => ⟨h.1.symm, h.2.symm⟩)
      fun h => ⟨false, h.symm⟩
  obtain ⟨a, o⟩ := a
  obtain ⟨b, o'⟩ := b
  obtain ⟨l, rfl⟩ := ha
  obtain ⟨l', rfl⟩ := hb
  rcases (strip_cases l l' o o' hp hq h).2 with ⟨e, e'⟩ | ⟨e, e', -⟩ | ⟨e, e', -⟩
  exacts [.inl ⟨congrArg Leg.tip e, e'⟩, .inr ⟨false, e, e'⟩, .inr ⟨true, e, e'⟩]

theorem edge_injOn : InjOn edge (Icc (-1 : ℝ) 1) := fun ζ h ζ' h' he =>
  (chord_injective h h' ⟨le_rfl, (edge_mem h).1.1⟩ ⟨le_rfl, (edge_mem h').1.1⟩ (by
    rw [FieldTheoryResults.CutOpen.chord, FieldTheoryResults.CutOpen.chord, he])).1

/-- The sheet reaches the strip at its back and at its front. -/
theorem edge_outward (z : Bool) : edge (outward z) = (0, outward z) := by
  cases z
  · rw [FieldTheoryResults.CutOpen.edge_of_le_neg (by norm_num [outward])]
    norm_num [outward]
  · rw [FieldTheoryResults.CutOpen.edge_of_ge (by norm_num [outward])]
    norm_num [outward]

theorem sheet_outward (a : Γ.Flank) (s : ℝ) (z : Bool) :
    sheet a (s, outward z) = block a (s, 0, outward z) :=
  congrArg (fun q => block a (s, q)) (edge_outward z)

/-- **Where sheets meet**: in the edges of their strips, or in whole lines over the middles of arcs
and coupons. -/
theorem sheet_cases {a b : Γ.Flank} {p q : ℝ × ℝ} (hp : p ∈ stripBox) (hq : q ∈ stripBox)
    (h : sheet a p = sheet b q) : p.2 = q.2 ∧
      ((a.1 = b.1 ∧ p.1 = q.1 ∧ (a.2 = b.2 ∨ ∃ z, p.2 = outward z)) ∨
        ∃ e, p.1 = level e ∧ q.1 = level e ∧ ((∃ z, p.2 = outward z) ∨ ∀ u ∈ Icc (0 : ℝ) 1 ×ˢ
          Icc (-1 : ℝ) 1, block a (level e, u) = block b (level e, u))) := by
  have hp' : (p.1, edge p.2) ∈ box := ⟨hp.1, edge_mem hp.2⟩
  have hq' : (q.1, edge q.2) ∈ box := ⟨hq.1, edge_mem hq.2⟩
  obtain ⟨h₁, h₂⟩ := block_eq_block hp' hq' h
  have hζ : p.2 = q.2 := edge_injOn hp.2 hq.2 h₁
  refine ⟨hζ, ?_⟩
  rcases h₂ with h₂ | h₂
  · obtain ⟨z, hz⟩ : ∃ z, p.2 = outward z := by
      rcases edge_cases p.2 with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> simp only [e] at h₂
      · exact (one_ne_zero h₂).elim
      · exact ⟨true, by simp only [outward, if_true]; linarith⟩
      · exact ⟨false, by simp only [outward, Bool.false_eq_true, if_false]; linarith⟩
    have h₃ : block a (p.1, 0, p.2) = block b (q.1, 0, q.2) := by
      rw [sheet, sheet] at h
      have := edge_outward z
      rw [← hζ, hz]
      rw [← hζ, hz] at h
      rw [← this]
      exact h
    rcases strip_eq_cases hp hq h₃ with ⟨e, e'⟩ | ⟨e, e₁, e₂⟩
    exacts [.inl ⟨e, e', .inr ⟨z, hz⟩⟩, .inr ⟨e, e₁, e₂, .inl ⟨z, hz⟩⟩]
  · rcases strip_eq_cases (a := a) (b := b) (p := (p.1, 0)) (q := (q.1, 0)) ⟨hp.1, by norm_num⟩
      ⟨hq.1, by norm_num⟩ (h₂ 0 (by norm_num) 0 (by norm_num)) with ⟨e, e'⟩ | ⟨e, e₁, e₂⟩
    · have e' : p.1 = q.1 := e'
      by_cases h₁ : p.1 = 1
      · refine .inr ⟨true, h₁, e'.symm.trans h₁, .inr fun u hu => ?_⟩
        have := h₂ u.1 hu.1 u.2 hu.2
        rwa [← e', h₁] at this
      · obtain ⟨a, o⟩ := a
        obtain ⟨b, o'⟩ := b
        obtain rfl : a = b := e
        refine .inl ⟨rfl, e', .inl (side_eq_of_block_eq (h := a) (p := (p.1, 1, 0))
          ⟨hp.1, by norm_num, by norm_num⟩ h₁ one_ne_zero ?_)⟩
        have := h₂ 1 (by norm_num) 0 (by norm_num)
        rwa [← e'] at this
    · have e₁ : p.1 = level e := e₁
      have e₂ : q.1 = level e := e₂
      refine .inr ⟨e, e₁, e₂, .inr fun u hu => ?_⟩
      have := h₂ u.1 hu.1 u.2 hu.2
      rwa [e₁, e₂] at this

variable (Γ) in
/-- **Bijections of the strips** that keep the corners and agree where strips meet in a line. -/
structure KeepsStrips (f : Fin Γ.arcs × Bool → ℝ × ℝ → ℝ × ℝ) : Prop where
  continuousOn : ∀ h, ContinuousOn (f h) stripBox
  bijOn : ∀ h, BijOn (f h) stripBox stripBox
  map_corner : ∀ h e z, f h (level e, outward z) = (level e, outward z)
  map_line : ∀ (a b : Γ.Flank) (e : Bool), (∀ ζ ∈ Icc (-1 : ℝ) 1,
    block a (level e, 0, ζ) = block b (level e, 0, ζ)) → ∀ ζ ∈ Icc (-1 : ℝ) 1,
      f a.1 (level e, ζ) = f b.1 (level e, ζ)

variable {f : Fin Γ.arcs × Bool → ℝ × ℝ → ℝ × ℝ}

/-- The bijections keep the points where sheets meet. -/
theorem KeepsStrips.sheet_eq (hf : Γ.KeepsStrips f) {a b : Γ.Flank} {p q : ℝ × ℝ}
    (hp : p ∈ stripBox) (hq : q ∈ stripBox) (h : sheet a p = sheet b q) :
    sheet a (f a.1 p) = sheet b (f b.1 q) := by
  have hs := fun h => sides_of_corners (hf.continuousOn h) (hf.bijOn h) (hf.map_corner h)
  obtain ⟨s, ζ⟩ := p
  obtain ⟨s', ζ'⟩ := q
  obtain ⟨rfl : ζ = ζ', ⟨h₀, rfl : s = s', h₁⟩ | ⟨e, rfl : s = level e, rfl : s' = level e, h₁⟩⟩ :=
    sheet_cases hp hq h
  · obtain ⟨a, o⟩ := a
    obtain ⟨b, o'⟩ := b
    obtain rfl : a = b := h₀
    rcases h₁ with rfl | ⟨z, rfl : ζ = outward z⟩
    · rfl
    · have h₂ := (hf.bijOn a).mapsTo hp
      rw [show f a (s, outward z) = ((f a (s, outward z)).1, outward z) from
        Prod.ext rfl ((hs a).1 z s hp.1), sheet_outward, sheet_outward]
      exact block_zero_eq a o o' (p := (_, outward z)) ⟨h₂.1, hp.2⟩
  · rcases h₁ with ⟨z, rfl : ζ = outward z⟩ | h₁
    · rw [hf.map_corner, hf.map_corner]
      exact h
    · rw [← hf.map_line a b e (fun ζ hζ => h₁ (0, ζ) ⟨by norm_num, hζ⟩) ζ hp.2,
        show f a.1 (level e, ζ) = (level e, (f a.1 (level e, ζ)).2) from
          Prod.ext ((hs a.1).2 e ζ hp.2) rfl]
      exact h₁ _ (edge_mem ((hf.bijOn a.1).mapsTo hp).2)

/-- The inverse bijections. -/
theorem KeepsStrips.exists_symm (hf : Γ.KeepsStrips f) :
    ∃ g, Γ.KeepsStrips g ∧ ∀ h, InvOn (g h) (f h) stripBox stripBox := by
  choose g hg hb hi using fun h => exists_stripInverse (hf.continuousOn h) (hf.bijOn h)
  have hc : ∀ h e z, g h (level e, outward z) = (level e, outward z) := fun h e z => by
    have := (hi h).1 (x := (level e, outward z)) ⟨level_mem _, by cases z <;> norm_num [outward]⟩
    rwa [hf.map_corner] at this
  refine ⟨g, ⟨hg, hb, hc, fun a b e he ζ hζ => ?_⟩, hi⟩
  have hm : (level e, ζ) ∈ stripBox := ⟨level_mem _, hζ⟩
  have h₁ : g a.1 (level e, ζ) = (level e, (g a.1 (level e, ζ)).2) :=
    Prod.ext ((sides_of_corners (hg a.1) (hb a.1) (hc a.1)).2 e ζ hζ) rfl
  have h₂ := hf.map_line a b e he _ ((hb a.1).mapsTo hm).2
  rw [← h₁, (hi a.1).2 hm] at h₂
  exact ((congrArg (g b.1) h₂).trans ((hi b.1).1 ((hb a.1).mapsTo hm))).symm

/-- **Sheets meet in the images of the points where they meet.** -/
theorem KeepsStrips.sheet_eq_iff (hf : Γ.KeepsStrips f) {a b : Γ.Flank} {p q : ℝ × ℝ}
    (hp : p ∈ stripBox) (hq : q ∈ stripBox) :
    sheet a (f a.1 p) = sheet b (f b.1 q) ↔ sheet a p = sheet b q := by
  refine ⟨fun h => ?_, hf.sheet_eq hp hq⟩
  obtain ⟨g, hg, hi⟩ := hf.exists_symm
  have := hg.sheet_eq ((hf.bijOn _).mapsTo hp) ((hf.bijOn _).mapsTo hq) h
  rwa [(hi a.1).1 hp, (hi b.1).1 hq] at this

end FurtherTheory.GraphHQFT.RibbonGraph
