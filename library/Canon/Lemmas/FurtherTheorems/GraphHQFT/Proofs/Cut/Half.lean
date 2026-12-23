/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Exterior.BodyChart
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cut.SheetMap

/-!
# The halves of the arcs of a cut graph

The two halves of an arc that is not cut meet in its middle.  All other halves are disjoint.  A half
meets the boundary of the manifold in the middle of a cut arc and a coupon at its foot.

## Main results

* `FurtherTheorems.GraphHQFT.CutGraph.half_eq_half_iff`: where halves of arcs meet.
* `FurtherTheorems.GraphHQFT.CutGraph.half_mem_boundary_iff`: where they meet the boundary.
* `FurtherTheorems.GraphHQFT.CutGraph.eq_of_half_eq_coupon`: where they meet a coupon.
-/

open Set RibbonGraphB
open FurtherTheory.GraphHQFT (IsThick within)
open FieldTheoryResults.SurgeryHQFT (box)
open scoped Manifold

noncomputable section

namespace FurtherTheorems.GraphHQFT.CutGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : CutGraph W)

theorem injOn_arc (a : Γ.Arc) (e : Bool) : InjOn (Γ.arc a e) box := by
  obtain ⟨D⟩ := nonempty_thickChart (Γ.isThick_arc a e)
  exact D.injOn.mono (subset_inter D.box_subset (box_subset_within _))

theorem injOn_coupon (c : Fin Γ.coupons) : InjOn (Γ.coupon c) box := by
  obtain ⟨C⟩ := nonempty_thickChart (Γ.isThick_coupon c)
  exact C.injOn.mono (subset_inter C.box_subset (box_subset_within _))

/-- A point of a half of an arc in the coordinates of a box. -/
theorem exists_half_eq (a : Γ.Arc) (e : Bool) {p : ℝ × ℝ × ℝ} (hp : p ∈ halfBox e) :
    ∃ t ∈ Icc (0 : ℝ) 1, Γ.half a e p = Γ.arc a e (p.1, t, p.2.2) ∧
      (a ∈ Γ.cut → t = cond e (2 * p.2.1) (2 * p.2.1 - 1)) ∧ (a ∉ Γ.cut → t = p.2.1) := by
  by_cases ha : a ∈ Γ.cut
  · refine ⟨_, ?_, Γ.half_of_mem ha e p, fun _ => rfl, fun h => absurd ha h⟩
    obtain ⟨⟨-, ⟨h₀, h₁⟩, -⟩, h⟩ := hp
    cases e <;> simp only [cond_true, cond_false] at h ⊢ <;> constructor <;> linarith
  · exact ⟨_, hp.1.2.1, Γ.half_of_notMem ha e p, fun h => absurd h ha, fun _ => rfl⟩

/-- **Where halves of arcs meet**: the middle of an arc that is not cut. -/
theorem half_eq_half_iff {a a' : Γ.Arc} {e e' : Bool} {p p' : ℝ × ℝ × ℝ} (hp : p ∈ halfBox e)
    (hp' : p' ∈ halfBox e') : Γ.half a e p = Γ.half a' e' p' ↔
      a = a' ∧ p = p' ∧ (e = e' ∨ a ∉ Γ.cut) := by
  obtain ⟨t, ht, h₁, h₂, h₃⟩ := Γ.exists_half_eq a e hp
  obtain ⟨t', ht', h₁', h₂', h₃'⟩ := Γ.exists_half_eq a' e' hp'
  have hb : (p.1, t, p.2.2) ∈ box := ⟨hp.1.1, ht, hp.1.2.2⟩
  have hb' : (p'.1, t', p'.2.2) ∈ box := ⟨hp'.1.1, ht', hp'.1.2.2⟩
  constructor
  · intro h
    rw [h₁, h₁'] at h
    obtain rfl : a = a' := by_contra fun hne =>
      (Γ.arc_disjoint a a' e e' hne).ne_of_mem (mem_image_of_mem _ hb) (mem_image_of_mem _ hb') h
    by_cases ha : a ∈ Γ.cut
    · obtain rfl : e = e' := by
        by_contra hne
        have hd := Γ.cut_disjoint a ha
        cases e <;> cases e' <;> simp at hne
        · exact hd.ne_of_mem (mem_image_of_mem _ hb) (mem_image_of_mem _ hb') h
        · exact hd.ne_of_mem (mem_image_of_mem _ hb') (mem_image_of_mem _ hb) h.symm
      have := Γ.injOn_arc a e hb hb' h
      simp only [Prod.mk.injEq] at this
      have h₄ := (h₂ ha).symm.trans (this.2.1.trans (h₂' ha))
      refine ⟨rfl, Prod.ext this.1 (Prod.ext ?_ this.2.2), Or.inl rfl⟩
      cases e <;> simp only [cond_true, cond_false] at h₄ <;> linarith
    · have hee : Γ.arc a e = Γ.arc a e' := by cases e <;> cases e' <;> simp [Γ.arc_eq a ha]
      rw [hee] at h
      have := Γ.injOn_arc a e' hb hb' h
      simp only [Prod.mk.injEq] at this
      exact ⟨rfl, Prod.ext this.1 (Prod.ext ((h₃ ha).symm.trans (this.2.1.trans (h₃' ha)))
        this.2.2), Or.inr ha⟩
  · rintro ⟨rfl, rfl, rfl | ha⟩
    · rfl
    · rw [Γ.half_of_notMem ha, Γ.half_of_notMem ha]
      cases e <;> cases e' <;> simp [Γ.arc_eq a ha]

/-- **Where a half of an arc meets the boundary**: in the middle of a cut arc. -/
theorem half_mem_boundary_iff (a : Γ.Arc) (e : Bool) {p : ℝ × ℝ × ℝ} (hp : p ∈ halfBox e) :
    Γ.half a e p ∈ (𝓡∂ (2 + 1)).boundary W.W ↔ a ∈ Γ.cut ∧ p.2.1 = 1 / 2 := by
  obtain ⟨t, ht, h₁, h₂, -⟩ := Γ.exists_half_eq a e hp
  obtain ⟨D⟩ := nonempty_thickChart (Γ.isThick_arc a e)
  have hb : (p.1, t, p.2.2) ∈ box := ⟨hp.1.1, ht, hp.1.2.2⟩
  rw [h₁, D.mem_boundary _ ⟨D.box_subset hb, box_subset_within _ hb⟩]
  constructor
  · rintro ⟨i, ⟨ha, rfl⟩, h⟩
    have h := (h₂ ha).symm.trans h
    refine ⟨ha, ?_⟩
    cases i <;> simp only [cond_true, cond_false, level] at h <;> norm_num at h <;> linarith
  · rintro ⟨ha, h⟩
    refine ⟨e, ⟨ha, rfl⟩, ?_⟩
    rw [show t = _ from h₂ ha, h]
    cases e <;> norm_num [level]

/-- No coupon meets the boundary. -/
theorem coupon_notMem_boundary (c : Fin Γ.coupons) {q : ℝ × ℝ × ℝ} (hq : q ∈ box) :
    Γ.coupon c q ∉ (𝓡∂ (2 + 1)).boundary W.W := by
  obtain ⟨C⟩ := nonempty_thickChart (Γ.isThick_coupon c)
  rw [C.mem_boundary _ ⟨C.box_subset hq, box_subset_within _ hq⟩]
  simp

/-- **Where a half of an arc meets a coupon**: at its foot. -/
theorem eq_of_half_eq_coupon {a : Γ.Arc} {e : Bool} {c : Fin Γ.coupons} {p q : ℝ × ℝ × ℝ}
    (hp : p ∈ halfBox e) (hq : q ∈ box) (h : Γ.half a e p = Γ.coupon c q) :
    p.2.1 = cond e 0 1 := by
  obtain ⟨t, ht, h₁, h₂, h₃⟩ := Γ.exists_half_eq a e hp
  rw [h₁] at h
  have hb : (p.1, t, p.2.2) ∈ box := ⟨hp.1.1, ht, hp.1.2.2⟩
  obtain ⟨⟨-, ⟨h₄, h₅⟩, -⟩, h₆⟩ := hp
  by_cases ha : a ∈ Γ.cut
  · have h₂ := h₂ ha
    rcases Γ.arc_coupon a e c _ hb q hq h with
      ⟨h₇, -, he⟩ | ⟨h₇, -, he⟩ <;> obtain rfl := he ha <;>
      simp only [cond_true, cond_false] at h₂ h₇ ⊢ <;> linarith
  · have h₃ := h₃ ha
    rcases Γ.arc_coupon a e c _ hb q hq h with
      ⟨h₇, -, -⟩ | ⟨h₇, -, -⟩ <;> cases e <;>
      simp only [cond_true, cond_false] at h₆ h₇ ⊢ <;> linarith

end FurtherTheorems.GraphHQFT.CutGraph

end
