/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.OfUpright
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Seam.Exterior
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Cut

/-!
# The inverse of a refinement without new coupons

If an upright graph refines another one without new coupons, through a diffeomorphism, then the
other graph refines it.

## Main definitions

* `FurtherTheorems.GraphHQFT.UprightGraph.Refinement.symm`: the inverse.
-/

open Set Function RibbonGraphB
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherTheorems.GraphHQFT.UprightGraph

open FurtherTheory.GraphHQFT.RibbonGraph (portPlace_mem level_mem)
open FieldTheoryResults.SurgeryHQFT (box portPlace)

/-- Thickened arcs with a common point are equal. -/
theorem arc_unique {W : HQFT.Cobordism.{0} 2} (Γ : UprightGraph W) {r r' : Γ.Arc} {p q : ℝ × ℝ × ℝ}
    (h : Γ.arc r p = Γ.arc r' q) (hp : p ∈ box) (hq : q ∈ box) : r = r' :=
  by_contra fun hr => (Γ.arc_disjoint r r' hr).ne_of_mem (mem_image_of_mem _ hp)
    (mem_image_of_mem _ hq) h

namespace Refinement

variable {V W : HQFT.Cobordism.{0} 2} {Γ' : UprightGraph W} {Γ : UprightGraph V}
  {f : V.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.W} (F : Γ'.Refinement Γ f) (hF : Surjective F.coupon)
  (hΓ : Γ'.IsTied)

include hF

theorem bijective_coupon : Bijective F.coupon :=
  ⟨F.injective_coupon, hF⟩

/-- Attached ends are kept. -/
theorem arc_leg_eq (top : Bool) (a : Γ'.Slot) {s z : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ Icc (-1 : ℝ) 1) : Γ'.arc (Γ'.leg top a) (s, level (!top), z) =
      f (Γ.arc (F.arc (Γ'.leg top a)) (s, level (!top), z)) := by
  obtain ⟨c, i⟩ := a
  obtain ⟨c, rfl⟩ := hF c
  have h := F.coupon_eq c (show (portPlace (Γ.size c) (i.cast (F.size_eq c)) s, level top, z) ∈ box
    from ⟨portPlace_mem _ hs, level_mem top, hz⟩)
  rw [F.arc_leg, Γ'.arc_level top _ hs hz, Γ.arc_level top _ hs hz]
  refine Eq.trans ?_ h
  simp [F.size_eq]

include hΓ

/-- All ends are kept. -/
theorem arc_end_eq (r : Γ'.Arc) (e : Bool) {s z : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ Icc (-1 : ℝ) 1) :
    Γ'.arc r (s, level e, z) = f (Γ.arc (F.arc r) (s, level e, z)) := by
  by_cases h : r ∈ range (Γ'.leg !e)
  · obtain ⟨a, rfl⟩ := h
    simpa using F.arc_leg_eq hF (!e) a hs hz
  have h' : r ∈ range (Γ'.leg e) := by
    obtain ⟨top, ht⟩ := hΓ r
    by_cases he : top = e
    · exact he ▸ ht
    · exact (h (Bool.eq_not.2 he ▸ ht)).elim
  have hb : ∀ e, (s, level e, z) ∈ box := fun e => ⟨hs, level_mem e, hz⟩
  obtain ⟨t, ht, he⟩ := F.arc_eq r _ (hb e)
  have h₁ : f (Γ.arc (F.arc r) (s, t, z)) ∈ (𝓡∂ (2 + 1)).boundary W.W :=
    he ▸ (Γ'.arc_mem_boundary_iff r (hb e)).2 ⟨e, h, rfl⟩
  have h₂ := (f.isLocalDiffeomorph.preimage_boundary (by simp)).subset h₁
  obtain ⟨e', -, rfl : t = level e'⟩ := (Γ.arc_mem_boundary_iff _ ⟨hs, ht, hz⟩).1 h₂
  by_cases h₃ : e' = e
  · exact h₃ ▸ he
  obtain rfl : e' = !e := Bool.eq_not.2 h₃
  obtain ⟨a, rfl⟩ := h'
  have h₄ := (Γ'.isThick_arc _).injOn_box (hb e) (hb !e) (he.trans (F.arc_leg_eq hF e a hs hz).symm)
  cases e <;> simp [level] at h₄

theorem exists_arc_eq_map (r : Γ'.Arc) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    ∃ t ∈ Icc (0 : ℝ) 1, Γ'.arc r (p.1, t, p.2.2) = f (Γ.arc (F.arc r) p) :=
  exists_eq_of_line (F.continuousOn_comp_arc _) (F.injOn_comp_arc _) (Γ'.continuousOn_arc r)
    (F.arc_eq r) (by
      rintro ⟨s, t, z⟩ hp (rfl | rfl)
      exacts [F.arc_end_eq hF hΓ r false hp.1 hp.2.2, F.arc_end_eq hF hΓ r true hp.1 hp.2.2]) hp

theorem bijective_arc : Bijective F.arc := by
  have hm : ((1 / 2 : ℝ), (1 / 2 : ℝ), (0 : ℝ)) ∈ box := by norm_num [box]
  constructor
  · intro r r' h
    obtain ⟨t, ht, e⟩ := F.exists_arc_eq_map hF hΓ r hm
    obtain ⟨t', ht', e'⟩ := F.exists_arc_eq_map hF hΓ r' hm
    rw [h] at e
    exact Γ'.arc_unique (e.trans e'.symm) ⟨hm.1, ht, hm.2.2⟩ ⟨hm.1, ht', hm.2.2⟩
  · intro a
    have ha : Γ.arc a (1 / 2, 1 / 2, 0) ∈ Γ.support :=
      .inr (mem_iUnion.2 ⟨a, mem_image_of_mem _ (by norm_num)⟩)
    rcases F.mapsTo_support ha with h | h <;> obtain ⟨r, q, hq, h⟩ := mem_iUnion.1 h
    · obtain ⟨c, rfl⟩ := hF r
      have hb : q ∈ box := ⟨hq.1, hq.2.1, by rw [hq.2.2]; norm_num⟩
      obtain ⟨top, -, -, h'⟩ := Γ.arc_coupon a c _ hm _ hb
        (f.injective (h.symm.trans (F.coupon_eq c hb)))
      cases top <;> norm_num [level] at h'
    · have hb : q ∈ box := ⟨by rw [hq.1]; norm_num, hq.2.1, by rw [hq.2.2]; norm_num⟩
      obtain ⟨t, ht, e⟩ := F.arc_eq r q hb
      exact ⟨r, Γ.arc_unique (f.injective (e.symm.trans h)) ⟨hb.1, ht, hb.2.2⟩ hm⟩

/-- **The inverse of a refinement without new coupons.** -/
def symm : Γ.Refinement Γ' f.symm where
  continuous := f.symm.continuous
  injective := f.symm.injective
  mapsTo_boundary := (f.symm.isLocalDiffeomorph.preimage_boundary (by simp)).superset
  mapsTo_support := by
    rintro _ (h | h) <;> obtain ⟨r, q, hq, rfl⟩ := mem_iUnion.1 h
    · obtain ⟨c, rfl⟩ := hF r
      have hb : q ∈ box := ⟨hq.1, hq.2.1, by rw [hq.2.2]; norm_num⟩
      exact .inl (mem_iUnion.2 ⟨c, q, hq, (f.symm_apply_apply _).symm.trans
        (congrArg f.symm (F.coupon_eq c hb).symm)⟩)
    · have hb : q ∈ box := ⟨by rw [hq.1]; norm_num, hq.2.1, by rw [hq.2.2]; norm_num⟩
      obtain ⟨t, ht, e⟩ := F.arc_eq r q hb
      exact .inr (mem_iUnion.2 ⟨F.arc r, (q.1, t, q.2.2), ⟨hq.1, ht, hq.2.2⟩,
        (f.symm_apply_apply _).symm.trans (congrArg f.symm e.symm)⟩)
  arc := (Equiv.ofBijective _ (F.bijective_arc hF hΓ)).symm
  coupon := (Equiv.ofBijective _ (F.bijective_coupon hF)).symm
  injective_coupon := Equiv.injective _
  size_eq c := by
    have h := F.size_eq ((Equiv.ofBijective _ (F.bijective_coupon hF)).symm c)
    rw [Equiv.ofBijective_apply_symm_apply F.coupon] at h
    exact h.symm
  arc_leg top c i := by
    have key : ∀ {c₀ c} (h : F.coupon c₀ = c) (h' : Γ.size c₀ = Γ'.size c) (i : Fin (Γ.size c₀)),
        F.arc (Γ'.leg top ⟨c, i.cast h'⟩) = Γ.leg top ⟨c₀, i⟩ := by
      rintro c₀ _ rfl h' i
      exact F.arc_leg top c₀ _
    exact (Equiv.symm_apply_eq _).2 (key (Equiv.ofBijective_apply_symm_apply _ _ _) _ i).symm
  coupon_eq c p hp := by
    have h := F.coupon_eq ((Equiv.ofBijective _ (F.bijective_coupon hF)).symm c) hp
    rw [Equiv.ofBijective_apply_symm_apply F.coupon] at h
    exact (f.symm_apply_apply _).symm.trans (congrArg f.symm h.symm)
  arc_eq r q hq := by
    obtain ⟨t, ht, h⟩ := F.exists_arc_eq_map hF hΓ ((Equiv.ofBijective _
      (F.bijective_arc hF hΓ)).symm r) hq
    rw [Equiv.ofBijective_apply_symm_apply F.arc] at h
    exact ⟨t, ht, (f.symm_apply_apply _).symm.trans (congrArg f.symm h.symm)⟩
  size_inserted c hc := (hc (Equiv.surjective _ c)).elim
  arc_inserted c hc := (hc (Equiv.surjective _ c)).elim
  coupon_inserted c hc := (hc (Equiv.surjective _ c)).elim

end Refinement

end FurtherTheorems.GraphHQFT.UprightGraph

end
