/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Composition

/-!
# Shortened arcs that run on in coupons

An upright graph lies in a larger one, where its arcs may be shorter.  Where an arc is shortened it
runs on in a coupon with one arc on each base.  If it does so up to the boundary, what is missing of
the arc is on this coupon.

## Main definitions

* `FurtherTheorems.GraphHQFT.UprightGraph.Portion.RunsOn`: an arc runs on in a coupon.

## Main results

* `FurtherTheorems.GraphHQFT.UprightGraph.Portion.isOn_of_forall`: what is missing of the arcs is on
  coupons.
-/

open Set RibbonGraphB
open scoped Manifold unitInterval

noncomputable section

namespace FurtherTheorems.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box portPlace)
open FurtherTheory.GraphHQFT.RibbonGraph (portPlace_mem level_mem)

/-- A connected set on a line contains the points between two of its points. -/
theorem mem_of_isPreconnected {Y : Type*} [TopologicalSpace Y] {f : I → Y}
    (hf : Topology.IsInducing f) {K : Set Y} (hK : IsPreconnected K) (h : K ⊆ range f) {a b u : I}
    (ha : f a ∈ K) (hb : f b ∈ K) (hu : u ∈ uIcc a b) : f u ∈ K :=
  (hf.isPreconnected_image.1 (by rwa [image_preimage_eq_of_subset h])).ordConnected.uIcc_subset
    ha hb hu

namespace UprightGraph.Portion

variable {V W : HQFT.Cobordism.{0} 2} {Γ : UprightGraph V} {Υ : UprightGraph W} (F : Γ.Portion Υ)
  {K : Set Υ.Coupon}

/-- **The arc `r` runs on in the coupon `c`**, from the base where its end `e` is up to the height
`t`. -/
def RunsOn (r : Γ.Arc) (e : Bool) (c : Υ.Coupon) (t : ℝ) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, ∀ h ∈ uIcc (level !e) t, ∃ t ∈ Icc (0 : ℝ) 1,
    Υ.coupon c (portPlace 1 0 s, h, z) = F.map (Γ.arc r (s, t, z))

/-- The end of a shortened arc on a coupon with one arc on each base. -/
theorem arc_level_eq {r : Υ.Arc} {e : Bool} {c : Υ.Coupon} {i} (hl : Υ.leg (!e) ⟨c, i⟩ = r)
    (hn : Υ.size c = 1) {s z : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (-1 : ℝ) 1) :
    Υ.arc r (s, level e, z) = Υ.coupon c (portPlace 1 0 s, level (!e), z) := by
  have h := Υ.arc_level (!e) ⟨c, i⟩ hs hz
  rw [Bool.not_not, hl] at h
  have : ∀ {n : ℕ} (i : Fin n), n = 1 → portPlace n i s = portPlace 1 0 s := by
    rintro _ i rfl
    rw [Subsingleton.elim i 0]
    rfl
  exact h.trans (congrArg (fun s => Υ.coupon c (s, level (!e), z)) (this i hn))

variable {F} in
/-- The base belongs to the arc. -/
theorem runsOn_of_ne {r : Γ.Arc} {e : Bool} {c : Υ.Coupon} {i} (hl : Υ.leg (!e) ⟨c, i⟩ = F.arc r)
    (hn : Υ.size c = 1) {t : ℝ} (H : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1,
      ∀ h ∈ uIcc (level !e) t, h ≠ level (!e) → ∃ t ∈ Icc (0 : ℝ) 1,
        Υ.coupon c (portPlace 1 0 s, h, z) = F.map (Γ.arc r (s, t, z))) : F.RunsOn r e c t := by
  intro s hs z hz h hh
  obtain rfl | hne := eq_or_ne h (level !e)
  · obtain ⟨t, ht, -, h⟩ := F.exists_arc_eq r (s, level e, z) ⟨hs, level_mem e, hz⟩
    exact ⟨t, ht, (arc_level_eq hl hn hs hz).symm.trans h⟩
  · exact H s hs z hz h hh hne

/-- **What is missing of the arcs is on coupons** if each end of an arc is kept or is on a coupon
with one arc on each base in which the arc runs on to the boundary. -/
theorem isOn_of_forall (H : ∀ r e, (∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1,
      F.map (Γ.arc r (s, level e, z)) = Υ.arc (F.arc r) (s, level e, z)) ∨
    ∃ c ∉ K, ∃ i, Υ.leg (!e) ⟨c, i⟩ = F.arc r ∧ Υ.size c = 1 ∧ ∃ t ∈ Icc (0 : ℝ) 1,
      F.RunsOn r e c t ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1,
        Υ.coupon c (portPlace 1 0 s, t, z) ∈ F.map '' (𝓡∂ (2 + 1)).boundary V.W) : F.IsOn K := by
  rintro r ⟨s, u, z⟩ ⟨hs : s ∈ Icc (0 : ℝ) 1, hu, hz : z ∈ Icc (-1 : ℝ) 1⟩
  let G : I → W.W := fun u => F.map (Γ.arc r (s, u, z))
  have hG : Topology.IsInducing G := by
    have hc : Continuous G := F.map.continuous.comp ((Γ.continuousOn_arc r).comp_continuous
      (f := fun u : I => (s, (u : ℝ), z)) (by fun_prop) fun u => ⟨hs, u.2, hz⟩)
    refine (hc.isClosedEmbedding fun a b h => Subtype.ext ?_).isInducing
    exact congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) (F.injOn_comp_arc r ⟨hs, a.2, hz⟩ ⟨hs, b.2, hz⟩ h)
  let B : I → W.W := fun t => Υ.arc (F.arc r) (s, t, z)
  have hB : Continuous B := (Υ.continuousOn_arc _).comp_continuous
    (f := fun u : I => (s, (u : ℝ), z)) (by fun_prop) fun u => ⟨hs, u.2, hz⟩
  have hBG : ∀ t : I, ∃ u : I, cmp (u : ℝ) (1 / 2) = cmp (t : ℝ) (1 / 2) ∧ B t = G u := fun t => by
    obtain ⟨u, hu, hc, h⟩ := F.exists_arc_eq r (s, t, z) ⟨hs, t.2, hz⟩
    exact ⟨⟨u, hu⟩, hc, h⟩
  have hm : B unitHalf = G unitHalf := by
    obtain ⟨u, hc, h⟩ := hBG unitHalf
    obtain rfl : u = unitHalf := Subtype.ext ((cmp_eq_eq_iff _ _).1 (hc.trans (cmp_self_eq_eq _)))
    exact h
  have hBr : range B ⊆ range G := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨u, -, h⟩ := hBG t
    exact ⟨u, h.symm⟩
  let S : Set W.W := {y | (∃ t ∈ Icc (0 : ℝ) 1, y = Υ.arc (F.arc r) (s, t, z)) ∨
    ∃ c ∉ K, ∃ t ∈ Icc (0 : ℝ) 1, y = Υ.coupon c (portPlace 1 0 s, t, z)}
  have hBS : range B ⊆ S := by
    rintro _ ⟨t, rfl⟩
    exact .inl ⟨t, t.2, rfl⟩
  have key : ∀ e, ∃ A ⊆ range G, A ⊆ S ∧ IsPreconnected A ∧ B unitHalf ∈ A ∧
      G (unitLevel e) ∈ A := by
    intro e
    obtain he | ⟨c, hc, i, hl, hn, t, ht, h₁, h₂⟩ := H r e
    · exact ⟨range B, hBr, hBS, isPreconnected_range hB, ⟨_, rfl⟩, unitLevel e, (he s hs z hz).symm⟩
    let C : Set W.W := (fun h => Υ.coupon c (portPlace 1 0 s, h, z)) '' uIcc (level !e) t
    have hp : portPlace 1 0 s ∈ Icc (0 : ℝ) 1 := portPlace_mem (0 : Fin 1) hs
    have hh : uIcc (level !e) t ⊆ Icc 0 1 := ordConnected_Icc.uIcc_subset (level_mem _) ht
    have hCG : C ⊆ range G := by
      rintro _ ⟨h, hh, rfl⟩
      obtain ⟨t, ht, h⟩ := h₁ s hs z hz h hh
      exact ⟨⟨t, ht⟩, h.symm⟩
    have hCS : C ⊆ S := by
      rintro _ ⟨h, h', rfl⟩
      exact .inr ⟨c, hc, h, hh h', rfl⟩
    have hC : IsPreconnected C := isPreconnected_uIcc.image _
      ((Υ.continuousOn_coupon c).comp (by fun_prop) fun h h' => ⟨hp, hh h', hz⟩)
    have hBC : B (unitLevel e) ∈ C := ⟨_, left_mem_uIcc, (arc_level_eq hl hn hs hz).symm⟩
    refine ⟨range B ∪ C, union_subset hBr hCG, union_subset hBS hCS,
      (isPreconnected_range hB).union _ ⟨_, rfl⟩ hBC hC, .inl ⟨_, rfl⟩, .inr ?_⟩
    obtain ⟨v, hv, hv'⟩ := h₂ s hs z hz
    obtain ⟨u, hu, h⟩ := h₁ s hs z hz t right_mem_uIcc
    obtain rfl := F.injective_map (hv'.trans h)
    obtain ⟨U, -, hU, -, -, HU⟩ := Γ.isThick_arc r
    obtain ⟨e', -, rfl : u = level e'⟩ := (HU _ ⟨hU ⟨hs, hu, hz⟩, fun _ => hu.1,
      fun _ => hu.2⟩).2.1.1 hv
    have hC' : G (unitLevel e') ∈ C := ⟨t, right_mem_uIcc, h⟩
    obtain rfl | rfl : e' = e ∨ e' = !e := by cases e <;> cases e' <;> simp
    · exact hC'
    obtain ⟨θ, hθ, h⟩ := hBG (unitLevel e)
    obtain ⟨h, h', e'⟩ : G unitHalf ∈ C :=
      mem_of_isPreconnected hG hC hCG (h ▸ hBC) hC' <| by
        cases e
        · have h₁ := (cmp_eq_lt_iff _ _).1 (hθ.trans ((cmp_eq_lt_iff _ _).2 (by
            norm_num [unitLevel, level])))
          exact mem_uIcc_of_le h₁.le unitHalf.2.2
        · have h₁ := (cmp_eq_gt_iff _ _).1 (hθ.trans ((cmp_eq_gt_iff _ _).2 (by
            norm_num [unitLevel, level])))
          exact mem_uIcc_of_ge unitHalf.2.1 h₁.le
    obtain ⟨top, -, -, h⟩ := Υ.arc_coupon (F.arc r) c (s, 1 / 2, z) ⟨hs, by norm_num, hz⟩ _
      ⟨hp, hh h', hz⟩ (hm.trans e'.symm)
    cases top <;> norm_num [level] at h
  obtain ⟨A, hA, hAS, hAc, hA₁, hA₂⟩ := key false
  obtain ⟨A', hA', hAS', hAc', hA₁', hA₂'⟩ := key true
  exact union_subset hAS hAS' (mem_of_isPreconnected hG (hAc.union _ hA₁ hA₁' hAc')
    (union_subset hA hA') (.inl hA₂) (.inr hA₂') (u := ⟨u, hu⟩) (mem_uIcc_of_le hu.1 hu.2))

end UprightGraph.Portion

end FurtherTheorems.GraphHQFT

end
