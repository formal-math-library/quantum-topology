/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Refinement

/-!
# Inserted coupons

The arcs of a graph pass the coupons that are inserted in a refinement in the middle.

## Main results

* `FurtherTheorems.GraphHQFT.UprightGraph.Refinement.eq_half_of_mem`: the points of the graph on an
  inserted coupon are on its middle line.
-/

open Set RibbonGraphB
open scoped Manifold unitInterval

noncomputable section

namespace FurtherTheorems.GraphHQFT.UprightGraph.Refinement

open FurtherTheory.GraphHQFT.RibbonGraph (portPlace_mem level_mem)
open FieldTheoryResults.SurgeryHQFT (box portPlace)

variable {V W : HQFT.Cobordism.{0} 2} {Γ' : UprightGraph W} {Γ : UprightGraph V} {j : V.W → W.W}
  (F : Γ'.Refinement Γ j) {c : Γ'.Coupon} (hc : c ∉ range F.coupon)

include hc in
/-- The end of an arc is not on an inserted coupon. -/
theorem arc_level_ne (r : Γ.Arc) (e : Bool) {s z : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ Icc (-1 : ℝ) 1) {q : ℝ × ℝ × ℝ} (hq : q ∈ box) :
    j (Γ.arc r (s, level e, z)) ≠ Γ'.coupon c q := fun h => by
  by_cases hr : r ∈ range (Γ.leg !e)
  · obtain ⟨a, rfl⟩ := hr
    have h₁ := Γ.arc_level (!e) a hs hz
    rw [Bool.not_not] at h₁
    have hb : (portPlace (Γ.size a.1) a.2 s, level (!e), z) ∈ box :=
      ⟨portPlace_mem a.2 hs, level_mem _, hz⟩
    rw [h₁] at h
    exact (Γ'.coupon_disjoint _ _ fun e => hc ⟨a.1, e⟩).ne_of_mem (mem_image_of_mem _ hb)
      (mem_image_of_mem _ hq) ((F.coupon_eq a.1 hb).trans h)
  · obtain ⟨U, -, hU, -, -, H⟩ := Γ.isThick_arc r
    obtain ⟨U', -, hU', -, -, H'⟩ := Γ'.isThick_coupon c
    have hb := F.mapsTo_boundary ((H (s, level e, z) ⟨hU ⟨hs, level_mem e, hz⟩,
      fun _ => (level_mem e).1, fun _ => (level_mem e).2⟩).2.1.2 ⟨e, hr, rfl⟩)
    rw [h] at hb
    obtain ⟨e', he', -⟩ := (H' q ⟨hU' hq, fun h => h.elim, fun h => h.elim⟩).2.1.1 hb
    exact he'

include hc in
/-- The middle line of an inserted coupon is an interval on an arc. -/
theorem ordConnected_middle (r : Γ.Arc) : OrdConnected {y : ℝ | y ∈ Icc (0 : ℝ) 1 ∧
    ∃ t ∈ Icc (0 : ℝ) 1, j (Γ.arc r (1 / 2, y, 0)) = Γ'.coupon c (1 / 2, t, 0)} := by
  have i : Fin (Γ'.size c) := ⟨0, Γ'.size_pos c⟩
  set r₁ := F.arc (Γ'.leg false ⟨c, i⟩)
  obtain ⟨θ, hθ⟩ : ∃ θ : C(I, I), ∀ t : I, Γ'.coupon c (1 / 2, (t : ℝ), 0) =
      (j ∘ Γ.arc r₁) (1 / 2, (θ t : ℝ), 0) := by
    refine exists_continuous_height (K := I) (s := fun _ => 1 / 2) (z := fun _ => 0)
      (F.continuousOn_comp_arc r₁) (F.injOn_comp_arc r₁)
      (fun _ => by norm_num) (fun _ => by norm_num) ((Γ'.continuousOn_coupon c).comp_continuous
        (f := fun t : I => ((1 / 2 : ℝ), (t : ℝ), (0 : ℝ))) (by fun_prop)
        fun t => ⟨by norm_num, t.2, by norm_num⟩) fun t => ?_
    obtain ⟨t', ht', h⟩ := F.coupon_inserted c hc i (1 / 2) (by norm_num) t t.2 0 (by norm_num)
    rw [show portPlace 1 0 (1 / 2) = 1 / 2 by norm_num [portPlace]] at h
    exact ⟨t', ht', h⟩
  have hb : ∀ y ∈ Icc (0 : ℝ) 1, ((1 / 2 : ℝ), y, (0 : ℝ)) ∈ box := fun y hy =>
    ⟨by norm_num, hy, by norm_num⟩
  -- such points are on the interval of the coupon
  have key : ∀ y ∈ Icc (0 : ℝ) 1, ∀ t (ht : t ∈ Icc (0 : ℝ) 1),
      j (Γ.arc r (1 / 2, y, 0)) = Γ'.coupon c (1 / 2, t, 0) → r = r₁ ∧ (θ ⟨t, ht⟩ : ℝ) = y := by
    intro y hy t ht h
    have h' := F.injective (h.trans (hθ ⟨t, ht⟩))
    obtain rfl : r = r₁ := by
      by_contra hr
      exact (Γ.arc_disjoint r r₁ hr).ne_of_mem (mem_image_of_mem _ (hb y hy))
        (mem_image_of_mem _ (hb _ (θ _).2)) h'
    exact ⟨rfl, (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1)
      ((Γ.isThick_arc _).injOn_box (hb y hy) (hb _ (θ _).2) h')).symm⟩
  refine ⟨fun y₁ ⟨h₁, t₁, ht₁, e₁⟩ y₂ ⟨h₂, t₂, ht₂, e₂⟩ y hy => ?_⟩
  obtain ⟨hr, hθ₁⟩ := key y₁ h₁ t₁ ht₁ e₁
  obtain ⟨-, hθ₂⟩ := key y₂ h₂ t₂ ht₂ e₂
  have hI : y ∈ Icc (0 : ℝ) 1 := ⟨h₁.1.trans hy.1, hy.2.trans h₂.2⟩
  obtain ⟨t, ht⟩ := (isPreconnected_range θ.continuous).ordConnected.out ⟨⟨t₁, ht₁⟩, rfl⟩
    ⟨⟨t₂, ht₂⟩, rfl⟩ (show (⟨y, hI⟩ : I) ∈ Icc _ _ from
      ⟨Subtype.coe_le_coe.1 (hθ₁.trans_le hy.1), Subtype.coe_le_coe.1 (hy.2.trans_eq hθ₂.symm)⟩)
  refine ⟨hI, t, t.2, ?_⟩
  rw [hθ, ht, hr]
  rfl

/-- The square of a coupon in the graph. -/
abbrev _root_.FurtherTheorems.GraphHQFT.UprightGraph.square (Γ : UprightGraph W) (c : Γ.Coupon) :
    Set W.W :=
  Γ.coupon c '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0})

/-- The graph without one coupon. -/
def _root_.FurtherTheorems.GraphHQFT.UprightGraph.rest (Γ : UprightGraph W) (c : Γ.Coupon) :
    Set W.W :=
  (⋃ c' : {c' // c' ≠ c}, Γ.square c') ∪ ⋃ r, Γ.arc r '' ({1 / 2} ×ˢ Icc 0 1 ×ˢ {0})

theorem _root_.FurtherTheorems.GraphHQFT.UprightGraph.isClosed_square (Γ : UprightGraph W)
    (c : Γ.Coupon) : IsClosed (Γ.square c) := by
  have hs : (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0} : Set (ℝ × ℝ × ℝ)) ⊆ box := fun p hp =>
    ⟨hp.1, hp.2.1, by rw [show p.2.2 = 0 from hp.2.2]; norm_num⟩
  exact ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_singleton)).image_of_continuousOn
    ((Γ.continuousOn_coupon c).mono hs)).isClosed

theorem _root_.FurtherTheorems.GraphHQFT.UprightGraph.isClosed_rest (Γ : UprightGraph W)
    (c : Γ.Coupon) : IsClosed (Γ.rest c) := by
  have hs : ({1 / 2} ×ˢ Icc 0 1 ×ˢ {0} : Set (ℝ × ℝ × ℝ)) ⊆ box := fun p hp =>
    ⟨by rw [show p.1 = 1 / 2 from hp.1]; norm_num, hp.2.1,
      by rw [show p.2.2 = 0 from hp.2.2]; norm_num⟩
  exact (isClosed_iUnion_of_finite fun c' : {c' // c' ≠ c} => Γ.isClosed_square c').union
    (isClosed_iUnion_of_finite fun r =>
      ((isCompact_singleton.prod (isCompact_Icc.prod isCompact_singleton)).image_of_continuousOn
        ((Γ.continuousOn_arc r).mono hs)).isClosed)

theorem _root_.FurtherTheorems.GraphHQFT.UprightGraph.support_subset (Γ : UprightGraph W)
    (c : Γ.Coupon) : Γ.support ⊆ Γ.square c ∪ Γ.rest c := by
  rintro w (hw | hw)
  · obtain ⟨c', hw⟩ := mem_iUnion.1 hw
    by_cases h : c' = c
    · exact .inl (h ▸ hw)
    · exact .inr (.inl (mem_iUnion.2 ⟨⟨c', h⟩, hw⟩))
  · exact .inr (.inr hw)

/-- A coupon with one slot meets the rest of the graph on its middle line. -/
theorem _root_.FurtherTheorems.GraphHQFT.UprightGraph.exists_middle_of_mem (Γ : UprightGraph W)
    {c : Γ.Coupon} (h₁ : Γ.size c = 1) {q : ℝ × ℝ × ℝ} (hq : q ∈ Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0})
    (h : Γ.coupon c q ∈ Γ.rest c) :
    ∃ t ∈ Icc (0 : ℝ) 1, Γ.coupon c q = Γ.coupon c (1 / 2, t, 0) := by
  have hb : ∀ p ∈ (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0} : Set (ℝ × ℝ × ℝ)), p ∈ box := fun p hp =>
    ⟨hp.1, hp.2.1, by rw [show p.2.2 = 0 from hp.2.2]; norm_num⟩
  rcases h with h | h
  · obtain ⟨⟨c', hc'⟩, p, hp, e⟩ := mem_iUnion.1 h
    exact ((Γ.coupon_disjoint c' c hc').ne_of_mem (mem_image_of_mem _ (hb p hp))
      (mem_image_of_mem _ (hb q hq)) e).elim
  · obtain ⟨r, ⟨_, t, _⟩, ⟨rfl, ht, rfl⟩, e⟩ := mem_iUnion.1 h
    obtain ⟨top, i, rfl, rfl : t = level !top⟩ := Γ.arc_coupon r c _
      ⟨by norm_num, ht, by norm_num⟩ q (hb q hq) e
    refine ⟨level top, level_mem top, e.symm.trans ((Γ.arc_level top ⟨c, i⟩ (by norm_num)
      (by norm_num)).trans (congrArg (fun s => Γ.coupon c (s, level top, 0)) ?_))⟩
    have h : ∀ {n : ℕ} (i : Fin n), n = 1 → portPlace n i (1 / 2) = 1 / 2 := by
      rintro _ i rfl
      rw [Subsingleton.elim i 0]
      norm_num [portPlace]
    exact h i h₁

include hc in
/-- **The points of the graph on an inserted coupon are on its middle line.** -/
theorem eq_half_of_mem {v : V.W} (hv : v ∈ Γ.support) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (h : j v = Γ'.coupon c (s, t, 0)) : s = 1 / 2 := by
  by_contra hs'
  have hq : (s, t, (0 : ℝ)) ∈ box := ⟨hs, ht, by norm_num⟩
  rcases hv with hv | hv <;> simp only [mem_iUnion, mem_image] at hv
  · obtain ⟨c', q, ⟨hq₁, hq₂, hq₃ : q.2.2 = 0⟩, rfl⟩ := hv
    have hq' : q ∈ box := ⟨hq₁, hq₂, by rw [hq₃]; norm_num⟩
    exact (Γ'.coupon_disjoint _ _ fun e => hc ⟨c', e⟩).ne_of_mem (mem_image_of_mem _ hq')
      (mem_image_of_mem _ hq) ((F.coupon_eq c' hq').trans h)
  obtain ⟨r, ⟨_, y₀, _⟩, ⟨rfl, hy₀ : y₀ ∈ Icc (0 : ℝ) 1, rfl⟩, rfl⟩ := hv
  have hM := F.ordConnected_middle hc r
  set M := {y : ℝ | y ∈ Icc (0 : ℝ) 1 ∧
    ∃ t ∈ Icc (0 : ℝ) 1, j (Γ.arc r (1 / 2, y, 0)) = Γ'.coupon c (1 / 2, t, 0)}
  have h₀ : y₀ ∉ M := fun ⟨_, t', ht', h'⟩ => hs' (congrArg Prod.fst
    ((Γ'.isThick_coupon c).injOn_box hq (show ((1 / 2 : ℝ), t', (0 : ℝ)) ∈ box from
      ⟨by norm_num, ht', by norm_num⟩) (h.symm.trans h')))
  -- one end of the arc is on the same side of the middle line
  obtain ⟨e, he⟩ : ∃ e, ∀ y ∈ uIcc y₀ (level e), y ∉ M := by
    by_cases hlt : ∃ y ∈ M, y ≤ y₀
    · obtain ⟨y₁, h₁, hle⟩ := hlt
      exact ⟨true, fun y hy hyM => h₀ (hM.out h₁ hyM ⟨hle, (uIcc_of_le hy₀.2 ▸ hy).1⟩)⟩
    · exact ⟨false, fun y hy hyM => hlt ⟨y, hyM, (uIcc_of_ge hy₀.1 ▸ hy).2⟩⟩
  have hK : uIcc y₀ (level e) ⊆ Icc (0 : ℝ) 1 := uIcc_subset_Icc hy₀ (level_mem e)
  have hf : ContinuousOn (fun y : ℝ => j (Γ.arc r (1 / 2, y, 0))) (Icc 0 1) :=
    (F.continuousOn_comp_arc r).comp (f := fun y : ℝ => ((1 / 2 : ℝ), y, (0 : ℝ))) (by fun_prop)
      fun y hy => ⟨by norm_num, hy, by norm_num⟩
  have hl : ∀ y ∈ Icc (0 : ℝ) 1, j (Γ.arc r (1 / 2, y, 0)) ∈ Γ'.square c ∪ Γ'.rest c := fun y hy =>
    Γ'.support_subset c (F.mapsTo_support
      (.inr (mem_iUnion.2 ⟨r, (1 / 2, y, 0), ⟨rfl, hy, rfl⟩, rfl⟩)))
  have hp := isPreconnected_closed_iff.1 (isPreconnected_uIcc.image _ (hf.mono hK)) (Γ'.square c)
    (Γ'.rest c) (Γ'.isClosed_square c) (Γ'.isClosed_rest c) (by
      rintro _ ⟨y, hy, rfl⟩
      exact hl y (hK hy))
    ⟨_, mem_image_of_mem _ left_mem_uIcc, h ▸ mem_image_of_mem _ ⟨hs, ht, rfl⟩⟩
  rcases hl _ (level_mem e) with ⟨q, hq', e'⟩ | hr
  · exact F.arc_level_ne hc r e (by norm_num) (by norm_num)
      ⟨hq'.1, hq'.2.1, by rw [show q.2.2 = 0 from hq'.2.2]; norm_num⟩ e'.symm
  · obtain ⟨_, ⟨y, hy, rfl⟩, ⟨q, hq', e'⟩, hr⟩ := hp ⟨_, mem_image_of_mem _ right_mem_uIcc, hr⟩
    obtain ⟨t', ht', h'⟩ := Γ'.exists_middle_of_mem (F.size_inserted c hc) hq' (e' ▸ hr)
    exact he y hy ⟨hK hy, t', ht', e'.symm.trans h'⟩

end FurtherTheorems.GraphHQFT.UprightGraph.Refinement

end
