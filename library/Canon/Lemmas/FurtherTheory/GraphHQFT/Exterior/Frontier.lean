/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Exterior.BodyChart
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Exterior.Frontier

/-!
# The frontier of the body of a ribbon graph

The exterior of a ribbon graph meets its body in the sides of the coupons, less the open ports at
their two bases, and in the long sides of the arcs.  The ends of the arcs on the boundary of the
manifold are inner to the body but for their edges.

## Main definitions

* `FurtherTheory.GraphHQFT.couponSides`: the sides of a coupon, less its open ports.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.coupon_mem_interior_iff`, `arc_mem_interior_iff`: the inner
  points of the body on coupons and on arcs.
* `FurtherTheory.GraphHQFT.RibbonGraph.body_inter_exterior`: the frontier.
-/

open Set Filter Topology RibbonGraphB
open HQFTExterior (portRay mem_port_iff portPlace_inj portPlace_mem_Ioo couponOuter arcOuter)
open FieldTheoryResults.SurgeryHQFT (box portPlace)
open FurtherTheorems.GraphHQFT (nonempty_thickChart within_empty box_subset_within
  exists_exit_of_mem_couponOuter)

noncomputable section

namespace FurtherTheory.GraphHQFT

/-- The points of a coupon box on its sides and in no open port, when the numbers of ports at the
two bases are given. -/
def couponSides (n : Bool → ℕ) : Set (ℝ × ℝ × ℝ) :=
  {y | y ∈ box ∧ (y.1 = 0 ∨ y.1 = 1 ∨ y.2.2 = -1 ∨ y.2.2 = 1 ∨ ∃ top, y.2.1 = level top ∧
    ∀ i : Fin (n top), y.1 ∉ Ioo (portPlace (n top) i 0) (portPlace (n top) i 1))}

/-- A base is at one of two heights. -/
theorem level_injective : Function.Injective level := by
  intro a b h
  cases a <;> cases b <;> simp [level] at h ⊢

/-- From a point of the surface of the box off the open ports some direction leaves the box and the
rays at the ports. -/
theorem exists_exit_of_mem_couponSides {n : Bool → ℕ} {y : ℝ × ℝ × ℝ} (hy : y ∈ couponSides n) :
    ∃ w : ℝ × ℝ × ℝ, ∀ t : ℝ, 0 < t → y + t • w ∉ box ∧ ∀ (top : Bool) (i : Fin (n top)),
      y ∈ portRay (n top) i top → y + t • w ∉ portRay (n top) i top := by
  obtain ⟨hyb, hy⟩ := hy
  by_cases h : ∃ top, y.2.1 = level top
  · obtain ⟨top, h⟩ := h
    have hmem : y ∈ couponOuter (n top) := by
      refine ⟨hyb, ?_⟩
      rcases hy with hy | hy | hy | hy | ⟨top', h', hy⟩
      · exact Or.inl hy
      · exact Or.inr (Or.inl hy)
      · exact Or.inr (Or.inr (Or.inl hy))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hy)))
      · obtain rfl := level_injective (h'.symm.trans h)
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by cases top' <;> simp [h, level], hy⟩)))
    obtain ⟨w, hw⟩ := exists_exit_of_mem_couponOuter hmem
    refine ⟨w, fun t ht => ⟨(hw t ht).1, fun top' i hi => ?_⟩⟩
    obtain rfl := level_injective ((eq_level_of_mem_portRay hi hyb).symm.trans h)
    exact (hw t ht).2 i top' hi
  · have hmem : y ∈ couponOuter 0 := by
      refine ⟨hyb, ?_⟩
      rcases hy with hy | hy | hy | hy | ⟨top', h', -⟩
      · exact Or.inl hy
      · exact Or.inr (Or.inl hy)
      · exact Or.inr (Or.inr (Or.inl hy))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hy)))
      · exact absurd ⟨top', h'⟩ h
    obtain ⟨w, hw⟩ := exists_exit_of_mem_couponOuter hmem
    exact ⟨w, fun t ht => ⟨(hw t ht).1, fun top' i hi =>
      absurd ⟨top', eq_level_of_mem_portRay hi hyb⟩ h⟩⟩

/-- Off the sides the box and the rays at the ports are a neighbourhood. -/
theorem box_union_portRay_mem_nhds {n : Bool → ℕ} {y : ℝ × ℝ × ℝ} (hy : y ∈ box)
    (h : y ∉ couponSides n) :
    {y' | y' ∈ box ∨ ∃ (top : Bool) (i : Fin (n top)), y' ∈ portRay (n top) i top} ∈ 𝓝 y := by
  simp only [couponSides, mem_ofPred_eq, hy, true_and, not_or, not_exists, not_and, not_forall,
    not_not] at h
  obtain ⟨hx₀, hx₁, hz₀, hz₁, hu⟩ := h
  have hx : Ioo (0 : ℝ) 1 ∈ 𝓝 y.1 := Ioo_mem_nhds (lt_of_le_of_ne hy.1.1 (Ne.symm hx₀))
    (lt_of_le_of_ne hy.1.2 hx₁)
  have hz : Ioo (-1 : ℝ) 1 ∈ 𝓝 y.2.2 := Ioo_mem_nhds (lt_of_le_of_ne hy.2.2.1 (Ne.symm hz₀))
    (lt_of_le_of_ne hy.2.2.2 hz₁)
  by_cases hk : ∃ top, y.2.1 = level top
  · obtain ⟨top, hk⟩ := hk
    obtain ⟨i, hi⟩ := hu top hk
    have hb : cond top (Ioi 0) (Iio 1) ∈ 𝓝 y.2.1 := by
      rw [hk]
      cases top <;> simp [level]
      exacts [Iio_mem_nhds one_pos, Ioi_mem_nhds one_pos]
    refine mem_of_superset (prod_mem_nhds (isOpen_Ioo.mem_nhds hi) (prod_mem_nhds hb hz)) ?_
    rintro y' ⟨h₁, h₂, h₃⟩
    by_cases h : y'.2.1 ∈ Icc (0 : ℝ) 1
    · obtain ⟨s, hs, hs'⟩ := (mem_port_iff i).1 (Ioo_subset_Icc_self h₁)
      exact Or.inl ⟨hs' ▸ Ioo_subset_Icc_self (portPlace_mem_Ioo i hs), h, Ioo_subset_Icc_self h₃⟩
    · refine Or.inr ⟨top, i, Ioo_subset_Icc_self h₁, ?_, Ioo_subset_Icc_self h₃⟩
      by_contra h'
      cases top
      · exact h ⟨(not_le.1 (by simpa using h')).le, le_of_lt h₂⟩
      · exact h ⟨le_of_lt h₂, (not_le.1 (by simpa using h')).le⟩
  · refine mem_of_superset (prod_mem_nhds hx (prod_mem_nhds (Ioo_mem_nhds
      (lt_of_le_of_ne hy.2.1.1 fun h => hk ⟨false, h.symm⟩)
      (lt_of_le_of_ne hy.2.1.2 fun h => hk ⟨true, h⟩)) hz)) ?_
    rintro y' ⟨h₁, h₂, h₃⟩
    exact Or.inl ⟨Ioo_subset_Icc_self h₁, Ioo_subset_Icc_self h₂, Ioo_subset_Icc_self h₃⟩

namespace RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)

/-- **The inner points of the body on a coupon.** -/
theorem coupon_mem_interior_iff (c : Fin Γ.coupons) {y : ℝ × ℝ × ℝ} (hy : y ∈ box) :
    Γ.coupon c y ∈ interior Γ.body ↔ y ∉ couponSides fun top => (Γ.legs c top).length := by
  obtain ⟨C⟩ := nonempty_thickChart (Γ.isThick_coupon c)
  obtain ⟨N, hN, hNC, hyN, hbody⟩ := Γ.exists_body_eq_coupon c C hy
  rw [C.mem_interior_iff ⟨C.box_subset hy, by simp [within_empty]⟩, within_empty, nhdsWithin_univ]
  constructor
  · intro h hout
    obtain ⟨w, hw⟩ := exists_exit_of_mem_couponSides hout
    have hc : Tendsto (fun t : ℝ => y + t • w) (𝓝[>] 0) (𝓝 y) := by
      have : Continuous fun t : ℝ => y + t • w := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ⟨h₁, h₂⟩, ht⟩ := ((hc.eventually (inter_mem h (hN.mem_nhds hyN))).and
      self_mem_nhdsWithin).exists
    obtain ⟨h₃, h₄⟩ := hbody _ h₂
    rcases h₃.1 h₁ with h | ⟨top, i, h⟩
    · exact (hw t ht).1 h
    · exact (hw t ht).2 top i (h₄ top i h) h
  · exact fun hout => mem_of_superset (inter_mem (hN.mem_nhds hyN)
      (box_union_portRay_mem_nhds hy hout)) fun y' hy' => (hbody y' hy'.1).1.2 hy'.2

/-- **The inner points of the body on an arc**, outside the coupons. -/
theorem arc_mem_interior_iff (r : Fin Γ.arcs) {p : ℝ × ℝ × ℝ} (hp : p ∈ box)
    (hc : ∀ c, Γ.arc r p ∉ Γ.coupon c '' box) : Γ.arc r p ∈ interior Γ.body ↔ p ∉ arcOuter := by
  obtain ⟨D⟩ := nonempty_thickChart (Γ.isThick_arc r)
  set F : Set Bool := {e | ∀ c top, (r, e) ∉ Γ.legs c top}
  obtain ⟨N, hN, -, hpN, hbody⟩ := Γ.exists_body_eq_arc r rfl D hp hc
  rw [D.mem_interior_iff ⟨D.box_subset hp, box_subset_within _ hp⟩]
  constructor
  · rintro h ⟨-, hout⟩
    obtain ⟨w, hw₀, hw⟩ : ∃ w : ℝ × ℝ × ℝ, w.2.1 = 0 ∧ ∀ t : ℝ, 0 < t →
        p + t • w ∉ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1 := by
      rcases hout with h | h | h | h
      · exact ⟨(-1, 0, 0), rfl, fun t ht hb => by have := hb.1.1; simp [h] at this; linarith⟩
      · exact ⟨(1, 0, 0), rfl, fun t ht hb => by have := hb.1.2; simp [h] at this; linarith⟩
      · exact ⟨(0, 0, -1), rfl, fun t ht hb => by have := hb.2.2.1; simp [h] at this; linarith⟩
      · exact ⟨(0, 0, 1), rfl, fun t ht hb => by have := hb.2.2.2; simp [h] at this; linarith⟩
    have hin : ∀ t : ℝ, p + t • w ∈ within F := fun t => by
      have := box_subset_within F hp
      simpa [within, hw₀] using this
    have hc : Tendsto (fun t : ℝ => p + t • w) (𝓝[>] 0) (𝓝[within F] p) := by
      have : Continuous fun t : ℝ => p + t • w := by fun_prop
      exact tendsto_nhdsWithin_iff.2 ⟨by simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds,
        Eventually.of_forall hin⟩
    obtain ⟨t, ⟨h₁, h₂⟩, ht⟩ := ((hc.eventually (inter_mem h (mem_nhdsWithin_of_mem_nhds
      (hN.mem_nhds hpN)))).and self_mem_nhdsWithin).exists
    exact hw t ht ((hbody _ ⟨h₂, hin t⟩).1 h₁)
  · intro hout
    simp only [arcOuter, mem_ofPred_eq, hp, true_and, not_or] at hout
    obtain ⟨hx₀, hx₁, hz₀, hz₁⟩ := hout
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hN.mem_nhds hpN), mem_nhdsWithin_of_mem_nhds
      (prod_mem_nhds (Icc_mem_nhds (lt_of_le_of_ne hp.1.1 (Ne.symm hx₀))
        (lt_of_le_of_ne hp.1.2 hx₁)) (prod_mem_nhds univ_mem
        (Icc_mem_nhds (lt_of_le_of_ne hp.2.2.1 (Ne.symm hz₀)) (lt_of_le_of_ne hp.2.2.2 hz₁)))),
      self_mem_nhdsWithin] with y h₁ h₂ h₃
    exact (hbody y ⟨h₁, h₃⟩).2 h₂

/-- Where a point of an arc is on a coupon, it is in a port. -/
theorem exists_port_of_eq {r : Fin Γ.arcs} {c : Fin Γ.coupons} {p q : ℝ × ℝ × ℝ} (hp : p ∈ box)
    (hq : q ∈ box) (h : Γ.arc r p = Γ.coupon c q) :
    ∃ (top : Bool) (i : Fin (Γ.legs c top).length),
      q = joint (Γ.legs c top).length i ((Γ.legs c top).get i).2 top p.1 0 p.2.2 := by
  obtain ⟨e, top, hm, hpe⟩ := Γ.arc_coupon r c p hp q hq h
  obtain ⟨i, hi⟩ := List.get_of_mem hm
  have key := Γ.arc_level c top i hp.1 hp.2.2
  rw [hi, ← hpe] at key
  obtain ⟨C⟩ := nonempty_thickChart (Γ.isThick_coupon c)
  have hsub : box ⊆ C.dom ∩ within ∅ := fun y hy => ⟨C.box_subset hy, box_subset_within _ hy⟩
  exact ⟨top, i, C.injOn (hsub hq) (hsub (joint_mem i _ top hp.1 hp.2.2))
    (h.symm.trans (by rw [hi]; exact key))⟩

/-- The edges of a port are in no open port. -/
theorem portPlace_notMem_Ioo {n : ℕ} (i j : Fin n) {s : ℝ} (hs : s = 0 ∨ s = 1) :
    portPlace n i s ∉ Ioo (portPlace n j 0) (portPlace n j 1) := by
  intro h
  obtain ⟨t, ht, e⟩ := (mem_port_iff j).1 (Ioo_subset_Icc_self h)
  obtain ⟨rfl, rfl⟩ := portPlace_inj ht (by rcases hs with rfl | rfl <;> simp) e
  rcases hs with rfl | rfl
  · exact lt_irrefl _ h.1
  · exact lt_irrefl _ h.2

/-- **The frontier of the body**: the sides of the coupons off the open ports and the long sides of
the arcs. -/
theorem body_inter_exterior : Γ.body ∩ Γ.exterior =
    (⋃ c, Γ.coupon c '' couponSides fun top => (Γ.legs c top).length) ∪
      ⋃ r, Γ.arc r '' arcOuter := by
  refine Subset.antisymm ?_ (union_subset (iUnion_subset fun c => ?_) (iUnion_subset fun r => ?_))
  · rintro q ⟨hq, hqi⟩
    by_cases hc : ∃ c, q ∈ Γ.coupon c '' box
    · obtain ⟨c, y, hy, rfl⟩ := hc
      exact Or.inl (mem_iUnion.2 ⟨c, mem_image_of_mem _
        (not_not.1 fun h => hqi ((Γ.coupon_mem_interior_iff c hy).2 h))⟩)
    · obtain ⟨r, p, hp, rfl⟩ := (Γ.mem_body_iff.1 hq).resolve_left hc
      exact Or.inr (mem_iUnion.2 ⟨r, mem_image_of_mem _
        (not_not.1 fun h => hqi ((Γ.arc_mem_interior_iff r hp (not_exists.1 hc)).2 h))⟩)
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨Γ.mem_body_iff.2 (Or.inl ⟨c, mem_image_of_mem _ hy.1⟩),
      fun h => (Γ.coupon_mem_interior_iff c hy.1).1 h hy⟩
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨Γ.mem_body_iff.2 (Or.inr ⟨r, mem_image_of_mem _ hp.1⟩), fun h => ?_⟩
    by_cases hc : ∃ c, Γ.arc r p ∈ Γ.coupon c '' box
    · obtain ⟨c, y, hy, hpy⟩ := hc
      rw [← hpy, Γ.coupon_mem_interior_iff c hy] at h
      obtain ⟨top, i, rfl⟩ := Γ.exists_port_of_eq hp.1 hy hpy.symm
      generalize ((Γ.legs c top).get i).2 = e at h hy
      have h₁ : (joint (Γ.legs c top).length i e top p.1 0 p.2.2).2 = (level top, p.2.2) := by
        unfold joint
        split_ifs <;> simp
      have h₂ : (p.1 = 0 ∨ p.1 = 1) → ∀ j : Fin (Γ.legs c top).length,
          (joint (Γ.legs c top).length i e top p.1 0 p.2.2).1 ∉
            Ioo (portPlace (Γ.legs c top).length j 0) (portPlace (Γ.legs c top).length j 1) := by
        intro hp j
        unfold joint
        split_ifs
        · exact portPlace_notMem_Ioo i j (by rcases hp with hp | hp <;> simp [hp])
        · exact portPlace_notMem_Ioo i j hp
      refine h ⟨hy, ?_⟩
      rcases hp.2 with h | h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨top, by rw [h₁], h₂ (Or.inl h)⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨top, by rw [h₁], h₂ (Or.inr h)⟩)))
      · exact Or.inr (Or.inr (Or.inl (by rw [h₁, h])))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [h₁, h]))))
    · exact (Γ.arc_mem_interior_iff r hp.1 (not_exists.1 hc)).1 h hp

end RibbonGraph

end FurtherTheory.GraphHQFT

end
