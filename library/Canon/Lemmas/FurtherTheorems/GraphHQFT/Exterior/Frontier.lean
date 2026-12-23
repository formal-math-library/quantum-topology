/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Exterior.BodyChart
import Canon.Lemmas.FurtherProofs.Exterior.BodyFrontier

/-!
# The frontier of the body of a cut graph

The exterior of a cut graph meets its body in the sides of the coupons, less the open ports at
their two ends, and in the long sides of the arcs.  The sections of arcs on the boundary of the
manifold are inner to the body but for their edges.

## Main results

* `FurtherTheorems.GraphHQFT.CutGraph.coupon_mem_interior_iff`, `arc_mem_interior_iff`: the inner
  points of the body on coupons and on arcs.
* `FurtherTheorems.GraphHQFT.CutGraph.body_inter_exterior`: the frontier.
-/

open Set Filter Topology RibbonGraphB
open HQFTExterior (portRay mem_port_iff portPlace_inj portPlace_mem_Ioo portPlace_strictMono
  couponOuter arcOuter)
open FieldTheoryResults.SurgeryHQFT (box portPlace)
open FurtherTheory.GraphHQFT (IsThick within)

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {W : HQFT.Cobordism.{0} 2}

/-- A point of a thick box is inner to a set when the set is a neighbourhood in the coordinates of
the box. -/
theorem ThickChart.mem_interior_iff {F : Set Bool} {f : ℝ × ℝ × ℝ → W.W} (C : ThickChart F f)
    {A : Set W.W} {y : ℝ × ℝ × ℝ} (hy : y ∈ C.dom ∩ within F) :
    f y ∈ interior A ↔ f ⁻¹' A ∈ 𝓝[within F] y := by
  rw [mem_interior_iff_mem_nhds]
  constructor
  · intro h
    have := (C.continuousOn y hy).preimage_mem_nhdsWithin h
    rwa [inter_comm, nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds
      (C.isOpen_dom.mem_nhds hy.1))] at this
  · intro h
    obtain ⟨N, hN, hyN, h⟩ := mem_nhdsWithin.1 h
    refine mem_of_superset ((C.isOpen_image_of_subset (hN.inter C.isOpen_dom)
      inter_subset_right).mem_nhds (mem_image_of_mem f ⟨⟨hyN, hy.1⟩, hy.2⟩)) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact h ⟨hz.1.1, hz.2⟩

/-- From a point of the surface of the box off the open ports some direction leaves the box and the
rays at the ports. -/
theorem exists_exit_of_mem_couponOuter {n : ℕ} {y : ℝ × ℝ × ℝ} (hy : y ∈ couponOuter n) :
    ∃ w : ℝ × ℝ × ℝ, ∀ t : ℝ, 0 < t → y + t • w ∉ box ∧ ∀ (i : Fin n) (e : Bool),
      y ∈ portRay n i e → y + t • w ∉ portRay n i e := by
  obtain ⟨hyb, h | h | h | h | ⟨h, hport⟩⟩ := hy
  · exact ⟨(-1, 0, 0), fun t ht => ⟨fun hb => by
      have := hb.1.1
      simp [h] at this
      linarith, fun i e hi => absurd hi.1.1 (by
        rw [h, not_le]
        exact (portPlace_mem_Ioo i (by norm_num)).1)⟩⟩
  · exact ⟨(1, 0, 0), fun t ht => ⟨fun hb => by
      have := hb.1.2
      simp [h] at this
      linarith, fun i e hi => absurd hi.1.2 (by
        rw [h, not_le]
        exact (portPlace_mem_Ioo i (by norm_num)).2)⟩⟩
  · exact ⟨(0, 0, -1), fun t ht => ⟨fun hb => by
      have := hb.2.2.1
      simp [h] at this
      linarith, fun i e _ hi => by
      have := hi.2.2.1
      simp [h] at this
      linarith⟩⟩
  · exact ⟨(0, 0, 1), fun t ht => ⟨fun hb => by
      have := hb.2.2.2
      simp [h] at this
      linarith, fun i e _ hi => by
      have := hi.2.2.2
      simp [h] at this
      linarith⟩⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, ∀ t : ℝ, 0 < t → y.2.1 + t * σ ∉ Icc (0 : ℝ) 1 := by
    rcases h with h | h
    · exact ⟨-1, fun t ht hb => by linarith [hb.1]⟩
    · exact ⟨1, fun t ht hb => by linarith [hb.2]⟩
  by_cases hin : ∃ (i : Fin n) (s : ℝ), s ∈ Icc (0 : ℝ) 1 ∧ portPlace n i s = y.1
  · obtain ⟨i₀, s₀, hs₀, hx⟩ := hin
    have huniq : ∀ (i : Fin n) (e : Bool), y ∈ portRay n i e → i = i₀ := fun i e hi => by
      obtain ⟨s, hs, e'⟩ := (mem_port_iff i).1 hi.1
      exact (portPlace_inj hs hs₀ (e'.trans hx.symm)).1
    have hedge : s₀ = 0 ∨ s₀ = 1 := by
      by_contra hne
      push Not at hne
      exact hport i₀ (hx ▸ ⟨portPlace_strictMono i₀ (lt_of_le_of_ne hs₀.1 hne.1.symm),
        portPlace_strictMono i₀ (lt_of_le_of_ne hs₀.2 hne.2)⟩)
    rcases hedge with rfl | rfl
    · refine ⟨(-1, σ, 0), fun t ht =>
        ⟨fun hb => hσ t ht (by simpa using hb.2.1), fun i e hi h => ?_⟩⟩
      have := h.1.1
      rw [huniq i e hi, hx] at this
      simp at this
      linarith
    · refine ⟨(1, σ, 0), fun t ht =>
        ⟨fun hb => hσ t ht (by simpa using hb.2.1), fun i e hi h => ?_⟩⟩
      have := h.1.2
      rw [huniq i e hi, hx] at this
      simp at this
      linarith
  · exact ⟨(0, σ, 0), fun t ht => ⟨fun hb => hσ t ht (by simpa using hb.2.1), fun i e hi =>
      absurd ((mem_port_iff i).1 hi.1) fun ⟨s, hs, h⟩ => hin ⟨i, s, hs, h⟩⟩⟩

namespace CutGraph

variable (Γ : CutGraph W)

/-- **The inner points of the body on a coupon.** -/
theorem coupon_mem_interior_iff (c : Fin Γ.coupons) {y : ℝ × ℝ × ℝ} (hy : y ∈ box) :
    Γ.coupon c y ∈ interior Γ.body ↔ y ∉ couponOuter (Γ.size c) := by
  obtain ⟨C⟩ := nonempty_thickChart (Γ.isThick_coupon c)
  obtain ⟨N, hN, hNC, hyN, hbody⟩ := Γ.exists_body_eq_coupon c C hy
  rw [C.mem_interior_iff ⟨C.box_subset hy, by simp [within_empty]⟩, within_empty, nhdsWithin_univ]
  constructor
  · intro h hout
    obtain ⟨w, hw⟩ := exists_exit_of_mem_couponOuter hout
    have hc : Tendsto (fun t : ℝ => y + t • w) (𝓝[>] 0) (𝓝 y) := by
      have : Continuous fun t : ℝ => y + t • w := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ⟨h₁, h₂⟩, ht⟩ := ((hc.eventually (inter_mem h (hN.mem_nhds hyN))).and
      self_mem_nhdsWithin).exists
    obtain ⟨h₃, h₄⟩ := hbody _ h₂
    rcases h₃.1 h₁ with h | ⟨i, e, h⟩
    · exact (hw t ht).1 h
    · exact (hw t ht).2 i e (h₄ i e h) h
  · intro hout
    refine mem_of_superset (inter_mem (hN.mem_nhds hyN) (?_ : {y' | y' ∈ box ∨
      ∃ (i : Fin (Γ.size c)) (e : Bool), y' ∈ portRay (Γ.size c) i e} ∈ 𝓝 y))
      fun y' hy' => (hbody y' hy'.1).1.2 hy'.2
    simp only [couponOuter, mem_ofPred_eq, hy, true_and, not_or, not_and, not_forall, not_not]
      at hout
    obtain ⟨hx₀, hx₁, hz₀, hz₁, hu⟩ := hout
    have hx : Ioo (0 : ℝ) 1 ∈ 𝓝 y.1 := Ioo_mem_nhds (lt_of_le_of_ne hy.1.1 (Ne.symm hx₀))
      (lt_of_le_of_ne hy.1.2 hx₁)
    have hz : Ioo (-1 : ℝ) 1 ∈ 𝓝 y.2.2 := Ioo_mem_nhds (lt_of_le_of_ne hy.2.2.1 (Ne.symm hz₀))
      (lt_of_le_of_ne hy.2.2.2 hz₁)
    by_cases hk : y.2.1 = 0 ∨ y.2.1 = 1
    · obtain ⟨i, hi⟩ := hu (by tauto)
      refine mem_of_superset (prod_mem_nhds (isOpen_Ioo.mem_nhds hi) (prod_mem_nhds univ_mem hz)) ?_
      rintro y' ⟨h₁, -, h₃⟩
      rcases le_or_gt y'.2.1 0 with h | h
      · exact Or.inr ⟨i, false, Ioo_subset_Icc_self h₁, by simpa using h, Ioo_subset_Icc_self h₃⟩
      rcases le_or_gt 1 y'.2.1 with h' | h'
      · exact Or.inr ⟨i, true, Ioo_subset_Icc_self h₁, by simpa using h', Ioo_subset_Icc_self h₃⟩
      · obtain ⟨s, hs, hs'⟩ := (mem_port_iff i).1 (Ioo_subset_Icc_self h₁)
        exact Or.inl ⟨hs' ▸ Ioo_subset_Icc_self (portPlace_mem_Ioo i hs), ⟨h.le, h'.le⟩,
          Ioo_subset_Icc_self h₃⟩
    · push Not at hk
      refine mem_of_superset (prod_mem_nhds hx (prod_mem_nhds (Ioo_mem_nhds
        (lt_of_le_of_ne hy.2.1.1 hk.1.symm) (lt_of_le_of_ne hy.2.1.2 hk.2)) hz)) ?_
      rintro y' ⟨h₁, h₂, h₃⟩
      exact Or.inl ⟨Ioo_subset_Icc_self h₁, Ioo_subset_Icc_self h₂, Ioo_subset_Icc_self h₃⟩

/-- **The inner points of the body on an arc**, outside the coupons. -/
theorem arc_mem_interior_iff (a : Γ.Arc) (e : Bool) {p : ℝ × ℝ × ℝ} (hp : p ∈ box)
    (hc : ∀ c, Γ.arc a e p ∉ Γ.coupon c '' box) :
    Γ.arc a e p ∈ interior Γ.body ↔ p ∉ arcOuter := by
  obtain ⟨D⟩ := nonempty_thickChart (Γ.isThick_arc a e)
  obtain ⟨N, hN, -, hpN, hbody⟩ := Γ.exists_body_eq_arc a e rfl D hp hc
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
    have hin : ∀ t : ℝ, p + t • w ∈ within {i | a ∈ Γ.cut ∧ i = e} := fun t => by
      have := box_subset_within {i | a ∈ Γ.cut ∧ i = e} hp
      simpa [within, hw₀] using this
    have hc : Tendsto (fun t : ℝ => p + t • w) (𝓝[>] 0) (𝓝[within {i | a ∈ Γ.cut ∧ i = e}] p) := by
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
theorem exists_port_of_eq {a : Γ.Arc} {e : Bool} {c : Fin Γ.coupons} {p q : ℝ × ℝ × ℝ}
    (hp : p ∈ box) (hq : q ∈ box) (h : Γ.arc a e p = Γ.coupon c q) :
    ∃ (i : Fin (Γ.size c)) (k : Bool), q = (portPlace (Γ.size c) i p.1, level k, p.2.2) := by
  obtain ⟨e', he, hpe, rfl⟩ := Γ.exists_foot_of_eq hp hq h
  obtain ⟨δ, hδ, H⟩ := Γ.arc_foot a e'
  have key := H p.1 hp.1 p.2.2 hp.2.2 0 (by simpa using hδ)
  rw [add_zero, ← hpe, mul_zero, add_zero, he] at key
  obtain ⟨C⟩ := nonempty_thickChart (Γ.isThick_coupon (Γ.foot a e').1)
  have hsub : box ⊆ C.dom ∩ within ∅ := fun y hy => ⟨C.box_subset hy, box_subset_within _ hy⟩
  refine ⟨(Γ.foot a e').2, e', C.injOn (hsub hq) (hsub ⟨Ioo_subset_Icc_self
    (portPlace_mem_Ioo _ hp.1), by cases e' <;> simp [level], hp.2.2⟩) (h.symm.trans key)⟩

/-- **The frontier of the body**: the sides of the coupons off the open ports and the long sides of
the arcs. -/
theorem body_inter_exterior : Γ.body ∩ Γ.exterior =
    (⋃ c, Γ.coupon c '' couponOuter (Γ.size c)) ∪ ⋃ a, ⋃ e, Γ.arc a e '' arcOuter := by
  refine Subset.antisymm ?_ ?_
  · rintro q ⟨hq, hqi⟩
    by_cases hc : ∃ c, q ∈ Γ.coupon c '' box
    · obtain ⟨c, y, hy, rfl⟩ := hc
      exact Or.inl (mem_iUnion.2 ⟨c, mem_image_of_mem _
        (not_not.1 fun h => hqi ((Γ.coupon_mem_interior_iff c hy).2 h))⟩)
    · push Not at hc
      obtain ⟨a, e, p, hp, rfl⟩ : ∃ a e, q ∈ Γ.arc a e '' box := by
        rcases hq with h | h
        · obtain ⟨c, h⟩ := mem_iUnion.1 h
          exact absurd h (hc c)
        · simpa using h
      exact Or.inr (mem_iUnion₂.2 ⟨a, e, mem_image_of_mem _
        (not_not.1 fun h => hqi ((Γ.arc_mem_interior_iff a e hp hc).2 h))⟩)
  · refine union_subset (iUnion_subset fun c => ?_) (iUnion₂_subset fun a e => ?_)
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨Or.inl (mem_iUnion.2 ⟨c, mem_image_of_mem _ hy.1⟩),
        fun h => (Γ.coupon_mem_interior_iff c hy.1).1 h hy⟩
    · rintro _ ⟨p, hp, rfl⟩
      refine ⟨Or.inr (mem_iUnion₂.2 ⟨a, e, mem_image_of_mem _ hp.1⟩), fun h => ?_⟩
      by_cases hc : ∃ c, Γ.arc a e p ∈ Γ.coupon c '' box
      · obtain ⟨c, y, hy, hpy⟩ := hc
        rw [← hpy, Γ.coupon_mem_interior_iff c hy] at h
        obtain ⟨i, k, rfl⟩ := Γ.exists_port_of_eq hp.1 hy hpy.symm
        have hedge : ∀ s, (s = 0 ∨ s = 1) → p.1 = s → ∀ i' : Fin (Γ.size c),
            portPlace (Γ.size c) i p.1 ∉
              Ioo (portPlace (Γ.size c) i' 0) (portPlace (Γ.size c) i' 1) := by
          intro s hs hps i' hi'
          obtain ⟨s', hs', e'⟩ := (mem_port_iff i').1 (Ioo_subset_Icc_self hi')
          obtain ⟨rfl, rfl⟩ := portPlace_inj hs' hp.1.1 e'
          rcases hs with rfl | rfl <;> rw [hps] at hi'
          · exact lt_irrefl _ hi'.1
          · exact lt_irrefl _ hi'.2
        have hk : level k = 0 ∨ level k = 1 := by cases k <;> simp [level]
        refine h ⟨hy, ?_⟩
        rcases hp.2 with h | h | h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hk, hedge 0 (Or.inl rfl) h⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hk, hedge 1 (Or.inr rfl) h⟩)))
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · push Not at hc
        exact (Γ.arc_mem_interior_iff a e hp.1 hc).1 h hp

end CutGraph

end FurtherTheorems.GraphHQFT

end
