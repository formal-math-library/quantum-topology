/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.CutGraph
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Exterior.ThickChart
import Canon.Lemmas.FurtherProofs.Exterior.GraphBody

/-!
# The body of a cut graph near a coupon

In the coordinates of a coupon the body of a cut graph is the box and, at a port, the slab above
and below the port.  These are convex with a common inner point.

## Main definitions

* `FurtherTheorems.GraphHQFT.CutGraph.foot`: the port at which an arc is attached.

## Main results

* `FurtherTheorems.GraphHQFT.CutGraph.exists_halfSpaceChart_coupon`: the complement of the interior
  of the body has half-space charts at the points of coupons.
-/

open Set Filter Topology TopManifold RibbonGraphB
open HQFTExterior (portRay isClosed_portRay mem_port_iff portPlace_inj portPlace_mem_Ioo)
open FieldTheoryResults.SurgeryHQFT (box portPlace)
open FurtherTheory.GraphHQFT (IsThick within)

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {W : HQFT.Cobordism.{0} 2}

theorem isCompact_box : IsCompact box :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

theorem within_empty : within ∅ = univ := by
  simp [within]

theorem box_subset_within (F : Set Bool) : box ⊆ within F :=
  fun _ hp => ⟨fun _ => hp.2.1.1, fun _ => hp.2.1.2⟩

theorem isClosed_image_of_isThick {F : Set Bool} {f : ℝ × ℝ × ℝ → W.W} (h : IsThick W F f)
    {s : Set (ℝ × ℝ × ℝ)} (hs : IsClosed s) (hsb : s ⊆ box) : IsClosed (f '' s) := by
  obtain ⟨U, -, hU, hf, -⟩ := h
  exact ((isCompact_box.of_isClosed_subset hs hsb).image_of_continuousOn (hf.continuousOn.mono
    fun p hp => ⟨hU (hsb hp), box_subset_within F (hsb hp)⟩)).isClosed

namespace ThickChart

variable {F : Set Bool} {f : ℝ × ℝ × ℝ → W.W} (C : ThickChart F f)

theorem injOn : InjOn f (C.dom ∩ within F) := fun x hx y hy h => by
  rw [← C.inv_apply x hx, h, C.inv_apply y hy]

theorem isOpen_image_of_subset {N : Set (ℝ × ℝ × ℝ)} (hN : IsOpen N) (h : N ⊆ C.dom) :
    IsOpen (f '' (N ∩ within F)) := by
  have : f '' (N ∩ within F) = f '' (C.dom ∩ within F) ∩ C.inv ⁻¹' N := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hyC : y ∈ C.dom ∩ within F := ⟨h hy.1, hy.2⟩
      exact ⟨⟨y, hyC, rfl⟩, by rw [mem_preimage, C.inv_apply y hyC]; exact hy.1⟩
    · rintro ⟨⟨y, hy, rfl⟩, hyN⟩
      rw [mem_preimage, C.inv_apply y hy] at hyN
      exact ⟨y, ⟨hyN, hy.2⟩, rfl⟩
  rw [this]
  exact C.continuousOn_inv.isOpen_inter_preimage C.isOpen_image hN

end ThickChart

namespace CutGraph

variable (Γ : CutGraph W)

/-- The port at which an arc is attached: the input at which it starts, or the output at which it
ends. -/
def foot (a : Γ.Arc) (e : Bool) : Γ.Arc :=
  cond e (Γ.perm a) a

theorem exists_foot_eq (i : Γ.Arc) (e : Bool) : ∃ a, Γ.foot a e = i := by
  cases e
  · exact ⟨i, rfl⟩
  · exact Γ.perm.surjective i

/-- At its foot an arc is the straight continuation of the coupon. -/
theorem arc_foot (a : Γ.Arc) (e : Bool) : ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1,
    ∀ t : ℝ, |t| < δ → Γ.arc a e (s, level (!e) + t, z) = Γ.coupon (Γ.foot a e).1
      (portPlace (Γ.size (Γ.foot a e).1) (Γ.foot a e).2 s, level e + 3 * t, z) := by
  cases e
  · obtain ⟨δ, hδ, h⟩ := Γ.arc_start a
    exact ⟨δ, hδ, fun s hs z hz t ht => by simpa [level, foot] using h s hs z hz t ht⟩
  · obtain ⟨δ, hδ, h⟩ := Γ.arc_end a
    exact ⟨δ, hδ, fun s hs z hz t ht => by simpa [level, foot] using h s hs z hz t ht⟩

/-- Where an arc meets a coupon, it has a foot. -/
theorem exists_foot_of_eq {a : Γ.Arc} {e : Bool} {c : Fin Γ.coupons} {p q : ℝ × ℝ × ℝ}
    (hp : p ∈ box) (hq : q ∈ box) (h : Γ.arc a e p = Γ.coupon c q) :
    ∃ e', Γ.arc a e' = Γ.arc a e ∧ p.2.1 = level (!e') ∧ (Γ.foot a e').1 = c := by
  have heq : ∀ e', (a ∈ Γ.cut → e = e') → Γ.arc a e' = Γ.arc a e := fun e' he => by
    by_cases ha : a ∈ Γ.cut
    · rw [he ha]
    · cases e <;> cases e' <;> simp [Γ.arc_eq a ha]
  rcases Γ.arc_coupon a e c p hp q hq h with ⟨h1, rfl, he⟩ | ⟨h0, rfl, he⟩
  · exact ⟨false, heq _ he, by simpa [level] using h1, rfl⟩
  · exact ⟨true, heq _ he, by simpa [level] using h0, rfl⟩

/-- **The body near a coupon**: the box and the rays above and below the ports. -/
theorem exists_body_eq_coupon (c : Fin Γ.coupons) (C : ThickChart ∅ (Γ.coupon c))
    {y₀ : ℝ × ℝ × ℝ} (hy₀ : y₀ ∈ box) :
    ∃ N, IsOpen N ∧ N ⊆ C.dom ∧ y₀ ∈ N ∧ ∀ y ∈ N, (Γ.coupon c y ∈ Γ.body ↔
      y ∈ box ∨ ∃ (i : Fin (Γ.size c)) (e : Bool), y ∈ portRay (Γ.size c) i e) ∧
      ∀ (i : Fin (Γ.size c)) (e : Bool), y ∈ portRay (Γ.size c) i e →
        y₀ ∈ portRay (Γ.size c) i e := by
  classical
  have hcont : ContinuousOn (Γ.coupon c) C.dom := by
    simpa [within_empty] using C.continuousOn
  have hinj : InjOn (Γ.coupon c) C.dom := by
    simpa [within_empty] using C.injOn
  -- a width of the stubs
  obtain ⟨δ, ⟨hδ0, hδ6, hdom⟩, hstubs⟩ : ∃ δ : ℝ, (0 < δ ∧ δ < 1 / 6 ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (-(3 * δ)) (1 + 3 * δ), ∀ z ∈ Icc (-1 : ℝ) 1,
        (x, u, z) ∈ C.dom) ∧
      ∀ a e i, Γ.foot a e = ⟨c, i⟩ →
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, ∀ t : ℝ, |t| < 2 * δ →
          Γ.arc a e (s, level (!e) + t, z) =
            Γ.coupon c (portPlace (Γ.size c) i s, level e + 3 * t, z) := by
    obtain ⟨r, hr, hsub⟩ := isCompact_box.exists_thickening_subset_open C.isOpen_dom C.box_subset
    have e1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ < 1 / 6 ∧ 3 * δ < r := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (show (0 : ℝ) < 1 / 6 by norm_num)), mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (show (0 : ℝ) < r / 3 by positivity))] with δ h1 h2 h3
      exact ⟨h1, h2, by linarith [mem_Iio.1 h3]⟩
    have e2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ a e i, Γ.foot a e = ⟨c, i⟩ →
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, ∀ t : ℝ, |t| < 2 * δ →
          Γ.arc a e (s, level (!e) + t, z) =
            Γ.coupon c (portPlace (Γ.size c) i s, level e + 3 * t, z) := by
      simp only [eventually_all]
      intro a e i hend
      obtain ⟨η, hη, H⟩ := Γ.arc_foot a e
      rw [hend] at H
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (show (0 : ℝ) < η / 2 by positivity))] with δ h1 s hs z hz t ht
      exact H s hs z hz t (by linarith [mem_Iio.1 h1])
    obtain ⟨δ, ⟨h1, h2, h3⟩, h4⟩ := (e1.and e2).exists
    refine ⟨δ, ⟨h1, h2, fun x hx u hu z hz => ?_⟩, h4⟩
    refine hsub (Metric.mem_thickening_iff.2 ⟨(x, max 0 (min 1 u), z),
      ⟨hx, ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, hz⟩, ?_⟩)
    rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, Real.dist_eq]
    refine max_lt hr (max_lt (abs_lt.2 ⟨?_, ?_⟩) hr) <;>
      rcases max_cases (0 : ℝ) (min 1 u) with h | h <;>
      rcases min_cases (1 : ℝ) u with h' | h' <;> linarith [hu.1, hu.2]
  -- the part of the body away from the point
  set R := (⋃ c', ⋃ _ : c' ≠ c, Γ.coupon c' '' box) ∪ ⋃ a, ⋃ e, Γ.arc a e '' {p | p ∈ box ∧
    ∀ e', Γ.arc a e' = Γ.arc a e → (Γ.foot a e').1 = c → δ ≤ |p.2.1 - level (!e')|}
  have hR : IsClosed R := by
    refine (isClosed_iUnion_of_finite fun c' => isClosed_iUnion_of_finite fun _ =>
      isClosed_image_of_isThick (Γ.isThick_coupon c') isCompact_box.isClosed subset_rfl).union
      (isClosed_iUnion_of_finite fun a => isClosed_iUnion_of_finite fun e =>
        isClosed_image_of_isThick (Γ.isThick_arc a e) ?_ fun p hp => hp.1)
    simp only [ofPred_and, ofPred_forall]
    exact isCompact_box.isClosed.inter (isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop))
  have hpR : Γ.coupon c y₀ ∉ R := by
    rintro (h | h) <;> simp only [mem_iUnion, mem_image] at h
    · obtain ⟨c', hne, y, hy, e⟩ := h
      exact (Γ.coupon_disjoint c' c hne).ne_of_mem (mem_image_of_mem _ hy)
        (mem_image_of_mem _ hy₀) e
    · obtain ⟨a, e, p, ⟨hp, h1⟩, h⟩ := h
      obtain ⟨e', he, hpe, hc⟩ := Γ.exists_foot_of_eq hp hy₀ h
      have := h1 e' he hc
      rw [hpe, sub_self, abs_zero] at this
      linarith
  refine ⟨C.dom ∩ Γ.coupon c ⁻¹' Rᶜ ∩ {y | |y.2.1 - y₀.2.1| < δ} ∩
    {y | ∀ (i : Fin (Γ.size c)) (up : Bool),
      y ∈ portRay (Γ.size c) i up → y₀ ∈ portRay (Γ.size c) i up}, ?_, fun y hy => hy.1.1.1,
    ⟨⟨⟨C.box_subset hy₀, hpR⟩, by simpa using hδ0⟩, fun _ _ h => h⟩, fun y hy => ⟨?_, hy.2⟩⟩
  · refine ((hcont.isOpen_inter_preimage C.isOpen_dom hR.isOpen_compl).inter
      (isOpen_lt (by fun_prop) continuous_const)).inter ?_
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun up => by
      by_cases h : y₀ ∈ portRay (Γ.size c) i up
      · simp [h]
      · simp only [h, imp_false]
        exact (isClosed_portRay (Γ.size c) i up).isOpen_compl
  obtain ⟨⟨⟨hyC, hyR⟩, hyδ⟩, hray⟩ := hy
  constructor
  · rintro (h | h) <;> simp only [mem_iUnion] at h
    · obtain ⟨c', y', hy', e⟩ := h
      obtain rfl : c' = c := by_contra fun hne =>
        hyR (Or.inl (mem_iUnion₂.2 ⟨c', hne, y', hy', e⟩))
      exact Or.inl (hinj (C.box_subset hy') hyC e ▸ hy')
    · obtain ⟨a, e, p, hp, h⟩ := h
      obtain ⟨e', he, rfl, hlt⟩ : ∃ e', Γ.arc a e' = Γ.arc a e ∧ (Γ.foot a e').1 = c ∧
          |p.2.1 - level (!e')| < δ := by
        by_contra hcon
        push Not at hcon
        exact hyR (Or.inr (mem_iUnion₂.2 ⟨a, e, p, ⟨hp, hcon⟩, h⟩))
      have key := hstubs a e' _ rfl p.1 hp.1 p.2.2 hp.2.2 (p.2.1 - level (!e')) (by linarith)
      rw [add_sub_cancel] at key
      have hy := hinj hyC (hdom _ (Ioo_subset_Icc_self (portPlace_mem_Ioo _ hp.1)) _ ?_ _ hp.2.2)
        (h.symm.trans (he ▸ key))
      · refine Or.inr ⟨(Γ.foot a e').2, e', hy ▸ ⟨(mem_port_iff _).2 ⟨_, hp.1, rfl⟩, ?_, hp.2.2⟩⟩
        have h1 := hp.2.1.1
        have h2 := hp.2.1.2
        cases e' <;> simp [level] <;> linarith
      · have := abs_lt.1 hlt
        cases e' <;> simp [level] at this ⊢ <;> constructor <;> linarith
  · rintro (h | ⟨i, e, hx, hu, hz⟩)
    · exact Or.inl (mem_iUnion.2 ⟨c, mem_image_of_mem _ h⟩)
    · obtain ⟨s, hs, hs'⟩ := (mem_port_iff i).1 hx
      obtain ⟨a, ha⟩ := Γ.exists_foot_eq ⟨c, i⟩ e
      have hd := abs_lt.1 (show |y.2.1 - y₀.2.1| < δ from hyδ)
      have h0 := hy₀.2.1.1
      have h1 := hy₀.2.1.2
      have key := hstubs a e i ha s hs y.2.2 hz ((y.2.1 - level e) / 3) ?_
      · rw [mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0), add_sub_cancel, hs'] at key
        refine Or.inr (mem_iUnion₂.2 ⟨a, e, (s, level (!e) + (y.2.1 - level e) / 3, y.2.2),
          ⟨hs, ?_, hz⟩, key⟩)
        cases e <;> simp [level] at hu ⊢ <;> constructor <;> linarith
      · rw [abs_lt]
        cases e <;> simp [level] at hu ⊢ <;> constructor <;> linarith

/-- **The complement of the interior of the body** has half-space charts at the points of
coupons. -/
theorem exists_halfSpaceChart_coupon (c : Fin Γ.coupons) {y₀ : ℝ × ℝ × ℝ} (hy₀ : y₀ ∈ box)
    (hi : Γ.coupon c y₀ ∈ (interior Γ.body)ᶜ) :
    ∃ Φ : OpenPartialHomeomorph ↥(interior Γ.body)ᶜ (EuclideanHalfSpace 3),
      (⟨Γ.coupon c y₀, hi⟩ : ↥(interior Γ.body)ᶜ) ∈ Φ.source ∧
        (Φ ⟨Γ.coupon c y₀, hi⟩).1 0 = 0 := by
  obtain ⟨C⟩ := nonempty_thickChart (Γ.isThick_coupon c)
  obtain ⟨N, hN, hNC, hyN, hbody⟩ := Γ.exists_body_eq_coupon c C hy₀
  -- near the point the rays are a slab above and below a port
  obtain ⟨T, hT, x, hx, hxT, hTN⟩ : ∃ T : Set (ℝ × ℝ × ℝ), Convex ℝ T ∧ ∃ x, x ∈ interior box ∧
      x ∈ interior T ∧ ∀ y ∈ N, (Γ.coupon c y ∈ Γ.body ↔ y ∈ box ∨ y ∈ T) := by
    by_cases hray : ∃ (i : Fin (Γ.size c)) (e : Bool), y₀ ∈ portRay (Γ.size c) i e
    · obtain ⟨i, e, hi⟩ := hray
      have hport := fun s (hs : s ∈ Icc (0 : ℝ) 1) => portPlace_mem_Ioo i hs
      refine ⟨Icc (portPlace (Γ.size c) i 0) (portPlace (Γ.size c) i 1) ×ˢ univ ×ˢ Icc (-1) 1,
        (convex_Icc _ _).prod (convex_univ.prod (convex_Icc _ _)),
        (portPlace (Γ.size c) i (1 / 2), 1 / 2, 0), ?_, ?_, fun y hy => ?_⟩
      · rw [box, interior_prod_eq, interior_prod_eq, interior_Icc, interior_Icc]
        exact ⟨hport _ (by norm_num), by norm_num, by norm_num⟩
      · rw [interior_prod_eq, interior_prod_eq, interior_Icc, interior_Icc, interior_univ]
        have hd : (0 : ℝ) < 4 * (Γ.size c : ℝ) - 1 := by
          have : (1 : ℝ) ≤ Γ.size c := by exact_mod_cast Γ.size_pos c
          linarith
        refine ⟨⟨?_, ?_⟩, trivial, by norm_num⟩ <;> unfold portPlace <;>
          exact div_lt_div_of_pos_right (by linarith) hd
      · refine (hbody y hy).1.trans (or_congr_right' fun hyb => ⟨?_, ?_⟩)
        · rintro ⟨i', e', h'⟩
          obtain ⟨s, hs, hs1⟩ := (mem_port_iff i).1 hi.1
          obtain ⟨s', hs', hs1'⟩ := (mem_port_iff i').1 ((hbody y hy).2 i' e' h').1
          obtain rfl := (portPlace_inj hs' hs (hs1'.trans hs1.symm)).1
          exact ⟨h'.1, trivial, h'.2.2⟩
        · rintro ⟨h1, -, h3⟩
          rcases le_or_gt y.2.1 0 with h0 | h0
          · exact ⟨i, false, h1, h0, h3⟩
          · refine ⟨i, true, h1, ?_, h3⟩
            by_contra h2
            exact hyb ⟨⟨(hport 0 (by simp)).1.le.trans h1.1, h1.2.trans (hport 1 (by simp)).2.le⟩,
              ⟨h0.le, (not_le.1 h2).le⟩, h3⟩
    · have hx : ((1 / 2, 1 / 2, 0) : ℝ × ℝ × ℝ) ∈ interior box := by
        rw [box, interior_prod_eq, interior_prod_eq, interior_Icc, interior_Icc]
        norm_num
      refine ⟨box, (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _)), _, hx, hx,
        fun y hy => (hbody y hy).1.trans (or_congr_right' fun hyb => ⟨?_, fun h => absurd h hyb⟩)⟩
      rintro ⟨i, e, h⟩
      exact absurd ⟨i, e, (hbody y hy).2 i e h⟩ hray
  have hsub : N ∩ within ∅ ⊆ C.dom ∩ within ∅ := inter_subset_inter_left _ hNC
  exact exists_halfSpaceChart_compl_interior (by simp) hN (C.continuousOn.mono hsub)
    (C.isOpen_image_of_subset hN hNC) (C.continuousOn_inv.mono (image_mono hsub))
    (fun y hy => C.inv_apply y (hsub hy)) (P := fun b : Bool => cond b box T) (κ := Empty)
    (Q := Empty.elim) (c := x)
    (Bool.forall_bool.2 ⟨hT, (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))⟩)
    (fun j => j.elim) (Bool.forall_bool.2 ⟨hxT, hx⟩) (fun j => j.elim)
    (fun y _ => by simp [within_empty]) (fun y hy => by simp [hTN y hy.1, or_comm])
    ⟨hyN, by simp [within_empty]⟩ (Or.inl (mem_iUnion.2 ⟨c, mem_image_of_mem _ hy₀⟩)) hi

end CutGraph

end FurtherTheorems.GraphHQFT

end
