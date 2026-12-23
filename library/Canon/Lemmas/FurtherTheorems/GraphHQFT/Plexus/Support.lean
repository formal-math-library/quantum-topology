/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Exterior.Body
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.Slide

/-!
# A ribbon graph near a coupon

In the coordinates of a coupon a ribbon graph is the unit square with lines above and below it.

## Main definitions

* `FurtherTheory.GraphHQFT.RibbonGraph.middles`: the arcs.
* `FurtherTheory.GraphHQFT.RibbonGraph.ports`: the places of the arcs at a coupon.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.exists_collar`: the graph near a coupon.
-/

open Set Filter Topology RibbonGraphB
open HQFTExterior (portRay mem_port_iff portPlace_inj portPlace_mem_Ioo)
open FieldTheoryResults.SurgeryHQFT (box portPlace)
open FurtherTheorems.GraphHQFT (ThickChart isCompact_box within_empty isClosed_image_of_isThick)
open FurtherTheorems.GraphHQFT.Slide

noncomputable section

namespace FurtherTheory.GraphHQFT.RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)

/-- The points of the arcs, without their thickening. -/
def middles : Set W.W :=
  ⋃ r, Γ.arc r '' ({1 / 2} ×ˢ Icc 0 1 ×ˢ {0})

/-- The places at which arcs are attached to a coupon. -/
def ports (c : Fin Γ.coupons) (l : Σ top, Fin (Γ.legs c top).length) : ℝ × Bool :=
  (portPlace (Γ.legs c l.1).length l.2 (1 / 2), l.1)

/-- The thickened coupon, with other brackets. -/
def coupon' (c : Fin Γ.coupons) (x : (ℝ × ℝ) × ℝ) : W.W :=
  Γ.coupon c (x.1.1, x.1.2, x.2)

theorem ports_mem (c : Fin Γ.coupons) (l) : (Γ.ports c l).1 ∈ Ioo (0 : ℝ) 1 :=
  portPlace_mem_Ioo l.2 (by norm_num)

/-- **The graph near a coupon**: other coupons are away, and the arcs are lines. -/
theorem exists_collar (c : Fin Γ.coupons) (C : ThickChart ∅ (Γ.coupon c)) :
    ∃ ε ∈ Ioc (0 : ℝ) 1, ∀ x ∈ collar ε, (x.1.1, x.1.2, x.2) ∈ C.dom ∧
      (∀ c' ≠ c, Γ.coupon' c x ∉ Γ.coupon c' '' box) ∧
        (Γ.coupon' c x ∈ Γ.middles ↔ x ∈ lines (Γ.ports c) ×ˢ {0}) := by
  classical
  have hcont : ContinuousOn (Γ.coupon c) C.dom := by
    simpa [within_empty] using C.continuousOn
  have hinj : InjOn (Γ.coupon c) C.dom := by
    simpa [within_empty] using C.injOn
  obtain ⟨r₀, hr₀, hsub₀⟩ := isCompact_box.exists_thickening_subset_open C.isOpen_dom C.box_subset
  -- a width of the stubs
  obtain ⟨δ, ⟨hδ, hδr⟩, hstubs⟩ : ∃ δ : ℝ, (0 < δ ∧ 3 * δ < r₀) ∧
      ∀ top (i : Fin (Γ.legs c top).length), ∀ p ∈ box,
        |p.2.1 - level ((Γ.legs c top).get i).2| < 2 * δ → Γ.arc ((Γ.legs c top).get i).1 p =
          Γ.coupon c (joint (Γ.legs c top).length i ((Γ.legs c top).get i).2 top p.1
            (p.2.1 - level ((Γ.legs c top).get i).2) p.2.2) := by
    have e1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ 3 * δ < r₀ := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (show (0 : ℝ) < r₀ / 3 by positivity))] with δ h1 h3
      exact ⟨h1, by linarith [mem_Iio.1 h3]⟩
    have e2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ top (i : Fin (Γ.legs c top).length), ∀ p ∈ box,
        |p.2.1 - level ((Γ.legs c top).get i).2| < 2 * δ → Γ.arc ((Γ.legs c top).get i).1 p =
          Γ.coupon c (joint (Γ.legs c top).length i ((Γ.legs c top).get i).2 top p.1
            (p.2.1 - level ((Γ.legs c top).get i).2) p.2.2) := by
      refine eventually_all.2 fun top => eventually_all.2 fun i => ?_
      obtain ⟨η, hη, H⟩ := Γ.arc_eq_coupon c top i
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (show (0 : ℝ) < η / 2 by positivity))] with δ h1 p hp ht
      have := H p.1 hp.1 p.2.2 hp.2.2 (p.2.1 - level ((Γ.legs c top).get i).2)
        (by linarith [mem_Iio.1 h1])
      rwa [add_sub_cancel] at this
    exact (e1.and e2).exists
  -- the other pieces
  set R := (⋃ c', ⋃ _ : c' ≠ c, Γ.coupon c' '' box) ∪ ⋃ r, Γ.arc r '' {p | p ∈ box ∧
    ∀ top (i : Fin (Γ.legs c top).length), ((Γ.legs c top).get i).1 = r →
      δ ≤ |p.2.1 - level ((Γ.legs c top).get i).2|}
  have hR : IsClosed R := by
    refine (isClosed_iUnion_of_finite fun c' => isClosed_iUnion_of_finite fun _ =>
      isClosed_image_of_isThick (Γ.isThick_coupon c') isCompact_box.isClosed subset_rfl).union
      (isClosed_iUnion_of_finite fun r =>
        isClosed_image_of_isThick (Γ.isThick_arc r) ?_ fun p hp => hp.1)
    simp only [ofPred_and, ofPred_forall]
    exact isCompact_box.isClosed.inter (isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop))
  have hbox : box ⊆ C.dom ∩ Γ.coupon c ⁻¹' Rᶜ := by
    refine fun y hy => ⟨C.box_subset hy, ?_⟩
    rintro (h | h) <;> simp only [mem_iUnion, mem_image] at h
    · obtain ⟨c', hne, y', hy', e⟩ := h
      exact (Γ.coupon_disjoint c' c hne).ne_of_mem (mem_image_of_mem _ hy')
        (mem_image_of_mem _ hy) e
    · obtain ⟨r, p, ⟨hp, h1⟩, h⟩ := h
      obtain ⟨e, top, hm, hpe⟩ := Γ.arc_coupon r c p hp y hy h
      obtain ⟨i, hi⟩ := List.get_of_mem hm
      have := h1 top i (by rw [hi])
      rw [hi, hpe, sub_self, abs_zero] at this
      linarith
  obtain ⟨r₁, hr₁, hsub₁⟩ := isCompact_box.exists_thickening_subset_open
    (hcont.isOpen_inter_preimage C.isOpen_dom hR.isOpen_compl) hbox
  have near : ∀ {r : ℝ} {y : ℝ × ℝ × ℝ}, |y.1 - 1 / 2| < 1 / 2 + r → |y.2.1 - 1 / 2| < 1 / 2 + r →
      y.2.2 ∈ Icc (-1 : ℝ) 1 → 0 < r → y ∈ Metric.thickening r box := by
    intro r y h₁ h₂ h₃ hr
    have clamp : ∀ {u : ℝ}, |u - 1 / 2| < 1 / 2 + r → dist u (max 0 (min 1 u)) < r := by
      intro u h
      rw [Real.dist_eq, abs_lt]
      rw [abs_lt] at h
      constructor <;> rcases max_cases (0 : ℝ) (min 1 u) with h | h <;>
        rcases min_cases (1 : ℝ) u with h' | h' <;> linarith
    have hI : ∀ u : ℝ, max 0 (min 1 u) ∈ Icc (0 : ℝ) 1 := fun u =>
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    refine Metric.mem_thickening_iff.2 ⟨(_, _, y.2.2), ⟨hI y.1, hI y.2.1, h₃⟩, ?_⟩
    rw [Prod.dist_eq, Prod.dist_eq, dist_self]
    exact max_lt (clamp h₁) (max_lt (clamp h₂) hr)
  refine ⟨min 1 (min r₁ δ), ⟨by positivity, min_le_left _ _⟩, fun x hx => ?_⟩
  obtain ⟨⟨q, u⟩, z⟩ := x
  obtain ⟨h, hz⟩ := hx
  obtain ⟨h₁, h₂⟩ := size_le_iff.1 h
  have hr : min 1 (min r₁ δ) ≤ r₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ' : min 1 (min r₁ δ) ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨hyC, hyR⟩ := hsub₁ (near (r := r₁) (y := (q, u, z)) (h₁.trans_lt (by linarith))
    (h₂.trans_lt (by linarith)) (abs_le.1 hz) hr₁)
  refine ⟨hyC, fun c' hc h => hyR (Or.inl (mem_iUnion₂.2 ⟨c', hc, h⟩)), ?_⟩
  constructor
  · intro h
    obtain ⟨r, ⟨s, t, w⟩, ⟨hs : s = 1 / 2, ht, hw : w = 0⟩, h⟩ := mem_iUnion.1 h
    subst hs hw
    have hp : ((1 / 2 : ℝ), t, (0 : ℝ)) ∈ box := ⟨by norm_num, ht, by norm_num⟩
    obtain ⟨top, i, rfl, hlt⟩ : ∃ top, ∃ i : Fin (Γ.legs c top).length,
        ((Γ.legs c top).get i).1 = r ∧ |t - level ((Γ.legs c top).get i).2| < δ := by
      by_contra hcon
      push Not at hcon
      exact hyR (Or.inr (mem_iUnion.2 ⟨r, _, ⟨hp, hcon⟩, h⟩))
    have hr := joint_mem_portRay i ((Γ.legs c top).get i).2 top hp
    have hlt' := (abs_joint_sub (Γ.legs c top).length i ((Γ.legs c top).get i).2 top (1 / 2)
      (t - level ((Γ.legs c top).get i).2) 0).trans_lt (mul_lt_mul_of_pos_left hlt three_pos)
    have hx : (joint (Γ.legs c top).length i ((Γ.legs c top).get i).2 top (1 / 2)
        (t - level ((Γ.legs c top).get i).2) 0).1 = portPlace (Γ.legs c top).length i (1 / 2) := by
      unfold joint
      split_ifs <;> norm_num
    have hy := hinj hyC (hsub₀ (near (r := r₀) ?_ ?_ hr.2.2 hr₀))
      (h.symm.trans (hstubs top i _ hp (by linarith)))
    · dsimp only at hy hr
      rw [← hy] at hx hr
      refine ⟨⟨⟨top, i⟩, hx, ?_⟩, ?_⟩
      · have := hr.2.1
        change if top then 1 ≤ u else u ≤ 0
        cases top <;> simpa using this
      · rw [Prod.ext_iff, Prod.ext_iff] at hy
        refine hy.2.2.trans ?_
        unfold joint
        split_ifs <;> rfl
    · have := portPlace_mem_Ioo i (s := 1 / 2) (by norm_num)
      refine abs_lt.2 ?_
      dsimp only
      rw [hx]
      constructor <;> linarith [this.1, this.2]
    · have := mem_Icc_of_level hlt'
      exact abs_lt.2 ⟨by linarith [this.1], by linarith [this.2]⟩
  · rintro ⟨⟨⟨top, i⟩, h, h'⟩, rfl : z = 0⟩
    change if top then 1 ≤ u else u ≤ 0 at h'
    have hy : (q, u, (0 : ℝ)) ∈ portRay (Γ.legs c top).length i top := by
      refine ⟨(mem_port_iff i).2 ⟨1 / 2, by norm_num, h.symm⟩, ?_, by norm_num⟩
      cases top <;> simpa using h'
    have hu : |u - level top| ≤ min 1 (min r₁ δ) / 2 := by
      rw [abs_le] at h₂ ⊢
      cases top <;> simp [level] at h' h₂ ⊢ <;> constructor <;> linarith
    have h1 : min 1 (min r₁ δ) ≤ 1 := min_le_left _ _
    obtain ⟨p, hp, hpy, hj⟩ := exists_joint_eq i ((Γ.legs c top).get i).2 top hy (by
      dsimp only
      linarith)
    have he := hstubs top i p hp (by
      dsimp only at hpy
      linarith)
    rw [hj] at he
    obtain ⟨s, t, w⟩ := p
    obtain ⟨rfl, rfl⟩ : s = 1 / 2 ∧ w = 0 := by
      rw [joint] at hj
      split_ifs at hj
      · refine ⟨?_, congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hj⟩
        have := portPlace_inj (i := i) (j := i) ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩
          (by norm_num) ((congrArg Prod.fst hj).trans h)
        linarith [this.2]
      · refine ⟨?_, congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hj⟩
        exact (portPlace_inj (i := i) (j := i) hp.1 (by norm_num)
          ((congrArg Prod.fst hj).trans h)).2
    exact mem_iUnion.2 ⟨_, (1 / 2, t, 0), ⟨rfl, hp.2.1, rfl⟩, he⟩

end FurtherTheory.GraphHQFT.RibbonGraph
