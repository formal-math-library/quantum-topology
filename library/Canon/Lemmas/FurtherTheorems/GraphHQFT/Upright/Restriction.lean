/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Union
import Canon.Lemmas.FurtherTheorems.GraphHQFT.ImageGraph
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Cut

/-!
# Upright graphs on some components

A manifold is carried onto some components of another one.  An upright graph there has a part on
these components, and the parts of a refinement refine it.

## Main definitions

* `FurtherTheorems.GraphHQFT.IsOntoComponents`: maps onto some components.
* `FurtherTheorems.GraphHQFT.UprightGraph.restrict`: the part of an upright graph on these components.
* `FurtherTheorems.GraphHQFT.UprightGraph.Restriction`: an upright graph is such a part.
* `FurtherTheorems.GraphHQFT.UprightGraph.Restriction.refinement`: the part of a refinement.
-/

open Set Function RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GraphHQFT

open FurtherTheory.GraphHQFT (IsThick)
open FurtherTheory.GraphHQFT.RibbonGraph (level_mem portPlace_mem)
open FieldTheoryResults.SurgeryHQFT (box portPlace)

theorem zero_mem_box : ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ box :=
  ⟨by norm_num, by norm_num, by norm_num⟩

variable {V W : HQFT.Cobordism.{0} 2}

/-- The map `i` carries the manifold `V` **onto some components** of `W`. -/
structure IsOntoComponents (i : V.W → W.W) : Prop where
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ i
  injective : Injective i
  isPreserving : V.orientation.IsPreserving W.orientation i

namespace IsOntoComponents

variable {i : V.W → W.W} (H : IsOntoComponents i)

include H

theorem isClopen_range : IsClopen (range i) :=
  ⟨(isCompact_range H.isLocalDiffeomorph.contMDiff.continuous).isClosed,
    H.isLocalDiffeomorph.isOpen_range⟩

/-- A box lies in these components if a point does. -/
theorem mapsTo_box {f : ℝ × ℝ × ℝ → W.W} (hf : ContinuousOn f box) {p : ℝ × ℝ × ℝ} (hp : p ∈ box)
    (h : f p ∈ range i) : MapsTo f box (range i) := by
  have hc : IsPreconnected (f '' box) := ((convex_Icc (0 : ℝ) 1).prod
    ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1))).isPreconnected.image _ hf
  exact mapsTo_iff_image_subset.2
    (hc.subset_isClopen H.isClopen_range ⟨_, mem_image_of_mem _ hp, h⟩)

/-- A thick box in these components comes from the manifold. -/
theorem isThick_invFun [Nonempty V.W] {F : Set Bool} {f : ℝ × ℝ × ℝ → W.W} (hf : IsThick W F f)
    (h : MapsTo f box (range i)) : IsThick V F (invFun i ∘ f) := by
  have hl : invFun i ∘ i = id := invFun_comp H.injective
  have hs : ∀ v, ContMDiffAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (invFun i) (i v) := fun v =>
    (H.isLocalDiffeomorph v).contMDiffAt_comp_iff.1 (hl ▸ contMDiffAt_id)
  have hd : ∀ v, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) i v := fun v =>
    (H.isLocalDiffeomorph v).contMDiffAt.mdifferentiableAt (by simp)
  refine isThick_comp hf H.isClopen_range.2 ?_ ?_ (fun w hw w' hw' e => ?_) ?_ h
  · rintro _ ⟨v, rfl⟩
    exact (hs v).contMDiffWithinAt
  · rintro _ ⟨v, rfl⟩
    exact .of_comp_right ((V.orientation.preservesAt_toOrientation_iff W.orientation v).2
      (H.isPreserving v)) (hl ▸ V.orientation.toOrientation.preservesAt_id v)
      ((hs v).mdifferentiableAt (by simp)) (hd v)
  · rw [← invFun_eq hw, ← invFun_eq hw', e]
  · rintro _ ⟨v, rfl⟩
    rw [leftInverse_invFun H.injective v]
    exact (Set.ext_iff.1 (H.isLocalDiffeomorph.preimage_boundary (by simp)) v).symm

end IsOntoComponents

namespace UprightGraph

section

variable (Γ : UprightGraph W) (i : V.W → W.W)

/-- The arcs on the components onto which `i` maps. -/
abbrev ArcIn : Type :=
  {r : Γ.Arc // MapsTo (Γ.arc r) box (range i)}

/-- The coupons on the components onto which `i` maps. -/
abbrev CouponIn : Type :=
  {c : Γ.Coupon // MapsTo (Γ.coupon c) box (range i)}

end

variable {i : V.W → W.W}

theorem nonempty_of_mapsTo {f : ℝ × ℝ × ℝ → W.W} (h : MapsTo f box (range i)) : Nonempty V.W :=
  ⟨(h zero_mem_box).choose⟩

/-- A box in these components, in the manifold that is mapped onto them. -/
def pullBox {f : ℝ × ℝ × ℝ → W.W} (h : MapsTo f box (range i)) : ℝ × ℝ × ℝ → V.W :=
  @invFun _ _ (nonempty_of_mapsTo h) i ∘ f

theorem map_pullBox {f : ℝ × ℝ × ℝ → W.W} (h : MapsTo f box (range i)) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ box) : i (pullBox h p) = f p :=
  have := nonempty_of_mapsTo h
  invFun_eq (h hp)

theorem disjoint_pullBox {f g : ℝ × ℝ × ℝ → W.W} (hf : MapsTo f box (range i))
    (hg : MapsTo g box (range i)) (h : Disjoint (f '' box) (g '' box)) :
    Disjoint (pullBox hf '' box) (pullBox hg '' box) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
  refine h.ne_of_mem (mem_image_of_mem _ hp) (mem_image_of_mem _ hq) ?_
  rw [← map_pullBox hf hp, ← e, map_pullBox hg hq]

variable (H : IsOntoComponents i)

include H

theorem mapsTo_arc_iff {Γ : UprightGraph W} (top : Bool) (a : Γ.Slot) :
    MapsTo (Γ.arc (Γ.leg top a)) box (range i) ↔ MapsTo (Γ.coupon a.1) box (range i) := by
  have h := Γ.arc_level top a (s := 1 / 2) (z := 0) (by norm_num) (by norm_num)
  have h₁ : ((1 / 2 : ℝ), level !top, (0 : ℝ)) ∈ box := ⟨by norm_num, level_mem _, by norm_num⟩
  have h₂ : (portPlace (Γ.size a.1) a.2 (1 / 2), level top, (0 : ℝ)) ∈ box :=
    ⟨portPlace_mem _ (by norm_num), level_mem _, by norm_num⟩
  exact ⟨fun hm => H.mapsTo_box (Γ.continuousOn_coupon _) h₂ (h ▸ hm h₁),
    fun hm => H.mapsTo_box (Γ.continuousOn_arc _) h₁ (h ▸ hm h₂)⟩

/-- **The part of an upright graph on some components.** -/
def restrict (Γ : UprightGraph W) : UprightGraph V where
  Arc := Γ.ArcIn i
  Coupon := Γ.CouponIn i
  finite_arc := inferInstance
  finite_coupon := inferInstance
  size c := Γ.size c.1
  size_pos c := Γ.size_pos c.1
  leg top a := ⟨Γ.leg top ⟨a.1.1, a.2⟩, (mapsTo_arc_iff H top ⟨a.1.1, a.2⟩).2 a.1.2⟩
  injective_leg top := by
    rintro ⟨⟨c, hc⟩, k⟩ ⟨⟨d, hd⟩, l⟩ h
    have h := Γ.injective_leg top (Subtype.ext_iff.1 h)
    obtain rfl : c = d := congrArg Sigma.fst h
    simpa using h
  arc r := pullBox r.2
  coupon c := pullBox c.2
  isThick_coupon c :=
    have := nonempty_of_mapsTo c.2
    H.isThick_invFun (Γ.isThick_coupon c.1) c.2
  isThick_arc r := by
    have := nonempty_of_mapsTo r.2
    refine (congrArg (IsThick V · _) (ext fun e => not_congr ⟨?_, ?_⟩)).mpr
      (H.isThick_invFun (Γ.isThick_arc r.1) r.2)
    · rintro ⟨a, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨a, ha⟩
      exact ⟨⟨⟨a.1, (mapsTo_arc_iff H _ a).1 (ha ▸ r.2)⟩, a.2⟩, Subtype.ext ha⟩
  arc_eq_coupon top a := by
    obtain ⟨δ, hδ, h⟩ := Γ.arc_eq_coupon top ⟨a.1.1, a.2⟩
    have := nonempty_of_mapsTo a.1.2
    exact ⟨δ, hδ, fun s hs z hz t ht => congrArg (invFun i) (h s hs z hz t ht)⟩
  coupon_disjoint c c' h :=
    disjoint_pullBox c.2 c'.2 (Γ.coupon_disjoint _ _ (Subtype.coe_injective.ne h))
  arc_disjoint r r' h :=
    disjoint_pullBox r.2 r'.2 (Γ.arc_disjoint _ _ (Subtype.coe_injective.ne h))
  arc_coupon r c p hp q hq e := by
    obtain ⟨top, k, h, ht⟩ := Γ.arc_coupon r.1 c.1 p hp q hq
      ((map_pullBox r.2 hp).symm.trans ((congrArg i e).trans (map_pullBox c.2 hq)))
    exact ⟨top, k, Subtype.ext h, ht⟩

/-- The part of an upright graph each of whose arcs meets a coupon. -/
theorem IsTied.restrict {Γ : UprightGraph W} (h : Γ.IsTied) : (Γ.restrict H).IsTied := fun r => by
  obtain ⟨top, a, ha⟩ := h r.1
  exact ⟨top, ⟨⟨a.1, (mapsTo_arc_iff H _ a).1 (ha ▸ r.2)⟩, a.2⟩, Subtype.ext ha⟩

omit H

/-- The upright graph `Γ` **is the part** of the upright graph `Υ` on the components onto which `i`
maps. -/
structure Restriction (Γ : UprightGraph V) (Υ : UprightGraph W) (i : V.W → W.W) where
  /-- The arc in the larger graph. -/
  arc : Γ.Arc → Υ.Arc
  /-- The coupon in the larger graph. -/
  coupon : Γ.Coupon → Υ.Coupon
  size_eq : ∀ c, Γ.size c = Υ.size (coupon c)
  leg_eq : ∀ top c k, Υ.leg top ⟨coupon c, k.cast (size_eq c)⟩ = arc (Γ.leg top ⟨c, k⟩)
  arc_eq : ∀ r, ∀ p ∈ box, i (Γ.arc r p) = Υ.arc (arc r) p
  coupon_eq : ∀ c, ∀ p ∈ box, i (Γ.coupon c p) = Υ.coupon (coupon c) p
  exists_arc : ∀ r, MapsTo (Υ.arc r) box (range i) → ∃ r', arc r' = r
  exists_coupon : ∀ c, MapsTo (Υ.coupon c) box (range i) → ∃ c', coupon c' = c

/-- The part on some components. -/
def restriction (Γ : UprightGraph W) : (Γ.restrict H).Restriction Γ i where
  arc := Subtype.val
  coupon := Subtype.val
  size_eq _ := rfl
  leg_eq _ _ _ := rfl
  arc_eq r _ hp := map_pullBox r.2 hp
  coupon_eq c _ hp := map_pullBox c.2 hp
  exists_arc r hr := ⟨⟨r, hr⟩, rfl⟩
  exists_coupon c hc := ⟨⟨c, hc⟩, rfl⟩

namespace Restriction

variable {Γ : UprightGraph V} {Υ : UprightGraph W} (A : Γ.Restriction Υ i)

include H A

theorem injective_arc : Injective A.arc := fun r r' h => by
  by_contra hr
  refine (Γ.arc_disjoint r r' hr).ne_of_mem (mem_image_of_mem _ zero_mem_box)
    (mem_image_of_mem _ zero_mem_box) (H.injective ?_)
  rw [A.arc_eq r _ zero_mem_box, A.arc_eq r' _ zero_mem_box, h]

theorem injective_coupon : Injective A.coupon := fun c c' h => by
  by_contra hc
  refine (Γ.coupon_disjoint c c' hc).ne_of_mem (mem_image_of_mem _ zero_mem_box)
    (mem_image_of_mem _ zero_mem_box) (H.injective ?_)
  rw [A.coupon_eq c _ zero_mem_box, A.coupon_eq c' _ zero_mem_box, h]

theorem mem_support_iff (v : V.W) : i v ∈ Υ.support ↔ v ∈ Γ.support := by
  have hb : (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}) ⊆ box :=
    prod_mono subset_rfl (prod_mono subset_rfl (by norm_num))
  have hb' : ({(1 / 2 : ℝ)} ×ˢ Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}) ⊆ box :=
    prod_mono (by norm_num) (prod_mono subset_rfl (by norm_num))
  simp only [support, mem_union, mem_iUnion, mem_image]
  refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨c, p, hp, h⟩
    obtain ⟨c, rfl⟩ := A.exists_coupon c
      (H.mapsTo_box (Υ.continuousOn_coupon c) (hb hp) ⟨v, h.symm⟩)
    exact ⟨c, p, hp, H.injective ((A.coupon_eq c p (hb hp)).trans h)⟩
  · rintro ⟨c, p, hp, rfl⟩
    exact ⟨A.coupon c, p, hp, (A.coupon_eq c p (hb hp)).symm⟩
  · rintro ⟨r, p, hp, h⟩
    obtain ⟨r, rfl⟩ := A.exists_arc r (H.mapsTo_box (Υ.continuousOn_arc r) (hb' hp) ⟨v, h.symm⟩)
    exact ⟨r, p, hp, H.injective ((A.arc_eq r p (hb' hp)).trans h)⟩
  · rintro ⟨r, p, hp, rfl⟩
    exact ⟨A.arc r, p, hp, (A.arc_eq r p (hb' hp)).symm⟩

variable {W' : HQFT.Cobordism.{0} 2} {Υ' : UprightGraph W'} {j : W.W → W'.W}
  (F : Υ'.Refinement Υ j) (H' : IsOntoComponents (j ∘ i))

theorem exists_arc_of_refinement (r : Υ'.ArcIn (j ∘ i)) : ∃ r', A.arc r' = F.arc r.1 := by
  obtain ⟨t, ht, h⟩ := F.arc_eq r.1 _ zero_mem_box
  obtain ⟨v, hv⟩ := r.2 zero_mem_box
  exact A.exists_arc _ (H.mapsTo_box (Υ.continuousOn_arc _) (p := (0, t, 0))
    ⟨zero_mem_box.1, ht, zero_mem_box.2.2⟩ ⟨v, F.injective (hv.trans h)⟩)

omit H in
theorem exists_coupon_of_refinement {c : Υ'.CouponIn (j ∘ i)} (hc : c.1 ∈ range F.coupon) :
    ∃ c', F.coupon (A.coupon c') = c.1 := by
  obtain ⟨d, hd⟩ := hc
  obtain ⟨c', rfl⟩ := A.exists_coupon d fun p hp => by
    obtain ⟨v, hv⟩ := c.2 hp
    rw [← hd, F.coupon_eq d hp] at hv
    exact ⟨v, F.injective hv⟩
  exact ⟨c', hd⟩

omit H in
theorem mapsTo_coupon_of_refinement (c : Γ.Coupon) :
    MapsTo (Υ'.coupon (F.coupon (A.coupon c))) box (range (j ∘ i)) := fun p hp => by
  rw [F.coupon_eq _ hp, comp_apply, ← A.coupon_eq c p hp]
  exact mem_range_self _

/-- **The part of a refinement** refines the part of the graph. -/
def refinement : (Υ'.restrict H').Refinement Γ id where
  continuous := continuous_id
  injective := injective_id
  mapsTo_boundary := mapsTo_id _
  mapsTo_support v hv := (mem_support_iff H' (restriction H' Υ') v).1
    (F.mapsTo_support ((A.mem_support_iff H v).2 hv))
  arc r := (A.exists_arc_of_refinement H F r).choose
  coupon c := ⟨F.coupon (A.coupon c), A.mapsTo_coupon_of_refinement F c⟩
  injective_coupon c c' h :=
    A.injective_coupon H (F.injective_coupon (Subtype.ext_iff.1 h))
  size_eq c := (F.size_eq _).trans (A.size_eq c).symm
  arc_leg top c k := A.injective_arc H <| by
    refine (A.exists_arc_of_refinement H F _).choose_spec.trans ((F.arc_leg top _ k).trans ?_)
    exact A.leg_eq top c (k.cast _)
  coupon_eq c p hp := H'.injective <| (map_pullBox (A.mapsTo_coupon_of_refinement F c) hp).trans
    ((F.coupon_eq _ hp).trans (congrArg j (A.coupon_eq c p hp).symm))
  arc_eq r q hq := by
    obtain ⟨t, ht, h⟩ := F.arc_eq r.1 q hq
    refine ⟨t, ht, H'.injective ((map_pullBox r.2 hq).trans (h.trans (congrArg j ?_)))⟩
    refine Eq.trans ?_ (A.arc_eq _ (q.1, t, q.2.2) ⟨hq.1, ht, hq.2.2⟩).symm
    rw [(A.exists_arc_of_refinement H F r).choose_spec]
  size_inserted c hc := F.size_inserted c.1 fun h => by
    obtain ⟨c', h⟩ := A.exists_coupon_of_refinement F h
    exact hc ⟨c', Subtype.ext h⟩
  arc_inserted c hc k k' := A.injective_arc H <| by
    refine (A.exists_arc_of_refinement H F _).choose_spec.trans (Eq.trans ?_
      (A.exists_arc_of_refinement H F _).choose_spec.symm)
    refine F.arc_inserted c.1 (fun h => ?_) k k'
    obtain ⟨c', h⟩ := A.exists_coupon_of_refinement F h
    exact hc ⟨c', Subtype.ext h⟩
  coupon_inserted c hc k s hs t ht z hz := by
    obtain ⟨t', ht', h⟩ := F.coupon_inserted c.1 (fun h => by
      obtain ⟨c', h⟩ := A.exists_coupon_of_refinement F h
      exact hc ⟨c', Subtype.ext h⟩) k s hs t ht z hz
    refine ⟨t', ht', H'.injective ((map_pullBox c.2
      (p := (portPlace 1 0 s, t, z)) ⟨portPlace_mem (0 : Fin 1) hs, ht, hz⟩).trans
        (h.trans (congrArg j ?_)))⟩
    exact (congrArg (fun r => Υ.arc r (s, t', z))
      (A.exists_arc_of_refinement H F ((Υ'.restrict H').leg false ⟨c, k⟩)).choose_spec).symm.trans
        (A.arc_eq _ (s, t', z) ⟨hs, ht', hz⟩).symm

theorem arc_refinement (r : (Υ'.restrict H').Arc) :
    A.arc ((A.refinement H F H').arc r) = F.arc r.1 :=
  (A.exists_arc_of_refinement H F r).choose_spec

end Restriction

end UprightGraph

end FurtherTheorems.GraphHQFT

end
