/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Turn.Straight
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Graph

/-!
# Ribbon graphs as upright graphs

## Main definitions

* `FurtherTheorems.GraphHQFT.UprightGraph.ofRibbonGraph`: a ribbon graph with upright coupons as an
  upright graph, with the same arcs, coupons and points.
-/

open Set RibbonGraphB FurtherTheory.GraphHQFT
open scoped Manifold

noncomputable section

namespace FurtherTheorems.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box portPlace)

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W}

theorem IsUprightAt.length_eq {c : Fin Γ.coupons} (h : IsUprightAt Γ c) (top : Bool) :
    (Γ.legs c false).length = (Γ.legs c top).length := by
  cases top
  exacts [rfl, h.1.symm]

namespace UprightGraph

variable (h : ∀ c, IsUprightAt Γ c)

/-- The arc at a place on the bottom (`false`) or the top of a coupon. -/
def ribbonLeg (top : Bool) (a : (c : Fin Γ.coupons) × Fin (Γ.legs c false).length) : Fin Γ.arcs :=
  ((Γ.legs a.1 top).get (a.2.cast ((h a.1).length_eq top))).1

theorem get_ribbonLeg (top : Bool) (a : (c : Fin Γ.coupons) × Fin (Γ.legs c false).length) :
    (Γ.legs a.1 top).get (a.2.cast ((h a.1).length_eq top)) = (ribbonLeg h top a, !top) :=
  Prod.ext rfl ((h a.1).2.2 top _)

theorem mem_legs_iff {r : Fin Γ.arcs} {e top : Bool} {c : Fin Γ.coupons} :
    (r, e) ∈ Γ.legs c top ↔ e = !top ∧ ∃ i, ribbonLeg h top ⟨c, i⟩ = r := by
  refine ⟨fun hr => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := List.get_of_mem hr
    have he := (h c).2.2 top i
    rw [hi] at he
    exact ⟨he, i.cast ((h c).length_eq top).symm, congrArg Prod.fst hi⟩
  · rintro ⟨rfl, i, rfl⟩
    exact get_ribbonLeg h top ⟨c, i⟩ ▸ List.get_mem _ _

/-- A ribbon graph with upright coupons as an upright graph. -/
def ofRibbonGraph : UprightGraph W where
  Arc := Fin Γ.arcs
  Coupon := Fin Γ.coupons
  finite_arc := inferInstance
  finite_coupon := inferInstance
  size c := (Γ.legs c false).length
  size_pos c := (h c).2.1
  leg := ribbonLeg h
  injective_leg top := by
    rintro ⟨c, i⟩ ⟨c', j⟩ e
    obtain ⟨rfl, -, hij⟩ := Γ.leg_unique ((get_ribbonLeg h top ⟨c, i⟩).trans (Eq.trans (by rw [e])
      (get_ribbonLeg h top ⟨c', j⟩).symm))
    exact congrArg (Sigma.mk c) (Fin.ext hij)
  arc := Γ.arc
  coupon := Γ.coupon
  isThick_coupon := Γ.isThick_coupon
  isThick_arc r := by
    have := Γ.isThick_arc r
    rwa [show {e | ∀ c top, (r, e) ∉ Γ.legs c top} = {e | r ∉ range (ribbonLeg h !e)} from
      ext fun e => ?_] at this
    simp only [mem_ofPred_eq, mem_legs_iff h, mem_range, Sigma.exists, not_exists, not_and]
    refine ⟨fun H c i hr => H c (!e) (Bool.not_not e).symm i hr, fun H c top he i hr => ?_⟩
    subst he
    exact H c i (by rwa [Bool.not_not])
  arc_eq_coupon top a := by
    obtain ⟨δ, hδ, H⟩ := Γ.arc_eq_coupon a.1 top (a.2.cast ((h a.1).length_eq top))
    refine ⟨δ, hδ, fun s hs z hz t ht => ?_⟩
    have := H s hs z hz t ht
    rw [get_ribbonLeg h top a] at this
    rw [this, joint, if_neg (by simp), Fin.val_cast]
    exact congrArg (fun n => Γ.coupon a.1 (portPlace n a.2 s, level top + 3 * t, z))
      ((h a.1).length_eq top).symm
  coupon_disjoint := Γ.coupon_disjoint
  arc_disjoint := Γ.arc_disjoint
  arc_coupon r c p hp q hq H := by
    obtain ⟨e, top, hm, ht⟩ := Γ.arc_coupon r c p hp q hq H
    obtain ⟨rfl, i, hi⟩ := (mem_legs_iff h).1 hm
    exact ⟨top, i, hi, ht⟩

theorem support_ofRibbonGraph : (ofRibbonGraph h).support = Γ.support :=
  rfl

end UprightGraph

end FurtherTheorems.GraphHQFT

end
