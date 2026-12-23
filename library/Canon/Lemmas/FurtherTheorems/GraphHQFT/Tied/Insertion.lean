/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.Insertion
import Canon.Lemmas.FurtherTheory.GraphHQFT.Exterior.LoneCoupons

/-!
# Inserted coupons and coupons without arcs

A coupon that is inserted in an arc carries arcs, so it is also inserted in the graph without the
coupons that carry no arcs.

## Main definitions

* `FurtherTheory.GraphHQFT.RibbonGraph.Insertion.dropLone`: this insertion.
-/

open Set

noncomputable section

namespace FurtherTheory.GraphHQFT.RibbonGraph.Insertion

variable {W : HQFT.Cobordism.{0} 2} {Γ Γ' : RibbonGraph W} (J : Γ.Insertion Γ')

/-- The coupons that carry arcs correspond to each other, and the new one carries arcs. -/
theorem not_isLone_coupon (o : Option (Fin Γ.dropLone.coupons)) :
    ¬Γ'.IsLone (J.coupon (o.map fun c => (Γ.tied c : Fin Γ.coupons))) := by
  intro h
  cases o with
  | none => exact List.cons_ne_nil _ _ (J.legs_false.symm.trans (h false))
  | some c =>
    exact (Γ.tied c).2 fun top => (J.legs_eq _ top).trans
      (congrArg (List.map (Prod.map J.arc id)) (h top))

/-- The coupons of the reduced graph with the new coupon. -/
def tiedCoupon : Option (Fin Γ.dropLone.coupons) ≃ Fin Γ'.dropLone.coupons :=
  .ofBijective (fun o => Γ'.tied.symm ⟨_, J.not_isLone_coupon o⟩) <| by
    refine ⟨fun o o' h => ?_, fun c => ?_⟩
    · have h := J.coupon.injective (congrArg Subtype.val (Γ'.tied.symm.injective h))
      exact Option.map_injective (Subtype.val_injective.comp Γ.tied.injective) h
    · obtain ⟨o, ho⟩ := J.coupon.surjective (Γ'.tied c)
      cases o with
      | none => exact ⟨none, Γ'.tied.symm_apply_eq.2 (Subtype.ext ho)⟩
      | some d =>
        have hd : ¬Γ.IsLone d := fun hd => (Γ'.tied c).2 fun top => by
          have e := J.legs_eq d top
          rw [hd top, ho] at e
          exact List.map_eq_nil_iff.1 e.symm
        exact ⟨some (Γ.tied.symm ⟨d, hd⟩), Γ'.tied.symm_apply_eq.2 (Subtype.ext ((congrArg
          (fun e : {c // ¬Γ.IsLone c} => J.coupon (some e)) (Γ.tied.apply_symm_apply _)).trans ho))⟩

theorem tied_tiedCoupon (o : Option (Fin Γ.dropLone.coupons)) :
    (Γ'.tied (J.tiedCoupon o) : Fin Γ'.coupons) =
      J.coupon (o.map fun c => (Γ.tied c : Fin Γ.coupons)) :=
  congrArg Subtype.val (Γ'.tied.apply_symm_apply _)

/-- **The insertion in the graph without the coupons that carry no arcs.** -/
def dropLone : Γ.dropLone.Insertion Γ'.dropLone where
  arc := J.arc
  coupon := J.tiedCoupon
  below := J.below
  above := J.above
  arc_eq_of_ne := J.arc_eq_of_ne
  arc_eq := J.arc_eq
  coupon_eq c := by
    change EqOn (Γ'.coupon (Γ'.tied (J.tiedCoupon (some c)))) (Γ.coupon (Γ.tied c)) _
    rw [J.tied_tiedCoupon]
    exact J.coupon_eq _
  legs_eq c top := by
    change Γ.legs (Γ.tied c) top = (Γ'.legs (Γ'.tied (J.tiedCoupon (some c))) top).map _
    rw [J.tied_tiedCoupon]
    exact J.legs_eq _ top
  legs_false := by
    change Γ'.legs (Γ'.tied (J.tiedCoupon none)) false = _
    rw [J.tied_tiedCoupon]
    exact J.legs_false
  legs_true := by
    change Γ'.legs (Γ'.tied (J.tiedCoupon none)) true = _
    rw [J.tied_tiedCoupon]
    exact J.legs_true
  arc_above := J.arc_above
  inserted := by
    change ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, ∃ t' ∈ Icc (0 : ℝ) 1,
      Γ'.coupon (Γ'.tied (J.tiedCoupon none)) (1 / 2, t, z) = Γ.arc (J.arc J.below.1) (1 / 2, t', z)
    rw [J.tied_tiedCoupon]
    exact J.inserted
  arc_subset r := by
    change _ ⊆ _ ∪ Γ'.coupon (Γ'.tied (J.tiedCoupon none)) '' _
    rw [J.tied_tiedCoupon]
    exact J.arc_subset r

end FurtherTheory.GraphHQFT.RibbonGraph.Insertion

end
