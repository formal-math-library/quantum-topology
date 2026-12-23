/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Tied.Graph

/-!
# Coloured `G`-graphs without coupons that carry no arcs

Without the coupons that carry no arcs a coloured `G`-graph is a coloured `G`-graph, for a target
`K(G, 1)`: the tracks off the reduced graph are those off the graph.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredXGraph.tied`: the reduced coloured graph.
-/

open Set CategoryTheory MonoidalCategory TensorCat

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open GGraph

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {T : PointedEilenbergMacLaneOne G X x} {k : Type w} [Field k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C}

namespace Precolouring

variable {P : GGraph X x} (u : Precolouring S T.fundamentalGroupEquiv P)

/-- The precolouring of the reduced graph: a track has the colour of the track off the graph. -/
def tied : Precolouring S T.fundamentalGroupEquiv (P.tied T) where
  colour γ := u.colour (liftTrack γ)
  colour_mem γ := degree_liftTrack γ ▸ u.colour_mem (liftTrack γ)
  iso β γ γ' hγ a ha := u.iso (liftDetour β) (liftTrack γ) (liftTrack γ')
    ((liftDetour_trans_track β γ).trans (congrArg _ hγ)) a ((elem_liftDetour β).trans ha)
  iso_refl {p _} γ hγ ha := by
    have key : ∀ (β : P.Detour (old p) (old p)) (_ : β = .refl _) (hγ) (ha),
        u.iso β (liftTrack γ) (liftTrack γ) hγ 1 ha = (S.action.unitIso.app _).symm := by
      rintro _ rfl hγ ha
      exact u.iso_refl _ _ _
    exact key _ (liftDetour_refl p) _ _
  iso_trans β δ γ γ' γ'' a b hβ hδ hβδ ha hb hab :=
    u.iso_trans' (liftDetour β) (liftDetour δ) _ (liftDetour_trans β δ).symm _ _ _ a b _ _ _ _ _ _

variable [RightRigidCategory C] {p q : (P.tied T).Point} {c : Fin (P.tied T).graph.coupons}

/-- The object of a place on a base of a coupon. -/
theorem signed_tied (γ : (P.tied T).Track p (.inr c)) (top : Bool)
    (i : Fin ((P.tied T).graph.legs c top).length) :
    signed ((((P.tied T).graph.legs c top).get i).2 != top) (u.tied.colour (leg γ top i)) =
      signed (((P.graph.legs (P.graph.tied c) top).get i).2 != top)
        (u.colour (leg (liftCoupon γ) top i)) :=
  congrArg (signed _) (congrArg u.colour (leg_liftCoupon γ top i))

/-- The object of a base of a coupon. -/
theorem base_tied (γ : (P.tied T).Track p (.inr c)) (top : Bool) :
    u.tied.base γ top = u.base (liftCoupon γ) top :=
  tensorObj_congr rfl (u.signed_tied γ top)

/-- The isomorphism of a detour for a base of a coupon. -/
theorem baseIso_tied (β : (P.tied T).Detour p q) (γ : (P.tied T).Track q (.inr c))
    (γ' : (P.tied T).Track p (.inr c)) (hγ : β.trans γ = γ') (a : G) (ha : elem _ β = a)
    (top : Bool) (hγ' ha') :
    (u.tied.baseIso β γ γ' hγ a ha top).hom ≫ (S.action.F a).map (eqToHom (u.base_tied γ top)) =
      eqToHom (u.base_tied γ' top) ≫
        (u.baseIso (liftDetour β) (liftCoupon γ) (liftCoupon γ') hγ' a ha' top).hom :=
  tensorIso_congr _ rfl (u.signed_tied γ' top) (u.signed_tied γ top) fun i =>
    u.signedIso_congr _ a ha' rfl (heq_of_eq (leg_liftCoupon γ top i))
      (heq_of_eq (leg_liftCoupon γ' top i)) rfl _ _

end Precolouring

variable [RightRigidCategory C]

/-- The colouring of the reduced graph: a track has the colour of the track off the graph. -/
def Colouring.tied {P : GGraph X x} (v : Colouring S T.fundamentalGroupEquiv P) :
    Colouring S T.fundamentalGroupEquiv (P.tied T) where
  toPrecolouring := v.toPrecolouring.tied
  hom γ := eqToHom (v.base_tied γ false) ≫ v.hom (liftCoupon γ) ≫
    eqToHom (v.base_tied γ true).symm
  hom_natural β γ γ' hγ a ha :=
    have hγ' := (liftDetour_trans_coupon β γ).trans (congrArg _ hγ)
    have ha' := (elem_liftDetour β).trans ha
    comp_eq_comp_of_eqToHom (v.base_tied γ false) (v.base_tied γ true) (v.base_tied γ' false)
      (v.base_tied γ' true) (v.baseIso_tied β γ γ' hγ a ha false hγ' ha')
      (v.baseIso_tied β γ γ' hγ a ha true hγ' ha') (v.hom_natural (liftDetour β) _ _ hγ' a ha')

/-- **The coloured `G`-graph without the coupons that carry no arcs.** -/
def ColouredXGraph.tied (P : ColouredXGraph S T.fundamentalGroupEquiv) :
    ColouredXGraph S T.fundamentalGroupEquiv :=
  ⟨P.toXGraph.tied T, P.colouring.tied⟩

end FurtherTheory.GraphHQFT
