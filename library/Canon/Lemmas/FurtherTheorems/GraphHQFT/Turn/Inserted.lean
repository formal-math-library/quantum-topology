/-
Coupons that carry isomorphisms, turned by half a turn.
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Turn.Colouring

/-!
# Turned coupons that carry isomorphisms of the colours

The coupons that are inserted where two graphs are glued, or where an arc is cut, carry isomorphisms
between the colours of the arcs on both bases.  The turned coupons carry the inverses.

## Main definitions

* `FurtherTheorems.GraphHQFT.turnIso`: the isomorphisms that a turned coupon carries.

## Main results

* `FurtherTheorems.GraphHQFT.hom_turnColouring`: the morphism of such a coupon after the turns.
-/

open Set RibbonGraphB FurtherTheory.GraphHQFT CategoryTheory MonoidalCategory TensorCat

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

section Hom

variable {C : Type u} [Category.{v} C] {n : Bool → ℕ} {ε : ∀ b, Fin (n b) → Bool}
  {X : ∀ b, Fin (n b) → C}

/-- The isomorphisms between the colours on the bases of a coupon, inverted if it is turned. -/
def turnIso (h : n false = n true) (f : ∀ i, X false i ≅ X true (i.cast h)) :
    ∀ (b : Bool) (h' : n (b ^^ false) = n (b ^^ true)) (i : Fin (n (b ^^ false))),
      X (b ^^ false) i ≅ X (b ^^ true) (i.cast h')
  | false, _ => f
  | true, h' => fun i => (f (i.cast h')).symm

variable [MonoidalCategory C] [RightRigidCategory C]

/-- A coupon that carries isomorphisms of the colours still does so when it is turned. -/
theorem turnHom_signedTensorIso (h : n false = n true)
    (hε : ∀ i, (ε false i != false) = (ε true (i.cast h) != true))
    (f : ∀ i, X false i ≅ X true (i.cast h)) :
    ∀ (b : Bool) (hb : b = true → ∀ t, n t = 1 ∧ ∀ i, ε t i = t)
      (h' : n (b ^^ false) = n (b ^^ true))
      (hε' : ∀ i, (ε (b ^^ false) i != false) = (ε (b ^^ true) (i.cast h') != true)),
      turnHom (signedTensorIso (𝟭 C) h hε f).hom b hb =
        (signedTensorIso (𝟭 C) h' hε' (turnIso h f b h')).hom
  | false, _, _, _ => rfl
  | true, hb, _, hε' => turnHom_iso h hε f hb hε'

end Hom

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {P : MappedGraph X x} {T : Fin P.graph.coupons → Bool}

/-- The turned coupon carries isomorphisms of the colours if the coupon does. -/
theorem hom_turnColouring (u : Colouring S φ P.toGGraph)
    (hs : ∀ c, T c = true → ∀ t, (P.graph.legs c t).length = 1 ∧ ∀ i, legEnd P.graph c t i = t)
    {p : (turnMapped P T fun c hc t => (hs c hc t).1).Point} {c : Fin P.graph.coupons}
    (γ : (turnMapped P T fun c hc t => (hs c hc t).1).Track p (.inr c))
    (h : (P.graph.legs c false).length = (P.graph.legs c true).length)
    (hε : ∀ i, (legEnd P.graph c false i != false) = (legEnd P.graph c true (i.cast h) != true))
    (f : ∀ i, u.colour (GGraph.leg (backCoupon γ) false i) ≅
      u.colour (GGraph.leg (backCoupon γ) true (i.cast h)))
    (hu : u.hom (backCoupon γ) = (signedTensorIso (𝟭 C) h hε f).hom)
    (h' : (P.graph.legs c (T c ^^ false)).length = (P.graph.legs c (T c ^^ true)).length)
    (hε' : ∀ i, (legEnd P.graph c (T c ^^ false) i != false) =
      (legEnd P.graph c (T c ^^ true) (i.cast h') != true)) :
    (turnColouring u hs).hom γ = (signedTensorIso (𝟭 C) h' hε'
      (Y := fun i => u.colour (backTrack (GGraph.leg γ false i)))
      (X := fun i => u.colour (backTrack (GGraph.leg γ true i))) fun i =>
        eqToIso (congrArg u.colour (backTrack_leg γ false i)) ≪≫
          turnIso (X := legColour u.toPrecolouring (backCoupon γ)) h f (T c) h' i ≪≫
            eqToIso (congrArg u.colour (backTrack_leg γ true (i.cast h'))).symm).hom := by
  have aux {A B D E : C} (a : A ≅ B) (b : B ≅ D) (h : D = E) :
      (a ≪≫ b ≪≫ eqToIso h).hom ≫ eqToHom h.symm = a.hom ≫ b.hom := by simp
  have key := signedTensorIso_eqToHom (𝟭 C) h'
    (Y := fun i => u.colour (backTrack (GGraph.leg γ false i)))
    (X := fun i => u.colour (backTrack (GGraph.leg γ true i)))
    (ε' := fun i => legEnd P.graph c (T c ^^ false) i != false)
    (ε := fun i => legEnd P.graph c (T c ^^ true) i != true) hε'
    (fun i => congrArg u.colour (backTrack_leg γ false i))
    (fun i => congrArg u.colour (backTrack_leg γ true i))
    (f' := turnIso (X := legColour u.toPrecolouring (backCoupon γ)) h f (T c) h')
    (f := fun i => eqToIso (congrArg u.colour (backTrack_leg γ false i)) ≪≫
        turnIso (X := legColour u.toPrecolouring (backCoupon γ)) h f (T c) h' i ≪≫
          eqToIso (congrArg u.colour (backTrack_leg γ true (i.cast h'))).symm) fun i => aux _ _ _
  refine Eq.trans ?_ (((Iso.eq_comp_inv
    (eqToIso (base_turn u.toPrecolouring γ true))).2 key).trans (Category.assoc _ _ _)).symm
  refine congrArg (fun t => eqToHom (base_turn u.toPrecolouring γ false) ≫ t ≫
    eqToHom (base_turn u.toPrecolouring γ true).symm) ?_
  rw [hu]
  exact turnHom_signedTensorIso (X := legColour u.toPrecolouring (backCoupon γ)) h hε f (T c) (hs c)
    h' hε'

end FurtherTheorems.GraphHQFT
