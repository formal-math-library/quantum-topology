import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.TateShift

/-!
# Tate twists of constant sheaves and inverse images

The isomorphism between the Tate twist of a constant sheaf, with a shift by two, and the next twist
of the constant sheaf is compatible with inverse images.

## Main results

* `FurtherNotions.WebsterWilliamson.MapsTwist`: a functor takes an isomorphism of twisted objects to
  another one.
* `FurtherNotions.WebsterWilliamson.map_tateShiftConstantIso`
-/

open CategoryTheory Limits DerivedCategory StatementNotions.WebsterWilliamson WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

/-- Let the functor `G` commute with endofunctors `V` and `V'`. It takes the isomorphism `t` to
`t'`, up to isomorphisms `i` and `i'` of the objects. -/
def MapsTwist {A B : Type*} [Category* A] [Category* B] {V : A ⥤ A} {V' : B ⥤ B} {G : A ⥤ B}
    (s : V ⋙ G ≅ G ⋙ V') {X X' : A} {Y Y' : B} (t : V.obj X ≅ X') (t' : V'.obj Y ≅ Y')
    (i : G.obj X ≅ Y) (i' : G.obj X' ≅ Y') : Prop :=
  G.map t.hom ≫ i'.hom = s.hom.app X ≫ V'.map i.hom ≫ t'.hom

section Exact

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasDerivedCategory A]
  [HasDerivedCategory B] {W : A ⥤ A} {U : A ⥤ B} {W' : B ⥤ B} [W.Additive] [PreservesFiniteLimits W]
  [PreservesFiniteColimits W] [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
  [W'.Additive] [PreservesFiniteLimits W'] [PreservesFiniteColimits W'] {P P' : A} {Q Q' : B}
  {s a s' : ℤ}

/-- An exact functor on an object that is shifted twice. -/
theorem map_shiftFunctorAdd'_inv_comp_shiftIso (h : s + a = s') (e : U.obj P ≅ Q) :
    U.mapDerivedPlus.map ((shiftFunctorAdd' _ s a s' h).inv.app ((Plus.singleFunctor A 0).obj P)) ≫
        (shiftIso U s' e).hom =
      (U.mapDerivedPlus.commShiftIso a).hom.app _ ≫ (shiftFunctor _ a).map (shiftIso U s e).hom ≫
        (shiftFunctorAdd' _ s a s' h).inv.app ((Plus.singleFunctor B 0).obj Q) := by
  let X := (Plus.singleFunctor A 0).obj P
  have h₁ := congr_app (congrArg Iso.hom (U.mapDerivedPlus.commShiftIso_add' h)) X
  have h₂ := (shiftFunctorAdd' (Plus B) s a s' h).inv.naturality ((singlePlusIso U).hom.app P)
  have h₃ := (shiftFunctorAdd' (Plus B) s a s' h).inv.naturality
    ((Plus.singleFunctor B 0).map e.hom)
  rw [Functor.CommShift.isoAdd'_hom_app] at h₁
  have key {K L M N N' V V' R R' : Plus B} {T : _ ⥤ Plus B} (i : L ≅ K) {f : L ⟶ N}
      {g : K ⟶ T.obj M} {p : M ⟶ V} {q : V ⟶ V'} {r : V' ⟶ R} {u : T.obj V ⟶ N} {v : N ⟶ N'}
      {w : N' ⟶ R'} {u' : T.obj V' ⟶ N'} {u'' : T.obj R ⟶ R'} (h₁ : f = i.hom ≫ g ≫ T.map p ≫ u)
      (h₂ : T.map q ≫ u' = u ≫ v) (h₃ : T.map r ≫ u'' = u' ≫ w) :
      i.inv ≫ (f ≫ v) ≫ w = g ≫ T.map ((p ≫ q) ≫ r) ≫ u'' := by
    simp [h₁, h₃, ← h₂, reassoc_of% h₂]
  exact key (U.mapDerivedPlus.mapIso ((shiftFunctorAdd' _ s a s' h).app X)) h₁ h₂ h₃

/-- An exact functor with a shift by two, on a shifted object. -/
def doubleShiftSingleIso (h : s + 2 = s') (c : W.obj P ≅ P') :
    (doubleShift W).obj (((Plus.singleFunctor A 0).obj P)⟦s⟧) ≅
      ((Plus.singleFunctor A 0).obj P')⟦s'⟧ :=
  (shiftFunctor _ (2 : ℤ)).mapIso (shiftIso W s c) ≪≫ (shiftFunctorAdd' _ s 2 s' h).symm.app _

variable (γ : W ⋙ U ≅ U ⋙ W') {c : W.obj P ≅ P'} {c' : W'.obj Q ≅ Q'} {e : U.obj P ≅ Q}
  {e' : U.obj P' ≅ Q'} (hγ : U.map c.hom ≫ e'.hom = γ.hom.app P ≫ W'.map e.hom ≫ c'.hom)

include hγ

/-- Exact functors that commute with functors, on a shifted object. -/
theorem map_shiftIso_comp_shiftIso (s : ℤ) :
    U.mapDerivedPlus.map (shiftIso W s c).hom ≫ (shiftIso U s e').hom =
      (Functor.mapDerivedPlusSquare _ _ _ _ γ).hom.app (((Plus.singleFunctor A 0).obj P)⟦s⟧) ≫
        W'.mapDerivedPlus.map (shiftIso U s e).hom ≫ (shiftIso W' s c').hom := by
  let e'' : (U ⋙ W').obj P ≅ Q' := W'.mapIso e ≪≫ c'
  have h₁ := derivedPlusCompIso_comp_shiftIso (c := γ) (e := c) (e' := e') (e'' := e'') hγ s
  have h₂ := derivedPlusCompIso_comp_shiftIso (c := Iso.refl (U ⋙ W')) (e := e) (e' := c')
    (e'' := e'') (Category.id_comp _).symm s
  rw [← h₁, ← h₂, ← mapDerivedPlusSquare_comp_app γ, Category.assoc]

/-- Exact functors that commute with functors with a shift by two, on a shifted object. -/
theorem mapsTwist_doubleShiftIso (h : s + 2 = s') :
    MapsTwist (doubleShiftIso γ) (doubleShiftSingleIso h c) (doubleShiftSingleIso h c')
      (shiftIso U s e) (shiftIso U s' e') := by
  have h₁ := map_shiftFunctorAdd'_inv_comp_shiftIso h e'
  have h₂ := congrArg (shiftFunctor (Plus B) (2 : ℤ)).map (map_shiftIso_comp_shiftIso γ hγ s)
  have h₃ := (U.mapDerivedPlus.commShiftIso (2 : ℤ)).hom.naturality (shiftIso W s c).hom
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp] at h₂
  have key {K L M N V R E Z Z' : Plus B} {f : K ⟶ L} {i : L ⟶ M} {σ : M ⟶ N} {com' : L ⟶ V}
      {σ₀ : V ⟶ R} {i' : R ⟶ N} {com : K ⟶ E} {f' : E ⟶ V} {q : E ⟶ Z} {w : Z ⟶ Z'} {y : Z' ⟶ R}
      (h₁ : i ≫ σ = com' ≫ σ₀ ≫ i') (h₃ : f ≫ com' = com ≫ f') (h₂ : f' ≫ σ₀ = q ≫ w ≫ y) :
      (f ≫ i) ≫ σ = (com ≫ q) ≫ w ≫ y ≫ i' := by
    rw [Category.assoc, Category.assoc, h₁, reassoc_of% h₃, reassoc_of% h₂]
  exact (congrArg (· ≫ _) (U.mapDerivedPlus.map_comp _ _)).trans (key h₁ h₃ h₂)

end Exact

open QuotientStack Charts

variable {k F : Type} [Field k] [Fintype k] [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]
  {S T : QuotientStack k} {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {b b' : ℤ} {φ : Map T S}
  (hφ : φ.IsSmooth)

/-- The Tate twist of the constant sheaf and its inverse image, behind a definition. -/
theorem mapsTwist_tateShiftPullIso (h : b + 1 = b') :
    MapsTwist (tateShiftPullIso F ℓ hφ) (tateShiftConstantIso F S ℓ h)
      (tateShiftConstantIso F T ℓ h) (twistIso (constantIso F hφ ℓ) b)
      (twistIso (constantIso F hφ ℓ) b') := by
  have h₁ : (inverseImage hφ ℤ_[ℓ]).map (_root_.WebsterWilliamson.constantTwist F ∅ h).hom ≫
        (constantIso F hφ ℓ b').hom =
      (unitTwistPullIso F ℓ hφ _).hom.app _ ≫ (unitTwist T F _).map (constantIso F hφ ℓ b).hom ≫
        (_root_.WebsterWilliamson.constantTwist F ∅ h).hom :=
    ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ ↦ rfl))
  exact mapsTwist_doubleShiftIso (A := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
    (B := Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) (unitTwistPullIso F ℓ hφ _) h₁ (by lia)

/-- The Tate twist of the constant sheaf and its inverse image. -/
theorem map_tateShiftConstantIso (h : b + 1 = b') :
    (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map (tateShiftConstantIso F S ℓ h).hom ≫
        (twistIso (constantIso F hφ ℓ) b').hom =
      (tateShiftPullIso F ℓ hφ).hom.app _ ≫ (tateShift F T ℓ).map
        (twistIso (constantIso F hφ ℓ) b).hom ≫ (tateShiftConstantIso F T ℓ h).hom :=
  mapsTwist_tateShiftPullIso @hφ h

end FurtherNotions.WebsterWilliamson
