import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.FamilyMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.ConstantDual
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Twist
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Derived

/-!
# Sheaves of maps to a twist

The sheaf of the maps from a complex to the twist of a complex by a unit is the twist of the sheaf
of maps.

## Main results

* `WebsterWilliamson.nonempty_sheafMaps_unitTwist_iso`
-/

open CategoryTheory DerivedCategory Limits MonoidalCategory Opposite
  StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] (u : Rˣ)

/-- A twist of a tensor product is a twist of the second factor. -/
def twistedTensorIso (P K : (Chart S F)ᵒᵖ ⥤ ModuleCat.{0} R) :
    P ⊗ unitTwistPresheaf u K ≅ (presheafTwist S F u).obj (P ⊗ K) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {_ Z} f ↦ ModuleCat.hom_ext
    (TensorProduct.ext' fun a b ↦ (TensorProduct.mk R (P.obj Z) (K.obj Z) (P.map f a)).map_smul
      ((u ^ f.unop.power : Rˣ) : R) (K.map f b))

/-- A functor that commutes with endofunctors, and maps to a value of the first one. -/
theorem map_comp_app_eq {A B : Type*} [Category* A] [Category* B] {T : A ⥤ B} {G : A ⥤ A}
    {G' : B ⥤ B} (s : G ⋙ T ⟶ T ⋙ G') {X X' Y Y' : A} {a : X ⟶ X'} {i : X ⟶ G.obj Y}
    {i' : X' ⟶ G.obj Y'} {b : Y ⟶ Y'} (h : a ≫ i' = i ≫ G.map b) :
    T.map a ≫ T.map i' ≫ s.app Y' = (T.map i ≫ s.app Y) ≫ G'.map (T.map b) := by
  have h₁ := s.naturality b
  dsimp at h₁
  rw [← T.map_comp_assoc, h, T.map_comp_assoc, h₁, Category.assoc]

/-- Twists commute with the restriction of a sheaf to a chart, extended by zero. -/
def twistRestrictionCommIso (X : Chart S F) :
    unitTwist S F u ⋙ (extendedRestriction (etaleTopology S F) R).obj X ≅
      (extendedRestriction (etaleTopology S F) R).obj X ⋙ unitTwist S F u :=
  NatIso.ofComponents (fun K ↦ (presheafToSheaf _ _).mapIso
      (twistedTensorIso u (yoneda.obj X ⋙ ModuleCat.free R) K.obj) ≪≫ (sheafifyTwistIso u).app _)
    fun φ ↦ map_comp_app_eq (sheafifyTwistIso u).hom
      (NatTrans.ext (funext fun _ ↦ ModuleCat.hom_ext (TensorProduct.ext' fun _ _ ↦ rfl)) :
        (yoneda.obj X ⋙ ModuleCat.free R) ◁ ((unitTwist S F u).map φ).hom ≫
            (twistedTensorIso u _ _).hom =
          (twistedTensorIso u _ _).hom ≫ (presheafTwist S F u).map (_ ◁ φ.hom))

theorem whiskerLeft_comp_twistRestrictionCommIso {X Y : Chart S F} (f : X ⟶ Y) :
    Functor.whiskerLeft (unitTwist S F u) ((extendedRestriction (etaleTopology S F) R).map f) ≫
        (twistRestrictionCommIso u Y).hom =
      (twistRestrictionCommIso u X).hom ≫
        Functor.whiskerRight ((extendedRestriction (etaleTopology S F) R).map f)
          (unitTwist S F u) :=
  NatTrans.ext (funext fun K ↦ map_comp_app_eq (sheafifyTwistIso u).hom
    (NatTrans.ext (funext fun _ ↦ ModuleCat.hom_ext (TensorProduct.ext' fun _ _ ↦ rfl)) :
      Functor.whiskerRight (yoneda.map f) (ModuleCat.free R) ▷ unitTwistPresheaf u K.obj ≫
          (twistedTensorIso u _ _).hom =
        (twistedTensorIso u _ _).hom ≫ (presheafTwist S F u).map (_ ▷ K.obj)))

/-- The sheaf of the maps to a twist of a complex. -/
theorem nonempty_sheafMaps_unitTwist_iso (L : DerivedCategory.Plus (WeilSheaf S F R)) :
    Nonempty ((sheafMaps _ R).obj ((unitTwist S F u).mapDerivedPlus.obj L) ≅
      (sheafMaps _ R).obj L ⋙ unitTwist S F u) := by
  have : (unitTwist S F u).IsEquivalence := (unitTwistEquivalence S F u).isEquivalence_functor
  let T := (unitTwist S F u).mapDerivedPlus
  let T' := (unitTwist S F u⁻¹).mapDerivedPlus
  let e₁ : T' ⋙ T ≅ 𝟭 _ := ((unitTwist S F u⁻¹).mapDerivedPlusComp (unitTwist S F u)).symm ≪≫
    NatIso.mapDerivedPlus (unitTwistEquivalence S F u).counitIso ≪≫ Functor.mapDerivedPlusId _
  let e₀ : (sheafMaps _ R).obj (T.obj L) ≅ (𝟭 _).op ⋙ (sheafMaps _ R).obj (T.obj L) := Iso.refl _
  let e₂ : T.op ⋙ (sheafMaps _ R).obj (T.obj L) ≅ (sheafMaps _ R).obj L :=
    mapsSheafIso (etaleTopology S F) (derivedFamilySquareIso (twistRestrictionCommIso u)
      (whiskerLeft_comp_twistRestrictionCommIso u)) (mapsToFullyFaithful R T L)
  obtain ⟨e₃⟩ := nonempty_unitTwist_sheafMaps_iso u⁻¹ L
  rw [inv_inv] at e₃
  exact ⟨e₀ ≪≫ Functor.isoWhiskerRight (NatIso.op e₁) _ ≪≫ Functor.isoWhiskerLeft T'.op e₂ ≪≫ e₃⟩

end WebsterWilliamson
