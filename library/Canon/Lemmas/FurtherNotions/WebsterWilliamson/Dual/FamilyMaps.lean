import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.FamilyComp

/-!
# Functors and the sheaves of maps

Let `F X` and `F' X` be functors that depend on an object `X` of a site. A linear functor `G` that
commutes with them takes the maps from the objects `F' X K` to `L` to maps from the objects
`F X (G K)` to `G L`. On complexes, this applies to an exact functor that commutes with exact
functors.

## Main definitions

* `WebsterWilliamson.derivedFamilySquareIso`: exact functors on complexes.
* `WebsterWilliamson.mapsPresheafMap`: the map of the presheaves of maps.
-/

open CategoryTheory DerivedCategory Limits Opposite StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

section

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B]
  [Abelian C] [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] {F F' : A ⥤ B}
  {G : B ⥤ C} [F.Additive] [F'.Additive] [G.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

theorem mapDerivedPlusComp_inv_whiskerRight [PreservesFiniteLimits (F ⋙ G)]
    [PreservesFiniteColimits (F ⋙ G)] [PreservesFiniteLimits (F' ⋙ G)]
    [PreservesFiniteColimits (F' ⋙ G)] (α : F ⟶ F') :
    (F.mapDerivedPlusComp G).inv ≫ NatTrans.mapDerivedPlus (Functor.whiskerRight α G) =
      Functor.whiskerRight (NatTrans.mapDerivedPlus α) G.mapDerivedPlus ≫
        (F'.mapDerivedPlusComp G).inv :=
  Localization.natTrans_ext Plus.Qh (HomotopyCategory.Plus.quasiIso A) fun K ↦ by
    have h₁ := mapDerivedPlusComp_app_Qh F G K
    have h₂ := mapDerivedPlusComp_app_Qh F' G K
    have h₃ := mapDerivedPlus_app_Qh (Functor.whiskerRight α G) K
    have h₄ := congrArg G.mapDerivedPlus.map (mapDerivedPlus_app_Qh α K)
    have h₅ := G.mapDerivedPlusFactors.hom.naturality ((homotopyMap α).app K)
    rw [Functor.map_comp, Functor.map_comp] at h₄
    have key {X Y Z T U V W M : Plus C} {c : X ⟶ Y} {d : Y ⟶ Z} (φ' : Z ≅ T) {φ : Y ⟶ U} {m : U ⟶ T}
        {a : X ⟶ V} {c' : V ⟶ Z} {f : X ⟶ W} {g : W ⟶ U} {f' : V ⟶ M} {g' : M ⟶ T} {b : W ⟶ M}
        (h₁ : c ≫ φ = f ≫ g) (h₂ : c' ≫ φ'.hom = f' ≫ g') (h₃ : d ≫ φ'.hom = φ ≫ m)
        (h₄ : a ≫ f' = f ≫ b) (h₅ : b ≫ g' = g ≫ m) : c ≫ d = a ≫ c' := by
      rw [← cancel_mono φ'.hom, Category.assoc, Category.assoc, h₃, h₂, reassoc_of% h₁, ← h₅,
        reassoc_of% h₄]
    exact key ((F' ⋙ G).mapDerivedPlusFactors.app K) h₁ h₂ h₃ h₄ h₅

end

section

variable {C A B : Type*} [Category* C] [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B] {E : C ⥤ A ⥤ A} {E' : C ⥤ B ⥤ B}
  [∀ X, (E.obj X).Additive] [∀ X, PreservesFiniteLimits (E.obj X)]
  [∀ X, PreservesFiniteColimits (E.obj X)] [∀ X, (E'.obj X).Additive]
  [∀ X, PreservesFiniteLimits (E'.obj X)] [∀ X, PreservesFiniteColimits (E'.obj X)] {H : A ⥤ B}
  [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]

/-- An exact functor that commutes with exact functors that depend on an object, on complexes. -/
def derivedFamilySquareIso (θ : ∀ X, H ⋙ E'.obj X ≅ E.obj X ⋙ H) (h : ∀ {X Y : C} (f : X ⟶ Y),
      Functor.whiskerLeft H (E'.map f) ≫ (θ Y).hom =
        (θ X).hom ≫ Functor.whiskerRight (E.map f) H) :
    H.mapDerivedPlus ⋙ (derivedFamily E').flip ≅
      (derivedFamily E).flip ⋙ (Functor.whiskeringRight C _ _).obj H.mapDerivedPlus :=
  have (X : C) : PreservesFiniteLimits (H ⋙ E'.obj X) := inferInstance
  have (X : C) : PreservesFiniteColimits (H ⋙ E'.obj X) := inferInstance
  have (X : C) : PreservesFiniteLimits (E.obj X ⋙ H) := inferInstance
  have (X : C) : PreservesFiniteColimits (E.obj X ⋙ H) := inferInstance
  let i (X : C) := H.mapDerivedPlusSquare (E'.obj X) (E.obj X) H (θ X)
  NatIso.ofComponents (fun K ↦ NatIso.ofComponents (fun X ↦ (i X).app K) fun {X Y} f ↦ by
      have h₁ := mapDerivedPlusComp_inv_naturality (F := H) (E'.map f)
      have h₂ := congrArg NatTrans.mapDerivedPlus (h f)
      have h₃ := mapDerivedPlusComp_inv_whiskerRight (G := H) (E.map f)
      rw [mapDerivedPlus_comp, mapDerivedPlus_comp] at h₂
      have key {P P' Q Q' R R' T T' : Plus A ⥤ Plus B} {a : P ⟶ Q} {a' : P' ⟶ Q'} {b : Q ⟶ R}
          {b' : Q' ⟶ R'} (c : T ≅ R) (c' : T' ≅ R') {p : P ⟶ P'} {q : Q ⟶ Q'} {r : R ⟶ R'}
          {t : T ⟶ T'} (h₁ : a ≫ q = p ≫ a') (h₂ : q ≫ b' = b ≫ r) (h₃ : c.hom ≫ r = t ≫ c'.hom) :
          p ≫ a' ≫ b' ≫ c'.inv = (a ≫ b ≫ c.inv) ≫ t := by
        have h₃' : r ≫ c'.inv = c.inv ≫ t := by
          rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, h₃]
        rw [← reassoc_of% h₁, reassoc_of% h₂, Category.assoc, Category.assoc, h₃']
      exact congr_app (key ((E.obj X).mapDerivedPlusComp H).symm
        ((E.obj Y).mapDerivedPlusComp H).symm h₁ h₂ h₃) K)
    fun f ↦ NatTrans.ext (funext fun X ↦ (i X).hom.naturality f)

end

section

variable {R : Type} [CommRing R] {D D' : Type*} [Category* D] [Category* D'] [Preadditive D]
  [Preadditive D'] [Linear R D] [Linear R D'] [LocallySmall.{0} D] [LocallySmall.{0} D']
  (G : D' ⥤ D) [G.Additive] [G.Linear R] {C : Type 1} [Category.{0} C]

/-- A linear functor on the modules of maps. -/
def mapsToMap (L : D') : (mapsTo R).obj L ⟶ G.op ⋙ (mapsTo R).obj (G.obj L) where
  app K := ModuleCat.ofHom ((mapsToEquiv R).toLinearMap ∘ₗ G.mapLinearMap R ∘ₗ
    (mapsToEquiv R).symm.toLinearMap)
  naturality K K' f := mapsTo_ext R fun x ↦ by
    have h {K : D'} (x : K ⟶ L) : mapsToEquiv R (G.mapLinearMap R ((mapsToEquiv R).symm
        (mapsToEquiv R x))) = mapsToEquiv R (G.map x) :=
      congrArg (fun x ↦ mapsToEquiv R (G.map x)) ((mapsToEquiv R).symm_apply_apply x)
    refine (congrArg (fun x ↦ mapsToEquiv R (G.mapLinearMap R ((mapsToEquiv R).symm x)))
      (map_mapsToEquiv f.unop x)).trans ((h _).trans ?_)
    refine Eq.trans ?_ (congrArg (((mapsTo R).obj (G.obj L)).map (G.map f.unop).op) (h x)).symm
    exact (congrArg (mapsToEquiv R) (G.map_comp ..)).trans (map_mapsToEquiv ..).symm

variable {G}

/-- A linear functor `G` that commutes with functors `F X`, on the presheaves of the maps from the
objects `F X K`. -/
def mapsPresheafMap {F : C ⥤ D ⥤ D} {F' : C ⥤ D' ⥤ D'}
    (e : G ⋙ F.flip ≅ F'.flip ⋙ (Functor.whiskeringRight C D' D).obj G) (L : D') :
    (mapsPresheaf R F').obj L ⟶ G.op ⋙ (mapsPresheaf R F).obj (G.obj L) :=
  Functor.whiskerLeft (F'.flip.op ⋙ Functor.opHom _ _)
      ((Functor.whiskeringRight _ _ _).map (mapsToMap G L)) ≫
    Functor.whiskerRight (NatIso.op e).hom
      (Functor.opHom _ _ ⋙ (Functor.whiskeringRight _ _ _).obj ((mapsTo R).obj (G.obj L)))

theorem mapsPresheafMap_app_app {F : C ⥤ D ⥤ D} {F' : C ⥤ D' ⥤ D'}
    (e : G ⋙ F.flip ≅ F'.flip ⋙ (Functor.whiskeringRight C D' D).obj G) {K L : D'} {X : C}
    (x : (F'.obj X).obj K ⟶ L) : ((mapsPresheafMap e L).app (op K)).app (op X) (mapsToEquiv R x) =
      mapsToEquiv R ((e.hom.app K).app X ≫ G.map x) :=
  (congrArg (((mapsTo R).obj (G.obj L)).map ((e.hom.app K).app X).op) (congrArg
    (fun x ↦ mapsToEquiv R (G.map x)) ((mapsToEquiv R).symm_apply_apply x))).trans
      (map_mapsToEquiv ((e.hom.app K).app X) (G.map x))

end

end WebsterWilliamson
