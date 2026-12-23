import Canon.Lemmas.HigherFusion.FusionTwo.Module.CompositeAssocCells
import Canon.Lemmas.HigherFusion.FusionTwo.Module.CompositeAssocCore
import Canon.Lemmas.HigherFusion.FusionTwo.Module.CompositeAssocImage

/-!
# The associativity equation of a composite of module 2-functors

The cell `compω` of a composite of two module 2-functors satisfies the associativity equation, by
the associativity equations of the two factors and the naturality of the cells `χ` and `ω` of the
second one at the cells of the first.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ w₄ v₄ u₄

open CategoryTheory Bicategory SymBicatComp
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion.ModuleTwoFunctor

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {P : Type u₄} [Bicategory.{w₄, v₄} P]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {D : ModuleTwoCategory MC P}
  (F : ModuleTwoFunctor A B) (G : ModuleTwoFunctor B D)

/-- The image of the associativity equation of a module 2-functor under a pseudofunctor. -/
theorem map_assoc_axiom (a b c : C) (m : M) :
    𝟙 (G.toPseudofunctor.map (F.χApp (MC.tensorObj (MC.tensorObj a b) c) m) ≫ G.toPseudofunctor.map
        (F.map (A.actHom (MC.assocApp a b c) (𝟙 m))) ≫ G.toPseudofunctor.map
        (F.map (A.assocApp a (MC.tensorObj b c) m)) ≫ G.toPseudofunctor.map
        (F.map (A.actHom (𝟙 a) (A.assocApp b c m)))) ⊗≫
        ((G.toPseudofunctor.mapSquare (F.χNat (MC.assocApp a b c) (𝟙 m))).inv ≫
          G.toPseudofunctor.map₂ (B.actHomIso (Iso.refl (MC.assocApp a b c))
            (F.toPseudofunctor.mapId m)).hom ▷ G.toPseudofunctor.map
                (F.χApp (MC.tensorObj a (MC.tensorObj b c)) m)) ▷
                (G.toPseudofunctor.map (F.map (A.assocApp a (MC.tensorObj b c) m)) ≫
                G.toPseudofunctor.map (F.map (A.actHom (𝟙 a) (A.assocApp b c m)))) ⊗≫
        G.toPseudofunctor.map (B.actHom (MC.assocApp a b c) (𝟙 (F.obj m))) ◁
            ((G.toPseudofunctor.mapComp (F.χApp (MC.tensorObj a (MC.tensorObj b c)) m)
            (F.map (A.assocApp a (MC.tensorObj b c) m))).inv ≫ G.toPseudofunctor.map₂
            (F.ω a (MC.tensorObj b c) m).hom ≫
          (G.toPseudofunctor.mapComp₃ (B.assocApp a (MC.tensorObj b c) (F.obj m))
              (B.actHom (𝟙 a) (F.χApp (MC.tensorObj b c) m)) _).hom) ▷ G.toPseudofunctor.map
              (F.map (A.actHom (𝟙 a) (A.assocApp b c m))) ⊗≫
        (G.toPseudofunctor.map (B.actHom (MC.assocApp a b c) (𝟙 (F.obj m))) ≫ G.toPseudofunctor.map
            (B.assocApp a (MC.tensorObj b c) (F.obj m)) ≫ G.toPseudofunctor.map
            (B.actHom (𝟙 a) (F.χApp (MC.tensorObj b c) m))) ◁
          (G.toPseudofunctor.mapSquare (F.χNat (𝟙 a) (A.assocApp b c m))).inv ⊗≫
        (G.toPseudofunctor.map (B.actHom (MC.assocApp a b c) (𝟙 (F.obj m))) ≫ G.toPseudofunctor.map
            (B.assocApp a (MC.tensorObj b c) (F.obj m))) ◁
          ((G.toPseudofunctor.mapComp (B.actHom (𝟙 a) (F.χApp (MC.tensorObj b c) m)) _).inv ≫
              G.toPseudofunctor.map₂
            (B.actComp (𝟙 a) (𝟙 a) (F.χApp (MC.tensorObj b c) m)
                (F.map (A.assocApp b c m)) ≪≫
              B.actHomIso (whiskerLeftIso (𝟙 a) (λ_ (𝟙 a)).symm) (F.ω b c m) ≪≫
              (B.actComp (𝟙 a) (𝟙 a ≫ 𝟙 a) (B.assocApp b c (F.obj m))
                (B.actHom (𝟙 b) (F.χApp c m) ≫ F.χApp b (A.actObj c m))).symm ≪≫
              whiskerLeftIso _ (B.actComp (𝟙 a) (𝟙 a)
                (B.actHom (𝟙 b) (F.χApp c m)) (F.χApp b (A.actObj c m))).symm).hom ≫
            (G.toPseudofunctor.mapComp₃ (B.actHom (𝟙 a) (B.assocApp b c (F.obj m)))
                (B.actHom (𝟙 a) (B.actHom (𝟙 b) (F.χApp c m))) (B.actHom (𝟙 a) (F.χApp b (A.actObj c
                m)))).hom) ▷ G.toPseudofunctor.map (F.χApp a (A.actObj b (A.actObj c m))) ⊗≫
        ((G.toPseudofunctor.mapComp₃ (B.actHom (MC.assocApp a b c) (𝟙 (F.obj m)))
            (B.assocApp a (MC.tensorObj b c) (F.obj m)) (B.actHom (𝟙 a) (B.assocApp b c
            (F.obj m)))).inv ≫ G.toPseudofunctor.map₂ (B.pentagonator a b c (F.obj m)).hom ≫
            (G.toPseudofunctor.mapComp (B.assocApp (MC.tensorObj a b) c (F.obj m))
                (B.assocApp a b (B.actObj c (F.obj m)))).hom) ▷
          (G.toPseudofunctor.map (B.actHom (𝟙 a) (B.actHom (𝟙 b) (F.χApp c m))) ≫
              G.toPseudofunctor.map (B.actHom (𝟙 a) (F.χApp b (A.actObj c m))) ≫
              G.toPseudofunctor.map (F.χApp a (A.actObj b (A.actObj c m)))) ⊗≫
        𝟙 (G.toPseudofunctor.map (B.assocApp (MC.tensorObj a b) c (F.obj m)) ≫ G.toPseudofunctor.map
            (B.assocApp a b (B.actObj c (F.obj m))) ≫ G.toPseudofunctor.map
            (B.actHom (𝟙 a) (B.actHom (𝟙 b) (F.χApp c m))) ≫ G.toPseudofunctor.map
            (B.actHom (𝟙 a) (F.χApp b (A.actObj c m))) ≫ G.toPseudofunctor.map
            (F.χApp a (A.actObj b (A.actObj c m)))) =
      𝟙 _ ⊗≫ G.toPseudofunctor.map (F.χApp (MC.tensorObj (MC.tensorObj a b) c) m) ◁
          ((G.toPseudofunctor.map (F.map (A.actHom (MC.assocApp a b c) (𝟙 m))) ◁
              ((G.toPseudofunctor.mapComp (F.map (A.assocApp a (MC.tensorObj b c) m))
              (F.map (A.actHom (𝟙 a) (A.assocApp b c m)))).inv ≫ G.toPseudofunctor.map₂
              (F.mapComp _ _).inv) ≫
              (G.toPseudofunctor.mapComp (F.map (A.actHom (MC.assocApp a b c) (𝟙 m))) _).inv ≫
                  G.toPseudofunctor.map₂ (F.mapComp _ _).inv) ≫
            G.toPseudofunctor.map₂ (F.map₂ (A.pentagonator a b c m).hom) ≫
            G.toPseudofunctor.map₂ (F.mapComp _ _).hom ≫ (G.toPseudofunctor.mapComp _ _).hom) ⊗≫
        ((G.toPseudofunctor.mapComp (F.χApp (MC.tensorObj (MC.tensorObj a b) c) m) _).inv ≫
            G.toPseudofunctor.map₂ (F.ω (MC.tensorObj a b) c m).hom ≫
          (G.toPseudofunctor.mapComp₃ (B.assocApp (MC.tensorObj a b) c (F.obj m))
              (B.actHom (𝟙 (MC.tensorObj a b)) (F.χApp c m)) _).hom) ▷ G.toPseudofunctor.map
              (F.map (A.assocApp a b (A.actObj c m))) ⊗≫
        (G.toPseudofunctor.map (B.assocApp (MC.tensorObj a b) c (F.obj m)) ≫ G.toPseudofunctor.map
            (B.actHom (𝟙 (MC.tensorObj a b)) (F.χApp c m))) ◁
          ((G.toPseudofunctor.mapComp _ _).inv ≫ G.toPseudofunctor.map₂
              (F.ω a b (A.actObj c m)).hom ≫
            (G.toPseudofunctor.mapComp₃ (B.assocApp a b (F.obj (A.actObj c m))) (B.actHom (𝟙 a)
                (F.χApp b (A.actObj c m))) (F.χApp a (A.actObj b (A.actObj c m)))).hom) ⊗≫
        G.toPseudofunctor.map (B.assocApp (MC.tensorObj a b) c (F.obj m)) ◁
            ((G.toPseudofunctor.mapComp (B.actHom (𝟙 (MC.tensorObj a b)) (F.χApp c m))
            (B.assocApp a b (F.obj (A.actObj c m)))).inv ≫ G.toPseudofunctor.map₂
            ((B.actHomIso (MC.tensorIdIso a b).symm (Iso.refl (F.χApp c m))).hom ▷
                B.assocApp a b (F.obj (A.actObj c m)) ≫
              (B.assocNat (𝟙 a) (𝟙 b) (F.χApp c m)).hom) ≫ (G.toPseudofunctor.mapComp (B.assocApp a
                  b (B.actObj c (F.obj m))) (B.actHom (𝟙 a) (B.actHom (𝟙 b) (F.χApp c m)))).hom) ▷
          (G.toPseudofunctor.map (B.actHom (𝟙 a) (F.χApp b (A.actObj c m))) ≫ G.toPseudofunctor.map
              (F.χApp a (A.actObj b (A.actObj c m)))) ⊗≫ 𝟙 _ := by
  have e₁ : (G.toPseudofunctor.mapSquare (F.χNat (MC.assocApp a b c) (𝟙 m))).inv ≫
        G.map₂ (B.actHomIso (Iso.refl (MC.assocApp a b c))
          (F.toPseudofunctor.mapId m)).hom ▷
            G.map (F.χApp (MC.tensorObj a (MC.tensorObj b c)) m) =
      (G.mapComp _ _).inv ≫ G.map₂ ((F.χNat (MC.assocApp a b c) (𝟙 m)).inv ≫
        (B.actHomIso (Iso.refl (MC.assocApp a b c)) (F.toPseudofunctor.mapId m)).hom ▷
          F.χApp (MC.tensorObj a (MC.tensorObj b c)) m) ≫ (G.mapComp _ _).hom := by
    simp [Pseudofunctor.mapSquare]
  have e₂ : (G.toPseudofunctor.mapSquare (F.χNat (𝟙 a) (A.assocApp b c m))).inv =
      (G.mapComp _ _).inv ≫ G.map₂ (F.χNat (𝟙 a) (A.assocApp b c m)).inv ≫
        (G.mapComp _ _).hom := by
    simp [Pseudofunctor.mapSquare]
  have e₃ : (G.map (F.map (A.actHom (MC.assocApp a b c) (𝟙 m))) ◁
            ((G.mapComp _ _).inv ≫ G.map₂ (F.mapComp _ _).inv) ≫
          (G.mapComp _ _).inv ≫ G.map₂ (F.mapComp _ _).inv) ≫
        G.map₂ (F.map₂ (A.pentagonator a b c m).hom) ≫
        G.map₂ (F.mapComp _ _).hom ≫ (G.mapComp _ _).hom =
      (G.toPseudofunctor.mapComp₃ _ _ _).inv ≫
        G.map₂ ((F.toPseudofunctor.mapComp₃ _ _ _).inv ≫ F.map₂ (A.pentagonator a b c m).hom ≫
          (F.mapComp _ _).hom) ≫ (G.mapComp _ _).hom := by
    simp [Pseudofunctor.mapComp₃]
  rw [e₁, e₂, e₃]
  refine CompositeAssoc.map_assoc G.toPseudofunctor _ _ _ _ _ _ _ _ _ ?_
  refine Eq.trans ?_ ((F.assoc_axiom a b c m).trans ?_)
  · simp [bicategoricalComp]
  · simp [bicategoricalComp]

/-- The associativity equation of the second factor, at the image of an object. -/
theorem assoc_axiom_eq (a b c : C) (m : M) :
    𝟙 (G.χApp (MC.tensorObj (MC.tensorObj a b) c) (F.obj m) ≫
        G.map (B.actHom (MC.assocApp a b c) (𝟙 (F.obj m))) ≫
        G.map (B.assocApp a (MC.tensorObj b c) (F.obj m)) ≫
        G.map (B.actHom (𝟙 a) (B.assocApp b c (F.obj m)))) ⊗≫
      ((G.χNat (MC.assocApp a b c) (𝟙 (F.obj m))).inv ≫
          (D.actHomIso (Iso.refl (MC.assocApp a b c))
            (G.toPseudofunctor.mapId (F.obj m))).hom ▷
            G.χApp (MC.tensorObj a (MC.tensorObj b c)) (F.obj m)) ▷
        (G.map (B.assocApp a (MC.tensorObj b c) (F.obj m)) ≫
          G.map (B.actHom (𝟙 a) (B.assocApp b c (F.obj m)))) ⊗≫
      D.actHom (MC.assocApp a b c) (𝟙 (G.obj (F.obj m))) ◁
        (G.ω a (MC.tensorObj b c) (F.obj m)).hom ▷
          G.map (B.actHom (𝟙 a) (B.assocApp b c (F.obj m))) ⊗≫
      (D.actHom (MC.assocApp a b c) (𝟙 (G.obj (F.obj m))) ≫
          D.assocApp a (MC.tensorObj b c) (G.obj (F.obj m)) ≫
          D.actHom (𝟙 a) (G.χApp (MC.tensorObj b c) (F.obj m))) ◁
        (G.χNat (𝟙 a) (B.assocApp b c (F.obj m))).inv ⊗≫
      (D.actHom (MC.assocApp a b c) (𝟙 (G.obj (F.obj m))) ≫
          D.assocApp a (MC.tensorObj b c) (G.obj (F.obj m))) ◁
        (D.mergeThree a (G.ω b c (F.obj m))).hom ▷
          G.χApp a (B.actObj b (B.actObj c (F.obj m))) ⊗≫
      (D.pentagonator a b c (G.obj (F.obj m))).hom ▷
        (D.actHom (𝟙 a) (D.actHom (𝟙 b) (G.χApp c (F.obj m))) ≫
          D.actHom (𝟙 a) (G.χApp b (B.actObj c (F.obj m))) ≫
          G.χApp a (B.actObj b (B.actObj c (F.obj m)))) ⊗≫
      𝟙 (D.assocApp (MC.tensorObj a b) c (G.obj (F.obj m)) ≫
        D.assocApp a b (D.actObj c (G.obj (F.obj m))) ≫
        D.actHom (𝟙 a) (D.actHom (𝟙 b) (G.χApp c (F.obj m))) ≫
        D.actHom (𝟙 a) (G.χApp b (B.actObj c (F.obj m))) ≫
        G.χApp a (B.actObj b (B.actObj c (F.obj m)))) =
    𝟙 _ ⊗≫ G.χApp (MC.tensorObj (MC.tensorObj a b) c) (F.obj m) ◁
        ((G.toPseudofunctor.mapComp₃ _ _ _).inv ≫
          G.map₂ (B.pentagonator a b c (F.obj m)).hom ≫ (G.mapComp _ _).hom) ⊗≫
      (G.ω (MC.tensorObj a b) c (F.obj m)).hom ▷
        G.map (B.assocApp a b (B.actObj c (F.obj m))) ⊗≫
      (D.assocApp (MC.tensorObj a b) c (G.obj (F.obj m)) ≫
          D.actHom (𝟙 (MC.tensorObj a b)) (G.χApp c (F.obj m))) ◁
        (G.ω a b (B.actObj c (F.obj m))).hom ⊗≫
      D.assocApp (MC.tensorObj a b) c (G.obj (F.obj m)) ◁
        ((D.actHomIso (MC.tensorIdIso a b).symm (Iso.refl (G.χApp c (F.obj m)))).hom ▷
            D.assocApp a b (G.obj (B.actObj c (F.obj m))) ≫
          (D.assocNat (𝟙 a) (𝟙 b) (G.χApp c (F.obj m))).hom) ▷
        (D.actHom (𝟙 a) (G.χApp b (B.actObj c (F.obj m))) ≫
          G.χApp a (B.actObj b (B.actObj c (F.obj m)))) ⊗≫
      𝟙 _ := by
  refine Eq.trans ?_ ((G.assoc_axiom a b c (F.obj m)).trans ?_)
  · simp [bicategoricalComp, ActionData.mergeThree]
  · simp [bicategoricalComp]

/-- The squares of `χ` of the second factor move past the cell `ω` of the first. -/
theorem χNat_assoc_merge (a b c : C) (m : M) :
    𝟙 (G.χApp a (B.actObj (MC.tensorObj b c) (F.obj m)) ≫
        G.map (B.actHom (𝟙 a) (F.χApp (MC.tensorObj b c) m)) ≫
        G.map (B.actHom (𝟙 a) (F.map (A.assocApp b c m)))) ⊗≫
      (G.χNat (𝟙 a) (F.χApp (MC.tensorObj b c) m)).inv ▷
        G.map (B.actHom (𝟙 a) (F.map (A.assocApp b c m))) ⊗≫
      D.actHom (𝟙 a) (G.map (F.χApp (MC.tensorObj b c) m)) ◁
        (G.χNat (𝟙 a) (F.map (A.assocApp b c m))).inv ⊗≫
      (D.mergeThree a ((G.toPseudofunctor.mapComp _ _).symm ≪≫ G.map₂Iso (F.ω b c m) ≪≫
          G.toPseudofunctor.mapComp₃ (B.assocApp b c (F.obj m))
            (B.actHom (𝟙 b) (F.χApp c m)) (F.χApp b (A.actObj c m)))).hom ▷
        G.χApp a (F.obj (A.actObj b (A.actObj c m))) ⊗≫
      𝟙 (D.actHom (𝟙 a) (G.map (B.assocApp b c (F.obj m))) ≫
        D.actHom (𝟙 a) (G.map (B.actHom (𝟙 b) (F.χApp c m))) ≫
        D.actHom (𝟙 a) (G.map (F.χApp b (A.actObj c m))) ≫
        G.χApp a (F.obj (A.actObj b (A.actObj c m)))) =
    𝟙 _ ⊗≫ G.χApp a (B.actObj (MC.tensorObj b c) (F.obj m)) ◁
        ((G.mapComp _ _).inv ≫ G.map₂
          (B.actComp (𝟙 a) (𝟙 a) (F.χApp (MC.tensorObj b c) m) (F.map (A.assocApp b c m)) ≪≫
            B.actHomIso (whiskerLeftIso (𝟙 a) (λ_ (𝟙 a)).symm) (F.ω b c m) ≪≫
            (B.actComp (𝟙 a) (𝟙 a ≫ 𝟙 a) (B.assocApp b c (F.obj m))
              (B.actHom (𝟙 b) (F.χApp c m) ≫ F.χApp b (A.actObj c m))).symm ≪≫
            whiskerLeftIso _ (B.actComp (𝟙 a) (𝟙 a)
              (B.actHom (𝟙 b) (F.χApp c m)) (F.χApp b (A.actObj c m))).symm).hom ≫
          (G.toPseudofunctor.mapComp₃ _ _ _).hom) ⊗≫
      (G.χNat (𝟙 a) (B.assocApp b c (F.obj m))).inv ▷
        (G.map (B.actHom (𝟙 a) (B.actHom (𝟙 b) (F.χApp c m))) ≫
          G.map (B.actHom (𝟙 a) (F.χApp b (A.actObj c m)))) ⊗≫
      D.actHom (𝟙 a) (G.map (B.assocApp b c (F.obj m))) ◁
        (G.χNat (𝟙 a) (B.actHom (𝟙 b) (F.χApp c m))).inv ▷
          G.map (B.actHom (𝟙 a) (F.χApp b (A.actObj c m))) ⊗≫
      (D.actHom (𝟙 a) (G.map (B.assocApp b c (F.obj m))) ≫
          D.actHom (𝟙 a) (G.map (B.actHom (𝟙 b) (F.χApp c m)))) ◁
        (G.χNat (𝟙 a) (F.χApp b (A.actObj c m))).inv ⊗≫ 𝟙 _ := by
  let e := (whiskerLeftIso (𝟙 a) (λ_ (𝟙 a)).symm).hom ×ₘ (F.ω b c m).hom
  have h := CompositeAssoc.naturality_inv_merge₃ G.χ
    (a := (a, B.actObj (MC.tensorObj b c) (F.obj m)))
    (c := (a, F.obj (A.actObj b (A.actObj c m))))
    (d₁ := (a, B.actObj b (B.actObj c (F.obj m))))
    (d₂ := (a, B.actObj b (F.obj (A.actObj c m))))
    (f := 𝟙 a ×ₘ F.χApp (MC.tensorObj b c) m) (g := 𝟙 a ×ₘ F.map (A.assocApp b c m))
    (h₁ := 𝟙 a ×ₘ B.assocApp b c (F.obj m))
    (h₂ := 𝟙 a ×ₘ B.actHom (𝟙 b) (F.χApp c m))
    (h₃ := 𝟙 a ×ₘ F.χApp b (A.actObj c m)) e
  erw [CompositeAssoc.comp_merge₃ ((Pseudofunctor.id C).prod G.toPseudofunctor) D.act
      (f := 𝟙 a ×ₘ F.χApp (MC.tensorObj b c) m) (g := 𝟙 a ×ₘ F.map (A.assocApp b c m))
      (h₁ := 𝟙 a ×ₘ B.assocApp b c (F.obj m))
      (h₂ := 𝟙 a ×ₘ B.actHom (𝟙 b) (F.χApp c m))
      (h₃ := 𝟙 a ×ₘ F.χApp b (A.actObj c m)) e,
    CompositeAssoc.comp_merge₃ B.act G.toPseudofunctor
      (f := 𝟙 a ×ₘ F.χApp (MC.tensorObj b c) m) (g := 𝟙 a ×ₘ F.map (A.assocApp b c m))
      (h₁ := 𝟙 a ×ₘ B.assocApp b c (F.obj m))
      (h₂ := 𝟙 a ×ₘ B.actHom (𝟙 b) (F.χApp c m))
      (h₃ := 𝟙 a ×ₘ F.χApp b (A.actObj c m)) e] at h
  have eP : (D.act.mapComp (𝟙 a ×ₘ G.map (F.χApp (MC.tensorObj b c) m))
        (𝟙 a ×ₘ G.map (F.map (A.assocApp b c m)))).inv ≫
      D.act.map₂ ((((Pseudofunctor.id C).prod G.toPseudofunctor).mapComp
          (𝟙 a ×ₘ F.χApp (MC.tensorObj b c) m) (𝟙 a ×ₘ F.map (A.assocApp b c m))).inv ≫
        ((Pseudofunctor.id C).prod G.toPseudofunctor).map₂ e ≫
        (((Pseudofunctor.id C).prod G.toPseudofunctor).mapComp₃ (𝟙 a ×ₘ B.assocApp b c (F.obj m))
          (𝟙 a ×ₘ B.actHom (𝟙 b) (F.χApp c m)) (𝟙 a ×ₘ F.χApp b (A.actObj c m))).hom) ≫
        (D.act.mapComp₃ (𝟙 a ×ₘ G.map (B.assocApp b c (F.obj m)))
          (𝟙 a ×ₘ G.map (B.actHom (𝟙 b) (F.χApp c m)))
          (𝟙 a ×ₘ G.map (F.χApp b (A.actObj c m)))).hom =
      (D.mergeThree a ((G.toPseudofunctor.mapComp _ _).symm ≪≫ G.map₂Iso (F.ω b c m) ≪≫
        G.toPseudofunctor.mapComp₃ (B.assocApp b c (F.obj m))
          (B.actHom (𝟙 b) (F.χApp c m)) (F.χApp b (A.actObj c m)))).hom := by
    simp only [ActionData.mergeThree, ActionData.actComp, ActionData.actHomIso, Iso.trans_hom,
      Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, Pseudofunctor.mapComp₃]
    refine congrArg ((D.act.mapComp _ _).inv ≫ ·)
      (congrArg (· ≫ _) (congrArg D.act.map₂ (Prod.ext ?_ rfl)))
    change 𝟙 _ ≫ (whiskerLeftIso (𝟙 a) (λ_ (𝟙 a)).symm).hom ≫ 𝟙 _ ≫ (𝟙 a) ◁ 𝟙 _ = _
    simp
  erw [eP] at h
  have eQ : (B.act.mapComp (𝟙 a ×ₘ F.χApp (MC.tensorObj b c) m)
        (𝟙 a ×ₘ F.map (A.assocApp b c m))).inv ≫ B.act.map₂ e ≫
        (B.act.mapComp₃ (𝟙 a ×ₘ B.assocApp b c (F.obj m))
          (𝟙 a ×ₘ B.actHom (𝟙 b) (F.χApp c m)) (𝟙 a ×ₘ F.χApp b (A.actObj c m))).hom =
      (B.actComp (𝟙 a) (𝟙 a) (F.χApp (MC.tensorObj b c) m) (F.map (A.assocApp b c m)) ≪≫
        B.actHomIso (whiskerLeftIso (𝟙 a) (λ_ (𝟙 a)).symm) (F.ω b c m) ≪≫
        (B.actComp (𝟙 a) (𝟙 a ≫ 𝟙 a) (B.assocApp b c (F.obj m))
          (B.actHom (𝟙 b) (F.χApp c m) ≫ F.χApp b (A.actObj c m))).symm ≪≫
        whiskerLeftIso _ (B.actComp (𝟙 a) (𝟙 a)
          (B.actHom (𝟙 b) (F.χApp c m)) (F.χApp b (A.actObj c m))).symm).hom :=
    rfl
  erw [eQ] at h
  exact h

/-- The cell `ω` of a composite at `(a, b, c)` over an identity, split along the second factor. -/
theorem compω_merge (a b c : C) (m : M) :
    𝟙 (D.actHom (𝟙 a) (G.χApp (MC.tensorObj b c) (F.obj m)) ≫
        D.actHom (𝟙 a) (G.map (F.χApp (MC.tensorObj b c) m)) ≫
        D.actHom (𝟙 a) (G.map (F.map (A.assocApp b c m)))) ⊗≫
      (D.actComp (𝟙 a) (𝟙 a) (G.χApp (MC.tensorObj b c) (F.obj m))
          (G.map (F.χApp (MC.tensorObj b c) m)) ≪≫
        D.actHomIso (λ_ (𝟙 a)) (Iso.refl (G.χApp (MC.tensorObj b c) (F.obj m) ≫
            G.map (F.χApp (MC.tensorObj b c) m)))).hom ▷
          D.actHom (𝟙 a) (G.map (F.map (A.assocApp b c m))) ⊗≫
      (D.mergeThree a
        (f := G.χApp (MC.tensorObj b c) (F.obj m) ≫ G.map (F.χApp (MC.tensorObj b c) m))
        (g := G.map (F.map (A.assocApp b c m))) (h₁ := D.assocApp b c (G.obj (F.obj m)))
        (h₂ := D.actHom (𝟙 b) (G.χApp c (F.obj m) ≫ G.map (F.χApp c m)))
        (h₃ := G.χApp b (F.obj (A.actObj c m)) ≫ G.map (F.χApp b (A.actObj c m)))
        (compω F G b c m)).hom =
    𝟙 _ ⊗≫ D.actHom (𝟙 a) (G.χApp (MC.tensorObj b c) (F.obj m)) ◁
        (D.mergeThree a ((G.toPseudofunctor.mapComp _ _).symm ≪≫ G.map₂Iso (F.ω b c m) ≪≫
          G.toPseudofunctor.mapComp₃ (B.assocApp b c (F.obj m))
            (B.actHom (𝟙 b) (F.χApp c m)) (F.χApp b (A.actObj c m)))).hom ⊗≫
      (D.mergeThree a (G.ω b c (F.obj m))).hom ▷
        (D.actHom (𝟙 a) (G.map (B.actHom (𝟙 b) (F.χApp c m))) ≫
          D.actHom (𝟙 a) (G.map (F.χApp b (A.actObj c m)))) ⊗≫
      (D.actHom (𝟙 a) (D.assocApp b c (G.obj (F.obj m))) ≫
          D.actHom (𝟙 a) (D.actHom (𝟙 b) (G.χApp c (F.obj m)))) ◁
        (D.actNat (idNat (𝟙 a)) (G.χNat (𝟙 b) (F.χApp c m))).inv ▷
          D.actHom (𝟙 a) (G.map (F.χApp b (A.actObj c m))) ⊗≫
      D.actHom (𝟙 a) (D.assocApp b c (G.obj (F.obj m))) ◁
        (D.actComp (𝟙 a) (𝟙 a) (D.actHom (𝟙 b) (G.χApp c (F.obj m)))
            (D.actHom (𝟙 b) (G.map (F.χApp c m))) ≪≫
          D.actHomIso (λ_ (𝟙 a)) (D.actComp (𝟙 b) (𝟙 b) (G.χApp c (F.obj m))
            (G.map (F.χApp c m)) ≪≫ D.actHomIso (λ_ _) (Iso.refl _))).hom ▷
        (D.actHom (𝟙 a) (G.χApp b (F.obj (A.actObj c m))) ≫
          D.actHom (𝟙 a) (G.map (F.χApp b (A.actObj c m)))) ⊗≫
      (D.actHom (𝟙 a) (D.assocApp b c (G.obj (F.obj m))) ≫
          D.actHom (𝟙 a) (D.actHom (𝟙 b) (G.χApp c (F.obj m) ≫ G.map (F.χApp c m)))) ◁
        (D.actComp (𝟙 a) (𝟙 a) (G.χApp b (F.obj (A.actObj c m)))
            (G.map (F.χApp b (A.actObj c m))) ≪≫
          D.actHomIso (λ_ (𝟙 a)) (Iso.refl (G.χApp b (F.obj (A.actObj c m)) ≫
            G.map (F.χApp b (A.actObj c m))))).hom ⊗≫ 𝟙 _ := by
  have h := CompositeAssoc.map_compω (D.actLeft a)
    (x := G.χApp (MC.tensorObj b c) (F.obj m)) (k := G.map (F.χApp (MC.tensorObj b c) m))
    (k' := G.map (F.map (A.assocApp b c m))) (al := D.assocApp b c (G.obj (F.obj m)))
    (v := D.actHom (𝟙 b) (G.χApp c (F.obj m))) (xb := G.χApp b (B.actObj c (F.obj m)))
    (h := G.map (B.assocApp b c (F.obj m))) (w := G.map (B.actHom (𝟙 b) (F.χApp c m)))
    (s := G.map (F.χApp b (A.actObj c m))) (S := D.actHom (𝟙 b) (G.map (F.χApp c m)))
    (xb' := G.χApp b (F.obj (A.actObj c m)))
        (t := D.actHom (𝟙 b) (G.χApp c (F.obj m) ≫ G.map (F.χApp c m)))
    ((G.toPseudofunctor.mapComp _ _).symm ≪≫ G.map₂Iso (F.ω b c m) ≪≫
      G.toPseudofunctor.mapComp₃ _ _ _).hom
    (G.ω b c (F.obj m)).hom (G.χNat (𝟙 b) (F.χApp c m)).inv
    (D.actComp (𝟙 b) (𝟙 b) (G.χApp c (F.obj m)) (G.map (F.χApp c m)) ≪≫
      D.actHomIso (λ_ _) (Iso.refl _)).hom
    (compω F G b c m).hom
    (by
      simp only [compω, compχApp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
        whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom]
      bicategory)
  erw [D.toActionData.actLeft_merge₃ a
    (f := G.χApp (MC.tensorObj b c) (F.obj m) ≫ G.map (F.χApp (MC.tensorObj b c) m))
    (g := G.map (F.map (A.assocApp b c m))) (h₁ := D.assocApp b c (G.obj (F.obj m)))
    (h₂ := D.actHom (𝟙 b) (G.χApp c (F.obj m) ≫ G.map (F.χApp c m)))
    (h₃ := G.χApp b (F.obj (A.actObj c m)) ≫ G.map (F.χApp b (A.actObj c m)))
    (compω F G b c m)]
  simp only [ActionData.actLeft_merge] at h
  simp only [ActionData.actLeft_merge₃, ActionData.actLeft_merge, ActionData.actLeft_actNat_inv]
  exact h

/-- The cell `ω` of the second factor is natural at the square `χ` of the first. -/
theorem ω_assoc_merge (a b c : C) (m : M) :
    𝟙 (G.χApp (MC.tensorObj a b) (B.actObj c (F.obj m)) ≫
        G.map (B.actHom (𝟙 (MC.tensorObj a b)) (F.χApp c m)) ≫
        G.map (B.assocApp a b (F.obj (A.actObj c m)))) ⊗≫
      (G.χNat (𝟙 (MC.tensorObj a b)) (F.χApp c m)).inv ▷
        G.map (B.assocApp a b (F.obj (A.actObj c m))) ⊗≫
      D.actHom (𝟙 (MC.tensorObj a b)) (G.map (F.χApp c m)) ◁
        (G.ω a b (F.obj (A.actObj c m))).hom ⊗≫
      ((D.actHomIso (MC.tensorIdIso a b).symm (Iso.refl (G.map (F.χApp c m)))).hom ▷
            D.assocApp a b (G.obj (F.obj (A.actObj c m))) ≫
          (D.assocNat (𝟙 a) (𝟙 b) (G.map (F.χApp c m))).hom) ▷
        (D.actHom (𝟙 a) (G.χApp b (F.obj (A.actObj c m))) ≫
          G.χApp a (B.actObj b (F.obj (A.actObj c m)))) ⊗≫
      𝟙 (D.assocApp a b (G.obj (B.actObj c (F.obj m))) ≫
        D.actHom (𝟙 a) (D.actHom (𝟙 b) (G.map (F.χApp c m))) ≫
        D.actHom (𝟙 a) (G.χApp b (F.obj (A.actObj c m))) ≫
        G.χApp a (B.actObj b (F.obj (A.actObj c m)))) =
    𝟙 _ ⊗≫ G.χApp (MC.tensorObj a b) (B.actObj c (F.obj m)) ◁
        ((G.mapComp _ _).inv ≫ G.map₂
            ((B.actHomIso (MC.tensorIdIso a b).symm (Iso.refl (F.χApp c m))).hom ▷
                B.assocApp a b (F.obj (A.actObj c m)) ≫
              (B.assocNat (𝟙 a) (𝟙 b) (F.χApp c m)).hom) ≫ (G.mapComp _ _).hom) ⊗≫
      (G.ω a b (B.actObj c (F.obj m))).hom ▷
        G.map (B.actHom (𝟙 a) (B.actHom (𝟙 b) (F.χApp c m))) ⊗≫
      (D.assocApp a b (G.obj (B.actObj c (F.obj m))) ≫
          D.actHom (𝟙 a) (G.χApp b (B.actObj c (F.obj m)))) ◁
        (G.χNat (𝟙 a) (B.actHom (𝟙 b) (F.χApp c m))).inv ⊗≫
      D.assocApp a b (G.obj (B.actObj c (F.obj m))) ◁
        (D.actNat (idNat (𝟙 a)) (G.χNat (𝟙 b) (F.χApp c m))).inv ▷
          G.χApp a (B.actObj b (F.obj (A.actObj c m))) ⊗≫ 𝟙 _ := by
  have eν : (G.mapComp _ _).inv ≫ G.map₂
        ((B.actHomIso (MC.tensorIdIso a b).symm (Iso.refl (F.χApp c m))).hom ▷
            B.assocApp a b (F.obj (A.actObj c m)) ≫
          (B.assocNat (𝟙 a) (𝟙 b) (F.χApp c m)).hom) ≫ (G.mapComp _ _).hom =
      G.map₂ (B.actHomIso (MC.tensorIdIso a b).symm (Iso.refl (F.χApp c m))).hom ▷
          G.map (B.assocApp a b (F.obj (A.actObj c m))) ≫
        (G.toPseudofunctor.mapSquare (B.assocNat (𝟙 a) (𝟙 b) (F.χApp c m))).hom := by
    simp [Pseudofunctor.mapSquare]
  have hn := naturality_naturality_inv G.χ
    (f := 𝟙 (MC.tensorObj a b) ×ₘ F.χApp c m)
    (g := MC.tensorHom (𝟙 a) (𝟙 b) ×ₘ F.χApp c m)
    ((MC.tensorIdIso a b).inv ×ₘ 𝟙 (F.χApp c m))
  have eK : (((Pseudofunctor.id C).prod G.toPseudofunctor).comp D.act).map₂
        (f := 𝟙 (MC.tensorObj a b) ×ₘ F.χApp c m)
        (g := MC.tensorHom (𝟙 a) (𝟙 b) ×ₘ F.χApp c m)
        ((MC.tensorIdIso a b).inv ×ₘ 𝟙 (F.χApp c m)) =
      (D.actHomIso (MC.tensorIdIso a b).symm (Iso.refl (G.map (F.χApp c m)))).hom :=
    congrArg D.act.map₂ (Prod.ext rfl (G.toPseudofunctor.map₂_id _))
  have hT : G.χApp (MC.tensorObj a b) (B.actObj c (F.obj m)) ◁
        G.map₂ (B.actHomIso (MC.tensorIdIso a b).symm (Iso.refl (F.χApp c m))).hom ≫
      (G.χNat (MC.tensorHom (𝟙 a) (𝟙 b)) (F.χApp c m)).inv =
      (G.χNat (𝟙 (MC.tensorObj a b)) (F.χApp c m)).inv ≫
        (D.actHomIso (MC.tensorIdIso a b).symm (Iso.refl (G.map (F.χApp c m)))).hom ▷
          G.χApp (MC.tensorObj a b) (F.obj (A.actObj c m)) := by
    rw [← eK]
    exact hn
  rw [eν]
  exact CompositeAssoc.core_omega
    (D.assocNat (𝟙 a) (𝟙 b) (G.map (F.χApp c m)))
    (D.actNat (idNat (𝟙 a)) (G.χNat (𝟙 b) (F.χApp c m)))
    (G.χNat (𝟙 a) (B.actHom (𝟙 b) (F.χApp c m)))
    (G.χNat (MC.tensorHom (𝟙 a) (𝟙 b)) (F.χApp c m))
    (G.toPseudofunctor.mapSquare (B.assocNat (𝟙 a) (𝟙 b) (F.χApp c m)))
    (G.ω a b (B.actObj c (F.obj m))).hom (G.ω a b (F.obj (A.actObj c m))).hom
    (D.actHomIso (MC.tensorIdIso a b).symm (Iso.refl (G.map (F.χApp c m)))).hom
    (G.map₂ (B.actHomIso (MC.tensorIdIso a b).symm (Iso.refl (F.χApp c m))).hom)
    (G.χNat (𝟙 (MC.tensorObj a b)) (F.χApp c m)).inv
    hT
    (G.ω_naturality (𝟙 a) (𝟙 b) (F.χApp c m))

/-- The cell `ω` of a composite, as a pasting. -/
theorem compω_hom (a b : C) (m : M) :
    (compω F G a b m).hom =
      𝟙 ((G.χApp (MC.tensorObj a b) (F.obj m) ≫ G.map (F.χApp (MC.tensorObj a b) m)) ≫
          G.map (F.map (A.assocApp a b m))) ⊗≫
        G.χApp (MC.tensorObj a b) (F.obj m) ◁
          ((G.mapComp _ _).inv ≫ G.map₂ (F.ω a b m).hom ≫
            (G.toPseudofunctor.mapComp₃ _ _ _).hom) ⊗≫
        (G.ω a b (F.obj m)).hom ▷
          (G.map (B.actHom (𝟙 a) (F.χApp b m)) ≫ G.map (F.χApp a (A.actObj b m))) ⊗≫
        (D.assocApp a b (G.obj (F.obj m)) ≫ D.actHom (𝟙 a) (G.χApp b (F.obj m))) ◁
          (G.χNat (𝟙 a) (F.χApp b m)).inv ▷ G.map (F.χApp a (A.actObj b m)) ⊗≫
        D.assocApp a b (G.obj (F.obj m)) ◁
          (D.actComp (𝟙 a) (𝟙 a) (G.χApp b (F.obj m)) (G.map (F.χApp b m)) ≪≫
            D.actHomIso (λ_ (𝟙 a))
              (Iso.refl (G.χApp b (F.obj m) ≫ G.map (F.χApp b m)))).hom ▷
            (G.χApp a (F.obj (A.actObj b m)) ≫ G.map (F.χApp a (A.actObj b m))) ⊗≫
        𝟙 (D.assocApp a b (G.obj (F.obj m)) ≫
          D.actHom (𝟙 a) (G.χApp b (F.obj m) ≫ G.map (F.χApp b m)) ≫
          G.χApp a (F.obj (A.actObj b m)) ≫ G.map (F.χApp a (A.actObj b m))) := by
  simp only [compω, compχApp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom]
  bicategory

/-- The composite of two module 2-functors satisfies the associativity equation. -/
theorem comp_assoc_axiom (a b c : C) (m : M) :
    (𝟙 (compχApp F G (MC.tensorObj (MC.tensorObj a b) c) m ≫
          G.map (F.map (A.actHom (MC.assocApp a b c) (𝟙 m))) ≫
          G.map (F.map (A.assocApp a (MC.tensorObj b c) m)) ≫
          G.map (F.map (A.actHom (𝟙 a) (A.assocApp b c m)))) ⊗≫
      ((compχNat F G (MC.assocApp a b c) (𝟙 m)).inv ≫
          (D.actHomIso (Iso.refl (MC.assocApp a b c))
            (G.toPseudofunctor.map₂Iso (F.toPseudofunctor.mapId m) ≪≫
              G.toPseudofunctor.mapId (F.obj m))).hom ▷
            compχApp F G (MC.tensorObj a (MC.tensorObj b c)) m) ▷
        (G.map (F.map (A.assocApp a (MC.tensorObj b c) m)) ≫
          G.map (F.map (A.actHom (𝟙 a) (A.assocApp b c m)))) ⊗≫
      D.actHom (MC.assocApp a b c) (𝟙 (G.obj (F.obj m))) ◁
        (compω F G a (MC.tensorObj b c) m).hom ▷
          G.map (F.map (A.actHom (𝟙 a) (A.assocApp b c m))) ⊗≫
      (D.actHom (MC.assocApp a b c) (𝟙 (G.obj (F.obj m))) ≫
          D.assocApp a (MC.tensorObj b c) (G.obj (F.obj m)) ≫
          D.actHom (𝟙 a) (compχApp F G (MC.tensorObj b c) m)) ◁
        (compχNat F G (𝟙 a) (A.assocApp b c m)).inv ⊗≫
      (D.actHom (MC.assocApp a b c) (𝟙 (G.obj (F.obj m))) ≫
          D.assocApp a (MC.tensorObj b c) (G.obj (F.obj m))) ◁
        (D.actComp (𝟙 a) (𝟙 a) (compχApp F G (MC.tensorObj b c) m)
              (G.map (F.map (A.assocApp b c m))) ≪≫
            D.actHomIso (whiskerLeftIso (𝟙 a) (λ_ (𝟙 a)).symm) (compω F G b c m) ≪≫
            (D.actComp (𝟙 a) (𝟙 a ≫ 𝟙 a) (D.assocApp b c (G.obj (F.obj m)))
              (D.actHom (𝟙 b) (compχApp F G c m) ≫ compχApp F G b (A.actObj c m))).symm ≪≫
            whiskerLeftIso _ (D.actComp (𝟙 a) (𝟙 a)
              (D.actHom (𝟙 b) (compχApp F G c m))
              (compχApp F G b (A.actObj c m))).symm).hom ▷
          compχApp F G a (A.actObj b (A.actObj c m)) ⊗≫
      (D.pentagonator a b c (G.obj (F.obj m))).hom ▷
        (D.actHom (𝟙 a) (D.actHom (𝟙 b) (compχApp F G c m)) ≫
          D.actHom (𝟙 a) (compχApp F G b (A.actObj c m)) ≫
          compχApp F G a (A.actObj b (A.actObj c m))) ⊗≫
      𝟙 (D.assocApp (MC.tensorObj a b) c (G.obj (F.obj m)) ≫
          D.assocApp a b (D.actObj c (G.obj (F.obj m))) ≫
          D.actHom (𝟙 a) (D.actHom (𝟙 b) (compχApp F G c m)) ≫
          D.actHom (𝟙 a) (compχApp F G b (A.actObj c m)) ≫
          compχApp F G a (A.actObj b (A.actObj c m)))) =
    𝟙 _ ⊗≫
      compχApp F G (MC.tensorObj (MC.tensorObj a b) c) m ◁
        ((G.map (F.map (A.actHom (MC.assocApp a b c) (𝟙 m))) ◁
              ((G.mapComp _ _).inv ≫ G.map₂ (F.mapComp _ _).inv) ≫
            (G.mapComp _ _).inv ≫ G.map₂ (F.mapComp _ _).inv) ≫
          G.map₂ (F.map₂ (A.pentagonator a b c m).hom) ≫
          G.map₂ (F.mapComp _ _).hom ≫ (G.mapComp _ _).hom) ⊗≫
      (compω F G (MC.tensorObj a b) c m).hom ▷
        G.map (F.map (A.assocApp a b (A.actObj c m))) ⊗≫
      (D.assocApp (MC.tensorObj a b) c (G.obj (F.obj m)) ≫
          D.actHom (𝟙 (MC.tensorObj a b)) (compχApp F G c m)) ◁
        (compω F G a b (A.actObj c m)).hom ⊗≫
      D.assocApp (MC.tensorObj a b) c (G.obj (F.obj m)) ◁
        ((D.actHomIso (MC.tensorIdIso a b).symm
              (Iso.refl (compχApp F G c m))).hom ▷
            D.assocApp a b (G.obj (F.obj (A.actObj c m))) ≫
          (D.assocNat (𝟙 a) (𝟙 b) (compχApp F G c m)).hom) ▷
        (D.actHom (𝟙 a) (compχApp F G b (A.actObj c m)) ≫
          compχApp F G a (A.actObj b (A.actObj c m))) ⊗≫ 𝟙 _ := by
  have left := CompositeAssoc.assoc_left
    (hF := map_assoc_axiom F G a b c m) (hG := assoc_axiom_eq F G a b c m)
    (hN := χNat_assoc_merge F G a b c m) (hC := compω_merge F G a b c m)
  have right := CompositeAssoc.assoc_right
    (x₀ := G.χApp (MC.tensorObj (MC.tensorObj a b) c) (F.obj m))
    (p := G.map (F.χApp (MC.tensorObj (MC.tensorObj a b) c) m))
    ((G.map (F.map (A.actHom (MC.assocApp a b c) (𝟙 m))) ◁
          ((G.mapComp _ _).inv ≫ G.map₂ (F.mapComp _ _).inv) ≫
        (G.mapComp _ _).inv ≫ G.map₂ (F.mapComp _ _).inv) ≫
      G.map₂ (F.map₂ (A.pentagonator a b c m).hom) ≫
      G.map₂ (F.mapComp _ _).hom ≫ (G.mapComp _ _).hom)
    ((G.mapComp _ _).inv ≫ G.map₂ (F.ω (MC.tensorObj a b) c m).hom ≫
      (G.toPseudofunctor.mapComp₃ _ _ _).hom)
    ((G.mapComp _ _).inv ≫ G.map₂ (F.ω a b (A.actObj c m)).hom ≫
      (G.toPseudofunctor.mapComp₃ _ _ _).hom)
    (g₅ := (G.ω (MC.tensorObj a b) c (F.obj m)).hom)
    (ny₂ := (G.χNat (𝟙 a) (F.χApp b (A.actObj c m))).inv)
    (M₂ := (D.actComp (𝟙 a) (𝟙 a) (G.χApp b (F.obj (A.actObj c m)))
            (G.map (F.χApp b (A.actObj c m))) ≪≫
          D.actHomIso (λ_ (𝟙 a))
            (Iso.refl (G.χApp b (F.obj (A.actObj c m)) ≫
              G.map (F.χApp b (A.actObj c m))))).hom)
    (hω := ω_assoc_merge F G a b c m)
    (hν := D.toActionData.assocNat_merge a b (G.χApp c (F.obj m)) (G.map (F.χApp c m)))
  have hR := naturality_naturality_inv G.χ
    (f := MC.assocApp a b c ×ₘ F.map (𝟙 m)) (g := MC.assocApp a b c ×ₘ 𝟙 (F.obj m))
    ((𝟙 _) ×ₘ (F.mapId m).hom)
  have hR' : G.χApp (MC.tensorObj (MC.tensorObj a b) c) (F.obj m) ◁
        G.map₂ (B.actHomIso (Iso.refl (MC.assocApp a b c)) (F.toPseudofunctor.mapId m)).hom ≫
      (G.χNat (MC.assocApp a b c) (𝟙 (F.obj m))).inv =
      (G.χNat (MC.assocApp a b c) (F.map (𝟙 m))).inv ≫
        (D.actHomIso (Iso.refl (MC.assocApp a b c))
          (G.toPseudofunctor.map₂Iso (F.toPseudofunctor.mapId m))).hom ▷
            G.χApp (MC.tensorObj a (MC.tensorObj b c)) (F.obj m) := hR
  have hD : (D.actHomIso (Iso.refl (MC.assocApp a b c))
        (G.toPseudofunctor.map₂Iso (F.toPseudofunctor.mapId m) ≪≫
          G.toPseudofunctor.mapId (F.obj m))).hom =
      (D.actHomIso (Iso.refl (MC.assocApp a b c))
          (G.toPseudofunctor.map₂Iso (F.toPseudofunctor.mapId m))).hom ≫
        (D.actHomIso (Iso.refl (MC.assocApp a b c))
          (G.toPseudofunctor.mapId (F.obj m))).hom := by
    simp [ActionData.actHomIso, ← PrelaxFunctor.map₂_comp]
  unfold compχApp at left right ⊢
  have hσ : @Eq ((G.χApp (MC.tensorObj (MC.tensorObj a b) c) (F.obj m) ≫
          G.map (F.χApp (MC.tensorObj (MC.tensorObj a b) c) m)) ≫
          G.map (F.map (A.actHom (MC.assocApp a b c) (𝟙 m))) ⟶
        D.actHom (MC.assocApp a b c) (𝟙 (G.obj (F.obj m))) ≫
          G.χApp (MC.tensorObj a (MC.tensorObj b c)) (F.obj m) ≫
            G.map (F.χApp (MC.tensorObj a (MC.tensorObj b c)) m))
      ((compχNat F G (MC.assocApp a b c) (𝟙 m)).inv ≫
        (D.actHomIso (Iso.refl (MC.assocApp a b c))
            (G.toPseudofunctor.map₂Iso (F.toPseudofunctor.mapId m) ≪≫
              G.toPseudofunctor.mapId (F.obj m))).hom ▷
          (G.χApp (MC.tensorObj a (MC.tensorObj b c)) (F.obj m) ≫
            G.map (F.χApp (MC.tensorObj a (MC.tensorObj b c)) m)))
      (𝟙 ((G.χApp (MC.tensorObj (MC.tensorObj a b) c) (F.obj m) ≫
            G.map (F.χApp (MC.tensorObj (MC.tensorObj a b) c) m)) ≫
          G.map (F.map (A.actHom (MC.assocApp a b c) (𝟙 m)))) ⊗≫
        G.χApp (MC.tensorObj (MC.tensorObj a b) c) (F.obj m) ◁
          ((G.toPseudofunctor.mapSquare (F.χNat (MC.assocApp a b c) (𝟙 m))).inv ≫
            G.map₂ (B.actHomIso (Iso.refl (MC.assocApp a b c))
              (F.toPseudofunctor.mapId m)).hom ▷
                G.map (F.χApp (MC.tensorObj a (MC.tensorObj b c)) m)) ⊗≫
        ((G.χNat (MC.assocApp a b c) (𝟙 (F.obj m))).inv ≫
          (D.actHomIso (Iso.refl (MC.assocApp a b c))
            (G.toPseudofunctor.mapId (F.obj m))).hom ▷
              G.χApp (MC.tensorObj a (MC.tensorObj b c)) (F.obj m)) ▷
            G.map (F.χApp (MC.tensorObj a (MC.tensorObj b c)) m) ⊗≫
        𝟙 (D.actHom (MC.assocApp a b c) (𝟙 (G.obj (F.obj m))) ≫
          G.χApp (MC.tensorObj a (MC.tensorObj b c)) (F.obj m) ≫
            G.map (F.χApp (MC.tensorObj a (MC.tensorObj b c)) m))) := by
    simp only [compχNat, pasteNat, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
      whiskerRightIso_inv]
    rw [hD]
    calc _ = 𝟙 _ ⊗≫ G.χApp (MC.tensorObj (MC.tensorObj a b) c) (F.obj m) ◁
            (G.toPseudofunctor.mapSquare (F.χNat (MC.assocApp a b c) (𝟙 m))).inv ⊗≫
          ((G.χNat (MC.assocApp a b c) (F.map (𝟙 m))).inv ≫
            (D.actHomIso (Iso.refl (MC.assocApp a b c))
              (G.toPseudofunctor.map₂Iso (F.toPseudofunctor.mapId m))).hom ▷
              G.χApp (MC.tensorObj a (MC.tensorObj b c)) (F.obj m)) ▷
            G.map (F.χApp (MC.tensorObj a (MC.tensorObj b c)) m) ⊗≫
          (D.actHomIso (Iso.refl (MC.assocApp a b c))
            (G.toPseudofunctor.mapId (F.obj m))).hom ▷
            (G.χApp (MC.tensorObj a (MC.tensorObj b c)) (F.obj m) ≫
              G.map (F.χApp (MC.tensorObj a (MC.tensorObj b c)) m)) := by bicategory
      _ = _ := by
        rw [← hR']
        bicategory
  erw [hσ]
  rw [compω_hom F G a (MC.tensorObj b c) m, compω_hom F G (MC.tensorObj a b) c m,
    compω_hom F G a b (A.actObj c m)]
  simp only [compχNat, pasteNat, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
    whiskerRightIso_inv]
  refine Eq.trans ?_ ((congrArg (fun z => 𝟙 _ ⊗≫ z ⊗≫ 𝟙 _) (left.trans right.symm)).trans ?_)
  · simp [bicategoricalComp, ActionData.mergeThree]
    bicategory
  · simp [bicategoricalComp]
    bicategory

end HigherFusion.ModuleTwoFunctor
