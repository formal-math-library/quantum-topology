import Canon.HigherFusion.FusionTwo.ModuleAssociator
import Canon.Lemmas.HigherFusion.FusionTwo.Module.UnitorOmega

/-!
# The triangles of composition of module 2-functors

The two sides of each triangle of associativity and unit transformations are changes along the
same 2-morphism.

## Main results

* `HigherFusion.ModuleTwoFunctor.leftTwoUnit_change_eq`,
  `HigherFusion.ModuleTwoFunctor.middleTwoUnit_change_eq`,
  `HigherFusion.ModuleTwoFunctor.rightTwoUnit_change_eq`: the three equations.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion.ModuleTwoFunctor

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {A : ModuleTwoCategory MC M}
  (E F : ModuleTwoFunctor A A)

/-- The changes along the two sides of the left triangle agree. -/
theorem leftTwoUnit_change_eq (c : C) (m : M) :
    F.χApp c (E.obj m) ◁ F.map₂ (leftUnitχIso E c m).hom ≫
        𝟙 (F.χApp c (E.obj m)) ▷ F.map (E.χApp c m) =
      (assocχIso (ModuleTwoFunctor.id A) E F c m).hom ≫ (leftUnitχIso (E.comp F) c m).hom := by
  let f := E.χApp c m
  let g := F.χApp c (E.obj m)
  let p := E.map (𝟙 (A.actObj c m))
  let i := (E.mapId (A.actObj c m)).hom
  let j := (F.mapId (E.obj (A.actObj c m))).hom
  change g ◁ F.map₂ (f ◁ i ≫ (ρ_ f).hom) ≫ 𝟙 g ▷ F.map f =
    (g ◁ (F.mapComp f p).hom ≫ (α_ g (F.map f) (F.map p)).inv) ≫
      (g ≫ F.map f) ◁ (F.map₂ i ≫ j) ≫ (ρ_ (g ≫ F.map f)).hom
  simp only [PrelaxFunctor.map₂_comp, F.toPseudofunctor.map₂_whisker_left,
    F.toPseudofunctor.map₂_right_unitor, Category.assoc, Iso.inv_hom_id_assoc]
  dsimp only [i, j]
  bicategory

/-- The changes along the two sides of the middle triangle agree. -/
theorem middleTwoUnit_change_eq (c : C) (m : M) :
    F.χApp c (E.obj m) ◁ F.map₂ (rightUnitχIso E c m).hom ≫
        𝟙 (F.χApp c (E.obj m)) ▷ F.map (E.χApp c m) =
      (assocχIso E (ModuleTwoFunctor.id A) F c m).hom ≫
        ((ModuleTwoFunctor.id A).comp F).χApp c (E.obj m) ◁
            ((ModuleTwoFunctor.id A).comp F).map₂ (𝟙 (E.χApp c m)) ≫
          (leftUnitχIso F c (E.obj m)).hom ▷ F.map (E.χApp c m) := by
  let e := E.χApp c m
  let g := F.χApp c (E.obj m)
  let o := A.actObj c (E.obj m)
  change g ◁ F.map₂ (λ_ e).hom ≫ 𝟙 g ▷ F.map e =
    (g ◁ (F.mapComp (𝟙 o) e).hom ≫ (α_ g (F.map (𝟙 o)) (F.map e)).inv) ≫
      (g ≫ F.map (𝟙 o)) ◁ F.map₂ (𝟙 e) ≫ (g ◁ (F.mapId o).hom ≫ (ρ_ g).hom) ▷ F.map e
  simp only [PrelaxFunctor.map₂_id, F.toPseudofunctor.map₂_left_unitor]
  dsimp only [o]
  bicategory

/-- The changes along the two sides of the right triangle agree. -/
theorem rightTwoUnit_change_eq (c : C) (m : M) :
    (rightUnitχIso (E.comp F) c m).hom =
      (assocχIso E F (ModuleTwoFunctor.id A) c m).hom ≫
        (F.comp (ModuleTwoFunctor.id A)).χApp c (E.obj m) ◁
            (F.comp (ModuleTwoFunctor.id A)).map₂ (𝟙 (E.χApp c m)) ≫
          (rightUnitχIso F c (E.obj m)).hom ▷ F.map (E.χApp c m) := by
  let e := E.χApp c m
  let f := F.χApp c (E.obj m)
  let g := 𝟙 (A.actObj c (F.obj (E.obj m)))
  change (λ_ (f ≫ F.map e)).hom =
    (g ◁ 𝟙 (f ≫ F.map e) ≫ (α_ g f (F.map e)).inv) ≫
      (g ≫ f) ◁ F.map₂ (𝟙 e) ≫ (λ_ f).hom ▷ F.map e
  simp only [PrelaxFunctor.map₂_id]
  dsimp only [g]
  bicategory

end HigherFusion.ModuleTwoFunctor
