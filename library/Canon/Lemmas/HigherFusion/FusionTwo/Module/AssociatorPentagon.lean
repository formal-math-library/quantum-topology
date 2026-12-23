import Canon.HigherFusion.FusionTwo.ModuleAssociator
import Canon.Lemmas.HigherFusion.FusionTwo.Module.ChangeTransformation

/-!
# The pentagon of the composition of module 2-functors

The two composites of associativity transformations from `((EF)G)H` to `E(F(GH))` are changes
along the same 2-morphism.

## Main results

* `HigherFusion.ModuleTwoFunctor.pentagon_change_eq`: the equation of the changes.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion.ModuleTwoFunctor

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {A : ModuleTwoCategory MC M}
  (E F G H : ModuleTwoFunctor A A)

/-- The changes along the two sides of the pentagon agree. -/
theorem pentagon_change_eq (c : C) (m : M) :
    (H.χApp c (G.obj (F.obj (E.obj m))) ◁ H.map₂ (assocχIso E F G c m).hom ≫
          𝟙 (H.χApp c (G.obj (F.obj (E.obj m)))) ▷ H.map ((E.comp (F.comp G)).χApp c m)) ≫
        (assocχIso E (F.comp G) H c m).hom ≫
        ((F.comp G).comp H).χApp c (E.obj m) ◁ ((F.comp G).comp H).map₂ (𝟙 (E.χApp c m)) ≫
          (assocχIso F G H c (E.obj m)).hom ▷ H.map (G.map (F.map (E.χApp c m))) =
      (assocχIso (E.comp F) G H c m).hom ≫ (assocχIso E F (G.comp H) c m).hom := by
  let e := E.χApp c m
  let f := F.χApp c (E.obj m)
  let p := F.map e
  let g := G.χApp c (F.obj (E.obj m))
  let h := H.χApp c (G.obj (F.obj (E.obj m)))
  let q := G.map f
  let r := G.map p
  change (h ◁ H.map₂ (g ◁ (G.mapComp f p).hom ≫ (α_ g q r).inv) ≫
        𝟙 h ▷ H.map ((g ≫ q) ≫ r)) ≫
      (h ◁ (H.mapComp (g ≫ q) r).hom ≫ (α_ h (H.map (g ≫ q)) (H.map r)).inv) ≫
      (h ≫ H.map (g ≫ q)) ◁ H.map₂ (G.map₂ (F.map₂ (𝟙 e))) ≫
        (h ◁ (H.mapComp g q).hom ≫ (α_ h (H.map g) (H.map q)).inv) ▷ H.map r =
    (h ◁ (H.mapComp g (G.map (f ≫ p))).hom ≫ (α_ h (H.map g) (H.map (G.map (f ≫ p)))).inv) ≫
      (h ≫ H.map g) ◁ (H.map₂ (G.mapComp f p).hom ≫ (H.mapComp q r).hom) ≫
        (α_ (h ≫ H.map g) (H.map q) (H.map r)).inv
  dsimp only [q, r, p]
  rw [show H.map₂ (G.map₂ (F.map₂ (𝟙 e))) = 𝟙 _ by simp]
  simp only [whiskerLeft_id, id_whiskerRight, Category.id_comp,
    Category.comp_id, H.map₂_comp, SymBicatComp.core_map₂_associator_inv,
    H.toPseudofunctor.map₂_whisker_left, Category.assoc, whiskerLeft_comp, comp_whiskerRight,
    Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc]
  calc
    _ = 𝟙 _ ⊗≫ h ◁ (H.mapComp g (G.map (f ≫ p))).hom ⊗≫
          (h ≫ H.map g) ◁ (H.map₂ (G.mapComp f (F.map e)).hom ≫
            (H.mapComp (G.map f) (G.map (F.map e))).hom) ⊗≫
          h ◁ ((H.mapComp g (G.map f)).inv ≫ (H.mapComp g (G.map f)).hom) ▷
            H.map (G.map (F.map e)) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by
      rw [Iso.inv_hom_id]; bicategory

end HigherFusion.ModuleTwoFunctor
