import Canon.PrTensor.Bimodule
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Full subcategories of bimodule categories

A class of objects of a bimodule category that is stable under both actions and has a cocontinuous
inclusion is a bimodule category.

* `FurtherProofs.WittPowers.subBimod`.
-/

universe u

namespace FurtherProofs.WittPowers

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

variable {k : Type u} [Field k] {C D : TensCat k} (M : BimodCatB C D)
  (P : ObjectProperty M.carrier)
  (hl : ∀ (c : C.carrier) (m : M.carrier), P m → P (c ⊙ₗ m))
  (hr : ∀ (m : M.carrier) (d : D.carrier), P m → P (m ⊙ᵣ d))

/-- The left action on a class of objects that it preserves. -/
@[reducible]
def subLeftAction : MonoidalLeftAction C.carrier P.FullSubcategory where
  actionObj c m := ⟨c ⊙ₗ m.obj, hl c m.obj m.property⟩
  actionHomLeft f m := ObjectProperty.homMk (f ⊵ₗ m.obj)
  actionHomRight c _ _ f := ObjectProperty.homMk (c ⊴ₗ f.hom)
  actionHom f g := ObjectProperty.homMk (f ⊙ₗₘ g.hom)
  actionAssocIso c c' m := P.isoMk (αₗ c c' m.obj)
  actionUnitIso m := P.isoMk (λₗ m.obj)
  actionHom_def f g := by ext; exact MonoidalLeftAction.actionHom_def f g.hom
  actionAssocIso_hom_naturality f g h := by
    ext; exact MonoidalLeftAction.actionAssocIso_hom_naturality f g h.hom

/-- The right action on a class of objects that it preserves. -/
@[reducible]
def subRightAction : MonoidalRightAction D.carrier P.FullSubcategory where
  actionObj m d := ⟨m.obj ⊙ᵣ d, hr m.obj d m.property⟩
  actionHomLeft f d := ObjectProperty.homMk (f.hom ⊵ᵣ d)
  actionHomRight m _ _ g := ObjectProperty.homMk (m.obj ⊴ᵣ g)
  actionHom f g := ObjectProperty.homMk (f.hom ⊙ᵣₘ g)
  actionAssocIso m d d' := P.isoMk (αᵣ m.obj d d')
  actionUnitIso m := P.isoMk (ρᵣ m.obj)
  actionHom_def f g := by ext; exact MonoidalRightAction.actionHom_def f.hom g
  actionAssocIso_hom_naturality f g h := by
    ext; exact MonoidalRightAction.actionAssocIso_hom_naturality f.hom g h

variable [PreservesColimitsOfSize.{u, u} P.ι]

/-- A class of objects of a bimodule category that both actions preserve, with cocontinuous
inclusion, as a bimodule category. -/
def subBimod (hlp : IsLocallyPresentable.{u} P.FullSubcategory) : BimodCatB C D :=
  letI := subLeftAction M P hl
  letI := subRightAction M P hr
  letI : TensorCat.BimoduleCategory C.carrier D.carrier P.FullSubcategory :=
    { middleAssocIso := fun c m d =>
        P.isoMk (TensorCat.BimoduleCategory.middleAssocIso c m.obj d)
      middleAssocIso_hom_naturality := fun f g h => by
        ext; exact TensorCat.BimoduleCategory.middleAssocIso_hom_naturality f g.hom h
      pentagon_left := fun c c' m d => by
        ext; exact TensorCat.BimoduleCategory.pentagon_left c c' m.obj d
      pentagon_right := fun c m d d' => by
        ext; exact TensorCat.BimoduleCategory.pentagon_right c m.obj d d'
      triangle_left := fun m d => by
        ext; exact TensorCat.BimoduleCategory.triangle_left m.obj d
      triangle_right := fun c m => by
        ext; exact TensorCat.BimoduleCategory.triangle_right c m.obj }
  { carrier := P.FullSubcategory
    isLocallyPresentable := hlp
    leftAction_bilinear :=
      ⟨fun c => by
        obtain ⟨ha, hlin, hc⟩ := M.leftAction_bilinear.1 c
        refine ⟨⟨fun {x y f g} => ?_⟩, ⟨fun {x y} f r => ?_⟩, ?_⟩
        · ext; exact ha.map_add
        · ext; exact hlin.map_smul f.hom r
        · have : PreservesColimitsOfSize.{u, u}
              ((MonoidalLeftAction.curriedAction C.carrier P.FullSubcategory).obj c ⋙ P.ι) :=
            (inferInstance : PreservesColimitsOfSize.{u, u}
              (P.ι ⋙ (MonoidalLeftAction.curriedAction C.carrier M.carrier).obj c))
          exact preservesColimits_of_reflects_of_preserves _ P.ι,
      fun m => by
        obtain ⟨ha, hlin, hc⟩ := M.leftAction_bilinear.2 m.obj
        refine ⟨⟨fun {x y f g} => ?_⟩, ⟨fun {x y} f r => ?_⟩, ?_⟩
        · ext; exact ha.map_add
        · ext; exact hlin.map_smul f r
        · have : PreservesColimitsOfSize.{u, u}
              ((MonoidalLeftAction.curriedAction C.carrier P.FullSubcategory).flip.obj m ⋙ P.ι) :=
            hc
          exact preservesColimits_of_reflects_of_preserves _ P.ι⟩
    rightAction_bilinear :=
      ⟨fun d => by
        obtain ⟨ha, hlin, hc⟩ := M.rightAction_bilinear.1 d
        refine ⟨⟨fun {x y f g} => ?_⟩, ⟨fun {x y} f r => ?_⟩, ?_⟩
        · ext; exact ha.map_add
        · ext; exact hlin.map_smul f.hom r
        · have : PreservesColimitsOfSize.{u, u}
              ((MonoidalRightAction.curriedAction D.carrier P.FullSubcategory).obj d ⋙ P.ι) :=
            (inferInstance : PreservesColimitsOfSize.{u, u}
              (P.ι ⋙ (MonoidalRightAction.curriedAction D.carrier M.carrier).obj d))
          exact preservesColimits_of_reflects_of_preserves _ P.ι,
      fun m => by
        obtain ⟨ha, hlin, hc⟩ := M.rightAction_bilinear.2 m.obj
        refine ⟨⟨fun {x y f g} => ?_⟩, ⟨fun {x y} f r => ?_⟩, ?_⟩
        · ext; exact ha.map_add
        · ext; exact hlin.map_smul f r
        · have : PreservesColimitsOfSize.{u, u}
              ((MonoidalRightAction.curriedAction D.carrier P.FullSubcategory).flip.obj m ⋙ P.ι) :=
            hc
          exact preservesColimits_of_reflects_of_preserves _ P.ι⟩ }

end FurtherProofs.WittPowers
