import Canon.Bridge.Proofs.TensorCat.RibbonCategory
import Canon.Other.Proofs.Category.Ribbon.Functor

/-!
# Ribbon functors

`TensorCat.IsRibbonFunctor` is a condition on a braided monoidal functor and on automorphisms `θ`
and `θ'` of the identity functors of the two categories, which are to be ribbon structures.
`Canon.IsRibbonFunctor` is a condition on a monoidal functor between ribbon categories, that is,
categories with a structure `Canon.RibbonCategory`; that the functor respects the braidings is a
part of it.

On a braided monoidal category with duals the structures `Canon.RibbonCategory` are the ribbon
structures `θ`, and across this correspondence the ribbon functors are the same.

## Main results

* `Published.Links.RibbonFunctor.ribbonCategoryEquiv`: the correspondence of the two kinds of ribbon
  structures.
* `Published.Links.RibbonFunctor.isRibbonFunctor_iff`: the two notions of a ribbon functor agree.
* `Published.Links.RibbonFunctor.isRibbonFunctor_iff_of_braided`: the same for a functor that is
  known to be braided.
-/

universe v v' u u'

open CategoryTheory MonoidalCategory TensorCat

namespace Published.Links.RibbonFunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D]
  [RightRigidCategory D]

variable (C) in
/-- The structures of a ribbon category `Canon.RibbonCategory` on a braided monoidal category with
duals correspond to its ribbon structures `TensorCat.IsRibbon`: the two have the same twists. -/
def ribbonCategoryEquiv : Canon.RibbonCategory C ≃ {θ : 𝟭 C ≅ 𝟭 C // IsRibbon θ} where
  toFun _ := ⟨otherTwist C, isRibbon_otherTwist C⟩
  invFun θ := toOtherRibbonCategory θ.1 θ.2
  left_inv _ := rfl
  right_inv _ := rfl

/-- The twist of an object for a structure `Canon.RibbonCategory` is its twist for the corresponding
ribbon structure. -/
theorem ribbonCategoryEquiv_app (r : Canon.RibbonCategory C) (X : C) :
    (ribbonCategoryEquiv C r).1.app X = r.twist X :=
  rfl

variable [r : Canon.RibbonCategory C] [r' : Canon.RibbonCategory D]

/-- **The two notions of a ribbon functor agree**: a monoidal functor between ribbon categories
satisfies `Canon.IsRibbonFunctor` exactly when it is a braided functor that satisfies
`TensorCat.IsRibbonFunctor` for the corresponding ribbon structures. -/
theorem isRibbonFunctor_iff (F : C ⥤ D) [m : F.Monoidal] :
    Canon.IsRibbonFunctor F ↔ ∃ b : F.Braided, b.toMonoidal = m ∧
      TensorCat.IsRibbonFunctor F (ribbonCategoryEquiv C r).1 (ribbonCategoryEquiv D r').1 := by
  constructor
  · exact fun h => ⟨{ m with braided := h.map_braiding }, rfl, (ribbonCategoryEquiv C r).2,
      (ribbonCategoryEquiv D r').2, h.map_twist⟩
  · rintro ⟨b, rfl, -, -, h⟩
    exact ⟨b.braided, h⟩

/-- A braided functor between ribbon categories satisfies `Canon.IsRibbonFunctor` exactly when it
satisfies `TensorCat.IsRibbonFunctor` for the corresponding ribbon structures. -/
theorem isRibbonFunctor_iff_of_braided (F : C ⥤ D) [b : F.Braided] :
    Canon.IsRibbonFunctor F ↔
      TensorCat.IsRibbonFunctor F (ribbonCategoryEquiv C r).1 (ribbonCategoryEquiv D r').1 :=
  ⟨fun h => ⟨(ribbonCategoryEquiv C r).2, (ribbonCategoryEquiv D r').2, h.map_twist⟩,
    fun h => ⟨b.braided, h.2.2⟩⟩

end Published.Links.RibbonFunctor
