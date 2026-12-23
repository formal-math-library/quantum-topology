import Canon.HigherFusion.Ribbon.FixedPoint
import Canon.Lemmas.HigherFusion.Ribbon.Examples.FixedPoint

/-!
# Ribbon categories of fixed points and of groups

A fixed point of the rotations as a ribbon category, and the ribbon categories of abelian groups
in this form, as examples for completions and freeness.

## Main definitions

* `FurtherTheory.ribbonCategoryOf C hC`: the ribbon category of a fixed point.
* `FurtherTheory.groupRibbon A`: the ribbon category of an abelian group.
* `FurtherTheory.zeroFunctor A`: its ribbon functor to itself that sends every label to zero.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherFusion

noncomputable section

namespace FurtherTheory

/-- A fixed point of the rotations as a ribbon category. -/
abbrev ribbonCategoryOf (C : RotatedPictureExtension) (hC : C.IsFixedPoint) : RibbonCategory where
  toRotatedPictureExtension := C
  isKMonoidal := hC.isKMonoidal
  isComplete := hC.isKMonoidal.1.2.2.1 (Fin.last 2) le_rfl
  hasAdjoints := hC.hasAdjoints
  isRightKanExtension := hC.isRightKanExtension

/-- The ribbon category of an abelian group. -/
abbrev groupRibbon (A : Type) [AddCommGroup A] : RibbonCategory :=
  ribbonCategoryOf (GroupExample.ribbon A) GroupExample.isFixedPoint_ribbon

/-- The ribbon functor of the zero homomorphism of an abelian group. -/
def zeroFunctor (A : Type) [AddCommGroup A] :
    (GroupExample.ribbon A).G ⟶ (GroupExample.ribbon A).G where
  app _ := SSet.const (barSet.zero A _)
  naturality _ _ _ := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    Subtype.ext (funext fun _ => funext fun _ => (Finset.sum_eq_zero fun _ _ => smul_zero _).symm)

/-- The map of deloopings under the zero ribbon functor of an abelian group. -/
def zeroMap (A : Type) [AddCommGroup A] :
    (GroupExample.ribbon A).Y ⟶ (GroupExample.ribbon A).Y where
  app _ := SSet.const (barSet.zero A _)
  naturality _ _ _ := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    Subtype.ext (funext fun _ => funext fun _ => rfl)

end FurtherTheory
