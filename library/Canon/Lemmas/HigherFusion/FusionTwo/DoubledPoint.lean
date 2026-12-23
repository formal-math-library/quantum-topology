/-
Two isomorphic points in which every product is the second one and the unit is the first.
-/
import Canon.Lemmas.Bicategory.LocallyDiscreteMonoidal
import Canon.Lemmas.HigherFusion.FusionTwo.LinearisationFunctor
import Mathlib.CategoryTheory.Monoidal.Discrete

/-!
# A point doubled

`DoubledPoint.Pts` is the chaotic category on two points with the symmetric monoidal structure in
which every product is the point `true` and the unit is the point `false`.  It is braided
equivalent to the category with one point, but no monoidal functor from that category preserves
both the product and the unit on the nose.
-/

open CategoryTheory MonoidalCategory

namespace HigherFusion.DoubledPoint

/-- Two points. -/
@[ext] structure Pts : Type where
  /-- The point. -/
  val : Bool

instance : Category Pts where
  Hom _ _ := PUnit.{1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

instance (a b : Pts) : Subsingleton (a ⟶ b) := inferInstanceAs (Subsingleton PUnit)

/-- The one isomorphism between two points. -/
def iso (a b : Pts) : a ≅ b := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩

instance : MonoidalCategoryStruct Pts where
  tensorObj _ _ := ⟨true⟩
  whiskerLeft _ _ _ _ := PUnit.unit
  whiskerRight _ _ := PUnit.unit
  tensorHom _ _ := PUnit.unit
  tensorUnit := ⟨false⟩
  associator _ _ _ := iso _ _
  leftUnitor _ := iso _ _
  rightUnitor _ := iso _ _

instance : MonoidalCategory Pts := MonoidalCategory.ofTensorHom

instance : SymmetricCategory Pts where
  braiding _ _ := iso _ _

attribute [local instance] LocallyDiscrete.discreteSymmetricCategory

/-- The functor from one point. -/
def fromPoint : Discrete PUnit.{1} ⥤ Pts := (Functor.const _).obj ⟨true⟩

instance : fromPoint.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := iso _ _
      μIso := fun _ _ => iso _ _ }

instance : fromPoint.Braided where

/-- Two isomorphic points are equivalent to one. -/
def equivalence : Discrete PUnit.{1} ≌ Pts where
  functor := fromPoint
  inverse := (Functor.const _).obj ⟨⟨⟩⟩
  unitIso := NatIso.ofComponents (fun _ => Discrete.eqToIso rfl)
  counitIso := NatIso.ofComponents (fun _ => iso _ _)

end HigherFusion.DoubledPoint
