import Canon.Lemmas.InfinityCat.Operators.DualisableCompact
import Canon.Lemmas.InfinityCat.Operators.ProjectionMap

/-!
# Symmetric monoidal functors and unit objects

## Main results

* `InfinityCat.Operators.nonempty_iso_app_of_isUnitObject`: the image of a unit object is one.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory SSet

namespace InfinityCat.Operators

open SymmetricMonoidalInfinityCategory

/-- A symmetric monoidal functor carries unit objects to unit objects, up to isomorphism. -/
theorem nonempty_iso_app_of_isUnitObject {C D : SymmetricMonoidalInfinityCategory.{u}}
    {F : C.total ⟶ D.total} (hF : IsSymmetricMonoidalFunctor C D F)
    {z : (underlying C.proj : SSet.{u}) _⦋0⦌} (hz : C.IsUnitObject z)
    {z' : (underlying D.proj : SSet.{u}) _⦋0⦌} (hz' : D.IsUnitObject z') :
    Nonempty (hoObj ((underlyingFunctor hF).hom.app _ z) ≅ hoObj z') := by
  obtain ⟨i⟩ := nonempty_objColour_iso_unit hz
  obtain ⟨i'⟩ := nonempty_objColour_iso_unit hz'
  let Φ := colourFunctor (isOperatorCategory_homotopyIndex C) (isOperatorCategory_homotopyIndex D)
    (ofSymMon hF)
  exact ⟨(underlyingToColours D).preimageIso
    (((underlyingToColoursIso hF).app (Truncated.HomotopyCategory.mk z)).symm ≪≫ Φ.mapIso i ≪≫
      (Functor.Monoidal.εIso Φ).symm ≪≫ i'.symm)⟩

end InfinityCat.Operators
