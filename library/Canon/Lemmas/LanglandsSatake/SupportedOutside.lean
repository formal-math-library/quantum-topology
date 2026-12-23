import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.RestrictedPresentation
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedSupport
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactPlus

/-!
# Cohomology of complexes vanishing off a closed subset

If a complex of modules on `Y` restricts to zero on the open complement `D` of the range of a map
`f`, then the stalks of its cohomology sheaves vanish off that range.

## Main results

* `ClassicalLanglands.RelativeBimodule.isZero_stalkAb_homology_of_supportOutside`
-/

noncomputable section

universe w w' u

open CategoryTheory Limits TopologicalSpace DerivedCategory

namespace ClassicalLanglands.RelativeBimodule

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  [HasDerivedCategory.{w} (SheafOfModules.{u} R)] {D : Opens Y}
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (restrictSheafRing D R))]
  (hD : (D : Set Y) = (Set.range f)ᶜ)

include hD in
/-- The cohomology of a complex which vanishes off the image has zero stalks there. -/
theorem isZero_stalkAb_homology_of_supportOutside {A : DerivedCategory (SheafOfModules.{u} R)}
    (hA : supportOutside D R A) (i : ℤ) {y : Y} (hy : y ∉ Set.range f) :
    IsZero ((SheafOfModules.stalkAb R y).obj ((homologyFunctor _ i).obj A)) := by
  have h0 : IsZero ((restrictModules D R).obj ((homologyFunctor _ i).obj A)) :=
    ((homologyFunctor _ i).map_isZero hA).of_iso
      (((restrictModules D R).mapDerivedHomologyIso i).app _).symm
  have hy' : y ∈ D := hD.ge hy
  have : Subsingleton ((SheafOfModules.stalkAb (restrictSheafRing D R) ⟨y, hy'⟩).obj
      ((restrictModules D R).obj ((homologyFunctor _ i).obj A))) :=
    AddCommGrpCat.subsingleton_of_isZero ((SheafOfModules.stalkAb _ _).map_isZero h0)
  have hsub := (SixOperations.SheafRightQuotient.bijective_restrictStalkHom D
    ((homologyFunctor _ i).obj A) ⟨y, hy'⟩).2.subsingleton
  exact @AddCommGrpCat.isZero_of_subsingleton _ hsub

end ClassicalLanglands.RelativeBimodule
