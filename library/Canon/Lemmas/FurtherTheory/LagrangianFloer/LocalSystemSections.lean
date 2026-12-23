/-
Sections of the local system of a double cover.
-/
import Canon.FurtherTheory.LagrangianFloer.VanishingCycles

/-!
# Sections of the local system of a double cover

Odd functions on a double cover are sections of its local system, and maps of the local system to
complexes of sheaves are determined by their values on these sections.

## Main definitions

* `FurtherTheory.LagrangianFloer.localSection`: the section of an odd function.
-/

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace FurtherTheory.LagrangianFloer

variable {k : Type} [CommRing k] {U Q : Type} [TopologicalSpace U] [TopologicalSpace Q] {p : Q → U}
  {hp : IsDoubleCovering p}

variable (k hp) in
/-- The section of the local system of a double cover given by an odd function. -/
def localSection (V : Opens (TopCat.of U)) :
    oddFunctions k hp V →ₗ[k] ((localSystem k hp).X 0).presheaf.obj (op V) :=
  ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 ((presheafToSheaf _ _).obj
    (oddFunctionPresheaf k hp))).inv.hom.app (op V)).hom ∘ₗ
      ((toSheafify (Opens.grothendieckTopology (TopCat.of U)) (oddFunctionPresheaf k hp)).app
        (op V)).hom

/-- Maps from the local system are equal if they agree on the sections given by odd functions. -/
theorem localSystem_hom_ext {D : SheafComplex k (TopCat.of U)} {a b : localSystem k hp ⟶ D}
    (h : ∀ (V : Opens (TopCat.of U)) (s : oddFunctions k hp V),
      (a.f 0).hom.app (op V) (localSection k hp V s) =
        (b.f 0).hom.app (op V) (localSection k hp V s)) : a = b := by
  refine HomologicalComplex.from_single_hom_ext (((HomologicalComplex.singleObjXSelf
    (ComplexShape.up ℤ) 0 ((presheafToSheaf _ _).obj
    (oddFunctionPresheaf k hp))).cancel_iso_inv_left _ _).1 (CategoryTheory.Sheaf.hom_ext
      (sheafify_hom_ext _ _ _ (D.X 0).property ?_)))
  ext V s
  exact h V.unop s

end FurtherTheory.LagrangianFloer

end
