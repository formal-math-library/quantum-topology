import Canon.ClassicalLanglands.DModule.BidifferentialBimodule
import Canon.ClassicalLanglands.DModule.ExternalTensor
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.SheafTensorOnSheaves
import Mathlib.Algebra.Homology.Single
import Mathlib.CategoryTheory.Products.Basic

/-!
# The tensor product over the functions of a pair of D-modules

On one scheme two D-modules give the module of pairs of their sections, tensored with the
bidifferential operators: their tensor product over the functions, with vector fields acting by
the Leibniz rule.

## Main definitions

* `LanglandsSatake.tensorModules`: `(M, N) ↦ M ⊗_O N`, on pairs.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry
  HomologicalComplex ClassicalLanglands

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- The tensor product over the functions of two D-modules on one scheme. -/
abbrev tensorModules :
    SheafOfModules.{u} (differentialOperatorSheaf X) ×
      SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf X) :=
  (single _ (ComplexShape.up ℤ) 0).prod (single _ (ComplexShape.up ℤ) 0) ⋙ externalTensor X ⋙
    HomologicalComplex.eval _ (ComplexShape.up ℤ) 0 ⋙
      (bidifferentialBimodule X).sheafTensorOnSheaves

end LanglandsSatake

end
