/-
Semisimple algebras and finite semisimple module categories.
-/
import Canon.DefectTQFT.Bicategory.Equivalence
import Canon.DefectTQFT.Bicategory.Restriction
import Canon.Lemmas.DefectTQFT.Walls.ModuleMorita.Biequivalence

/-!
# Right modules of semisimple algebras

* `FurtherTheorems.DomainWalls.exists_semisimpleRightModules`: over a fusion category, right modules
  are an equivalence of bicategories from semisimple algebras, bimodules and their morphisms to
  finite semisimple module categories.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits TensorCat DefectTQFT

namespace FurtherTheorems.DomainWalls

open DefectTQFT.Walls

/-- Over a fusion category `C`, right modules are an equivalence of bicategories from semisimple
algebras in `C`, their bimodules and bimodule morphisms to finite semisimple `C`-module categories,
module functors and module transformations. -/
theorem exists_semisimpleRightModules (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] [IsFusion k C] :
    ∃ P : Pseudofunctor (SemisimpleAlgebraBicat C) (ModuleCategoryBicat.{w, v, max u v} k C),
      IsBicategoryEquivalence P ∧ IsRestriction P (rightModules C k) :=
  ⟨semisimpleRightModules k, semisimpleRightModules_isBiequivalence k,
    semisimpleRightModules_comp_forget k⟩

end FurtherTheorems.DomainWalls
