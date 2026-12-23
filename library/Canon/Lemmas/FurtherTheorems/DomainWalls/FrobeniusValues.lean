/-
The values of the pseudofunctors on Frobenius algebras.
-/
import Canon.DefectTQFT.Bicategory.Restriction
import Canon.Lemmas.DefectTQFT.Walls.FrobeniusInclusion

/-!
# Right modules and inclusion of Frobenius algebras, with their values

* `FurtherTheorems.DomainWalls.exists_frobeniusRightModules`: right modules of Frobenius algebras with
  the left trace, an equivalence of bicategories for a spherical fusion category.
* `FurtherTheorems.DomainWalls.exists_includedFrobenius`: the inclusion of the Frobenius algebras of a
  component, an equivalence of bicategories in the indecomposable case.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits MonObj ComonObj TensorCat DefectTQFT

namespace FurtherTheorems.DomainWalls

open DefectTQFT.Walls

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- Over a spherical fusion category, right modules with the left trace of the underlying morphisms
give an equivalence from Δ-separable symmetric Frobenius algebras to module categories with a
trace. -/
theorem exists_frobeniusRightModules [IsSphericalFusion k C] :
    ∃ P : Pseudofunctor (FrobeniusAlgebraBicat C) (TracedModuleCategoryBicat.{w, v, max u v} k C),
      IsBicategoryEquivalence P ∧ IsRestriction P (rightModules C k) ∧
      ∀ F : SymmetricFrobeniusAlgebra C,
        ∃ (h : IsFiniteAbelian k (RightMod F.obj)) (h' : IsSemisimple (RightMod F.obj))
          (Θ : ModuleTrace k C (RightMod F.obj)),
          P.obj F = (⟨⟨(rightModules C k).obj ⟨.mk F.obj⟩, h, h'⟩, Θ⟩ :
            TracedModuleCategory k C) ∧
          ∀ (N : RightMod F.obj) (f : N ⟶ N),
            Θ.tr N f • 𝟙 (𝟙_ C) = PivotalCategoryB.leftTrace f.1 :=
  ⟨frobeniusRightModules k, frobeniusRightModules_isBiequivalence k,
    frobeniusRightModules_comp_forget k, fun F =>
      have h := isSeparableAlgebra_of_comul_mul F.isDeltaSeparableSymmetric.comul_mul
      ⟨RightMod.isFiniteAbelian_of_isSeparableAlgebra k h,
        RightMod.isSemisimple_of_isSeparableAlgebra k h,
        (exists_moduleTrace_rightMod k F.isDeltaSeparableSymmetric).choose, rfl,
        (exists_moduleTrace_rightMod k F.isDeltaSeparableSymmetric).choose_spec⟩⟩

/-- In an indecomposable multifusion category, including the Δ-separable symmetric Frobenius
algebras of a spherical fusion component with the restricted pivotal structure is an equivalence of
bicategories. -/
theorem exists_includedFrobenius [IsMultifusion k C] (hC : MonoidalCategory.IsIndecomposable C)
    {U : C} (R : Retract U (𝟙_ C)) [Simple U] :
    let W := (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory
    ∀ [RightRigidCategory W] [PivotalCategoryB W]
      [∀ X : W, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
      [∀ X : W, PreservesColimitsOfSize.{0, 0} (tensorRight X)] [IsSphericalFusion k W],
      IsRestrictedPivotal R →
      ∃ P : Pseudofunctor (FrobeniusAlgebraBicat W) (FrobeniusAlgebraBicat C),
        IsBicategoryEquivalence P ∧ IsRestriction P (includedAlgebras R) ∧
        ∀ F : SymmetricFrobeniusAlgebra W, letI := F.frobenius
          ∃ (a : FrobeniusObj F.obj.obj) (h : IsDeltaSeparableSymmetric F.obj.obj),
            P.obj F = (⟨F.obj.obj, h⟩ : SymmetricFrobeniusAlgebra C) ∧
            a.mul = μ[F.obj].hom ∧ a.one = R.r ≫ η[F.obj].hom ∧
            a.comul = Δ[F.obj].hom ∧ a.counit = ε[F.obj].hom ≫ R.i := by
  intro W _ _ _ _ _ hR
  exact ⟨includedFrobeniusBicat R hR, isBicategoryEquivalence_includedFrobeniusBicat k R hR hC,
    includedFrobeniusBicat_comp_forget R hR, fun F =>
      ⟨includedFrobenius R F.obj, isDeltaSeparableSymmetric_includedFrobenius R hR F.obj
        F.isDeltaSeparableSymmetric, rfl, Category.id_comp _, rfl, rfl, rfl⟩⟩

end FurtherTheorems.DomainWalls
