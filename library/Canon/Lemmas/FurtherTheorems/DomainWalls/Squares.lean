/-
The squares of algebras and module categories, with and without structure.
-/
import Canon.Lemmas.DefectTQFT.Walls.SemisimpleInclusion
import Canon.Lemmas.FurtherTheorems.DomainWalls.FrobeniusValues
import Canon.Lemmas.FurtherTheorems.DomainWalls.InducedEquality

/-!
# Forgetting Frobenius structures and module traces

* `FurtherTheorems.DomainWalls.exists_forgetFrobenius`: the pseudofunctor that forgets Frobenius
  structures.
* `FurtherTheorems.DomainWalls.exists_forgetTrace`: the pseudofunctor that forgets module traces.
* `FurtherTheorems.DomainWalls.exists_squares`: the restrictions of right modules and of the inclusion
  of a component commute with them.
-/

universe w v₁ u₁ v u

open CategoryTheory MonoidalCategory Limits MonObj ComonObj TensorCat DefectTQFT

namespace FurtherTheorems.DomainWalls

open DefectTQFT.Walls

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- A finite semisimple module category is determined by the linear module category. -/
theorem toLinearModuleCat_injective : Function.Injective
    (SemisimpleModuleCategory.toLinearModuleCat :
      SemisimpleModuleCategory.{w, v₁, u₁} k C → _) := by
  rintro ⟨M, _, _⟩ ⟨N, _, _⟩ rfl
  rfl

section

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- Forgetting a module trace is a pseudofunctor that restricts the identity of module
categories. -/
theorem exists_forgetTrace :
    ∃ G : Pseudofunctor (TracedModuleCategoryBicat.{w, v₁, u₁} k C)
      (ModuleCategoryBicat.{w, v₁, u₁} k C),
      IsRestriction G (Pseudofunctor.id (LinearModuleCat.{w, v₁, u₁} k C)) :=
  ⟨(reindex (g := SemisimpleModuleCategory.toLinearModuleCat)
    (TracedModuleCategory.toSemisimpleModuleCategory (k := k) (C := C))).toPseudofunctor, rfl⟩

end

variable [MonoidalPreadditive C]

omit k [Field k] [Linear k C] in
/-- A semisimple algebra is determined by the algebra. -/
theorem toAlgebraBicat_injective :
    Function.Injective (SemisimpleAlgebra.toAlgebraBicat : SemisimpleAlgebra C → _) := by
  rintro ⟨M, _⟩ ⟨N, _⟩ rfl
  rfl

variable [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- Δ-separable symmetric Frobenius algebras are semisimple, so that forgetting the structure is a
pseudofunctor that restricts the identity of algebras. -/
theorem exists_forgetFrobenius [IsMultifusion k C] :
    ∃ F : Pseudofunctor (FrobeniusAlgebraBicat C) (SemisimpleAlgebraBicat C),
      IsRestriction F (Pseudofunctor.id (AlgebraBicat C)) :=
  ⟨(reindex (g := SemisimpleAlgebra.toAlgebraBicat) (fun F : SymmetricFrobeniusAlgebra C =>
    SemisimpleAlgebra.mk F.toAlgebraBicat (ModuleMorita.isSemisimple_of_isSeparableAlgebra k
      (isSeparableAlgebra_of_comul_mul F.isDeltaSeparableSymmetric.comul_mul)))).toPseudofunctor,
    rfl⟩

variable [IsAlgClosed k] [CharZero k]

/-- The restrictions of right modules and of the inclusion of a spherical fusion component with the
restricted pivotal structure form two commuting squares with the pseudofunctors that forget Frobenius
structures and module traces. -/
theorem exists_squares [IsMultifusion k C] (hC : MonoidalCategory.IsIndecomposable C)
    {U : C} (R : Retract U (𝟙_ C)) [Simple U] :
    let W := (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory
    ∀ [RightRigidCategory W] [PivotalCategoryB W]
      [∀ X : W, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
      [∀ X : W, PreservesColimitsOfSize.{0, 0} (tensorRight X)] [IsSphericalFusion k W],
      IsRestrictedPivotal R →
      ∃ (i : Pseudofunctor (SemisimpleAlgebraBicat W) (ModuleCategoryBicat.{w, v, max u v} k W))
        (ii : Pseudofunctor (SemisimpleAlgebraBicat W) (SemisimpleAlgebraBicat C))
        (iii : Pseudofunctor (FrobeniusAlgebraBicat W)
          (TracedModuleCategoryBicat.{w, v, max u v} k W))
        (iv : Pseudofunctor (FrobeniusAlgebraBicat W) (FrobeniusAlgebraBicat C))
        (forgetW : Pseudofunctor (FrobeniusAlgebraBicat W) (SemisimpleAlgebraBicat W))
        (forgetC : Pseudofunctor (FrobeniusAlgebraBicat C) (SemisimpleAlgebraBicat C))
        (incl : Pseudofunctor (TracedModuleCategoryBicat.{w, v, max u v} k W)
          (ModuleCategoryBicat.{w, v, max u v} k W)),
        (IsBicategoryEquivalence i ∧ IsRestriction i (rightModules (C := W) k)) ∧
        (IsBicategoryEquivalence ii ∧ IsRestriction ii (includedAlgebras R)) ∧
        (IsBicategoryEquivalence iii ∧ IsRestriction iii (rightModules (C := W) k) ∧
        ∀ F : SymmetricFrobeniusAlgebra W, letI := F.frobenius
          ∃ (h : IsFiniteAbelian k (RightMod F.obj)) (h' : IsSemisimple (RightMod F.obj))
            (Θ : ModuleTrace k W (RightMod F.obj)),
            iii.obj F = (⟨⟨(rightModules (C := W) k).obj ⟨.mk F.obj⟩, h, h'⟩, Θ⟩ :
              TracedModuleCategory k W) ∧
            ∀ (N : RightMod F.obj) (f : N ⟶ N),
              Θ.tr N f • 𝟙 (𝟙_ W) = PivotalCategoryB.leftTrace f.1) ∧
        (IsBicategoryEquivalence iv ∧ IsRestriction iv (includedAlgebras R) ∧
        ∀ F : SymmetricFrobeniusAlgebra W, letI := F.frobenius
          ∃ (a : FrobeniusObj F.obj.obj) (h : IsDeltaSeparableSymmetric F.obj.obj),
            iv.obj F = (⟨F.obj.obj, h⟩ : SymmetricFrobeniusAlgebra C) ∧
            a.mul = μ[F.obj].hom ∧ a.one = R.r ≫ η[F.obj].hom ∧
            a.comul = Δ[F.obj].hom ∧ a.counit = ε[F.obj].hom ≫ R.i) ∧
        IsRestriction forgetW (Pseudofunctor.id (AlgebraBicat W)) ∧
        IsRestriction forgetC (Pseudofunctor.id (AlgebraBicat C)) ∧
        IsRestriction incl (Pseudofunctor.id (LinearModuleCat.{w, v, max u v} k W)) ∧
        forgetW.comp i = iii.comp incl ∧ forgetW.comp ii = iv.comp forgetC := by
  intro W _ _ _ _ _ hR
  obtain ⟨iii, hiii⟩ := exists_frobeniusRightModules k (C := W)
  obtain ⟨iv, hiv⟩ := exists_includedFrobenius k hC R hR
  obtain ⟨forgetW, hfW⟩ := exists_forgetFrobenius k (C := W)
  obtain ⟨forgetC, hfC⟩ := exists_forgetFrobenius k (C := C)
  obtain ⟨incl, hin⟩ := exists_forgetTrace k (C := W)
  exact ⟨semisimpleRightModules k, includedSemisimple k R, iii, iv, forgetW, forgetC, incl,
    ⟨semisimpleRightModules_isBiequivalence k, semisimpleRightModules_comp_forget k⟩,
    ⟨isBicategoryEquivalence_includedSemisimple k R hC, includedSemisimple_comp_forget k R⟩,
    hiii, hiv, hfW, hfC, hin,
    comp_eq_comp_of_isRestriction (toLinearModuleCat_injective k)
      (semisimpleRightModules_comp_forget k) hiii.2.1 hfW hin,
    comp_eq_comp_of_isRestriction toAlgebraBicat_injective
      (includedSemisimple_comp_forget k R) hiv.2.1 hfW hfC⟩

end FurtherTheorems.DomainWalls
