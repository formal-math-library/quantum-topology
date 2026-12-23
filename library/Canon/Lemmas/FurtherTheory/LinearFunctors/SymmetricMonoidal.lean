import Canon.Lemmas.FurtherTheory.ExteriorProduct.Extension
import Canon.Lemmas.FurtherTheory.LinearFunctors.Action

/-!
# Linear endofunctors of a symmetric monoidal infinity-category

An endofunctor of a symmetric monoidal infinity-category `C` that is linear over `T`, acting through
a symmetric monoidal functor `m`, is on objects a functor `φ` with `φ (m t ⊗ x) = m t ⊗ φ x`.

## Main results

* `FurtherTheory.exists_areNaturallyEquivalent_of_isLinearFunctor_associative`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace FurtherTheory

/-- **Linear endofunctors of `C` through a symmetric monoidal functor `m : T ⟶ C`.**  On objects of
`C` such a functor is some `φ` with `φ (m t ⊗ x) = m t ⊗ φ x`, naturally, and `φ` preserves small
colimits if the underlying functor does. -/
theorem exists_areNaturallyEquivalent_of_isLinearFunctor_associative {C T : SSet.{u}}
    {qC : C ⟶ NFin.{u}} {qT : T ⟶ NFin.{u}} [hC : IsSymmetricMonoidal qC] [IsSymmetricMonoidal qT]
    {m : T ⟶ C} (hm : IsSymMonFunctor qT qC m)
    {F : leftModuleOfFunctor (associativeMonoidal qC) (associativeFunctor m hm.1) ⟶
      leftModuleOfFunctor (associativeMonoidal qC) (associativeFunctor m hm.1)}
    (hF : IsLinearFunctor (associativeMonoidal qT)
      (leftModuleOfFunctor.toAlgebra (associativeMonoidal qC) (associativeFunctor m hm.1))
      (leftModuleOfFunctor.toAlgebra (associativeMonoidal qC) (associativeFunctor m hm.1)) F)
    {S : (tensoredUnderlying (associativeMonoidal qT) (leftModuleOfFunctor.toAlgebra
      (associativeMonoidal qC) (associativeFunctor m hm.1)) : SSet.{u}) ⟶ underlying qC}
    (hS : S ≫ (underlying qC).ι = (tensoredUnderlying _ _).ι ≫
      leftModuleOfFunctor.source _ _ ≫ Limits.pullback.fst _ _)
    {μ : (underlying qC : SSet.{u}) ⊗ (underlying qC : SSet.{u}) ⟶ underlying qC}
    (hμ : SymmetricMonoidalInfinityCategory.IsTensorProduct ⟨C, qC, hC⟩ μ) :
    ∃ φ : (underlying qC : SSet.{u}) ⟶ underlying qC,
      (SSet.PreservesSmallColimits.{w} hF.underlying → SSet.PreservesSmallColimits.{w} φ) ∧
        AreNaturallyEquivalent (hF.underlying ≫ S) (S ≫ φ) ∧
        AreNaturallyEquivalent ((fibreMap m hm.1 (NFin.pt 1) ⊗ₘ 𝟙 _) ≫ μ ≫ φ)
          ((fibreMap m hm.1 (NFin.pt 1) ⊗ₘ φ) ≫ μ) := by
  have := isIso_associativeUnderlying qC
  have := isIso_associativeUnderlying qT
  have hα := ExteriorProduct.isEquivalence_associativeUnderlying qC
  obtain ⟨_, _, -⟩ := id hα
  have hα' : InfinityCat.IsEquivalence (inv (associativeUnderlying qC)) := isEquivalence_of_isIso _
  have hm' : IsMonoidalFunctor (associativeMonoidal qT) (associativeMonoidal qC)
    (associativeFunctor m hm.1) := ZeroTensor.isMonoidalFunctor_lift hm
  have h₁ : (deltaUnderlying 1 (associativeMonoidal qC)).ι ≫ Limits.pullback.fst _ _ =
    associativeUnderlying qC ≫ (underlying qC).ι := (Subcomplex.lift_ι _ _).symm
  obtain rfl : S = ModuleAlong.fibreSource hm'.1 0 ≫ associativeUnderlying qC :=
    (cancel_mono (underlying qC).ι).1 (hS.trans
      ((congrArg (· ≫ Limits.pullback.fst _ _) (ModuleAlong.fibreSource_ι hm'.1 0).symm).trans
        (congrArg (ModuleAlong.fibreSource hm'.1 0 ≫ ·) h₁)))
  obtain ⟨φ, hφ, e, e'⟩ := exists_areNaturallyEquivalent_of_isLinearFunctor.{w}
    (isDeltaMonoidal_associativeMonoidal qT) hm' hF (ModuleAlong.fibreSource_ι hm'.1 0)
    hμ.isMonoidalProduct
  refine ⟨inv (associativeUnderlying qC) ≫ φ ≫ associativeUnderlying qC, fun h =>
    PresentableObj.preservesSmallColimits_comp hα'.preservesSmallColimits
      (PresentableObj.preservesSmallColimits_comp (hφ h) hα.preservesSmallColimits), ?_, ?_⟩
  · exact (congrArg (fun ψ => AreNaturallyEquivalent _ (ModuleAlong.fibreSource hm'.1 0 ≫ ψ))
      (IsIso.hom_inv_id_assoc (associativeUnderlying qC) (φ ≫ associativeUnderlying qC))).mpr
        (e.comp_right (associativeUnderlying qC))
  · have e'' := (e'.comp_left (inv (associativeUnderlying qT) ⊗ₘ
      inv (associativeUnderlying qC))).comp_right (associativeUnderlying qC)
    simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, IsIso.inv_hom_id, Category.comp_id,
      Category.id_comp, ExteriorProduct.fibreMap_associativeFunctor, IsIso.inv_hom_id_assoc] at e''
    exact e''

end FurtherTheory
