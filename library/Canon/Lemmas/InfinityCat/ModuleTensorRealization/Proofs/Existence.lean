import Canon.Bridge.Proofs.InfinityCat.LinearTransform.ExistenceOfDualisables
import Canon.Lemmas.InfinityCat.BarExistence.Proofs.Existence
import Canon.Lemmas.InfinityCat.ModuleTensorRealization.Proofs.RightAction

/-!
# The bar construction of two presentable modules exists

Let `N` and `M` be presentable infinity-categories tensored over the presentably symmetric monoidal
infinity-category `V`. The monoidal infinity-category underlying `V` acts on them from the left and
from the right, by functors that preserve small colimits in each variable, so the two-sided bar
construction `[n] ↦ M ⊗ Vⁿ ⊗ N` exists.

## Main results

* `InfinityCat.BarRealization.isCocontinuouslyTensored_left` and
  `InfinityCat.BarRealization.isCocontinuouslyTensored_right`: the actions.
* `InfinityCat.BarRealization.exists_isBarConstruction_of_modules`: the bar construction.

See more: Lurie, *Higher Algebra*, Section 4.8.4.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet Limits
open FurtherTheory

namespace InfinityCat.BarRealization

variable {V N M : SSet.{w + 1}} {q : V ⟶ NFin.{w + 1}} {sN : N ⟶ NMarked.{w + 1} Unit} {rN : N ⟶ V}
  {sM : M ⟶ NMarked.{w + 1} Unit} {rM : M ⟶ V}

/-- The tensor product of a presentably symmetric monoidal infinity-category, read over `N(Δᵒᵖ)`,
preserves small colimits in each variable. -/
theorem preservesColimitsInEachVariable_of_isMonoidalProduct
    (hq : ∃ h, SymmetricMonoidalInfinityCategory.IsPresentablySymmetricMonoidal.{w} ⟨V, q, h⟩)
    {T : (deltaUnderlying 1 (associativeMonoidal q) : SSet.{w + 1}) ⊗
      (deltaUnderlying 1 (associativeMonoidal q) : SSet.{w + 1}) ⟶
        deltaUnderlying 1 (associativeMonoidal q)}
    (hT : IsMonoidalProduct (associativeMonoidal q) T) :
    PreservesColimitsInEachVariable.{w} T := by
  obtain ⟨h, hq⟩ := hq
  obtain ⟨_, P, hp, hP, hPc⟩ := hq.exists_product
  exact hPc.of_areNaturallyEquivalent (fun _ hK => hp.hasColimitsOfShape hK)
    (FoundationalLemmas.MonoidalTensor.areNaturallyEquivalent_of_isMonoidalProduct hP hT)

/-- A presentable module is cocontinuously tensored from the left. -/
theorem isCocontinuouslyTensored_left
    (hq : ∃ h, SymmetricMonoidalInfinityCategory.IsPresentablySymmetricMonoidal.{w} ⟨V, q, h⟩)
    (hN : IsPresentableCommutativeModule.{w} q sN rN) :
    IsCocontinuouslyTensored.{w} (associativeMonoidal q)
      (commutativeModuleRestrictionToMonoidal q sN rN hN.1.comp_eq) where
  tensored := hN.2.1
  hasSmallColimits_acting := by
    obtain ⟨h, hq⟩ := hq
    obtain ⟨_, P, hp, -⟩ := hq.exists_product
    exact hp.1
  hasSmallColimits := hN.2.2.1.choose_spec.1
  product := fun _ => preservesColimitsInEachVariable_of_isMonoidalProduct hq
  action := hN.2.2.2

/-- A presentable module is cocontinuously tensored from the right. -/
theorem isCocontinuouslyTensored_right
    (hq : ∃ h, SymmetricMonoidalInfinityCategory.IsPresentablySymmetricMonoidal.{w} ⟨V, q, h⟩)
    (hM : IsPresentableCommutativeModule.{w} q sM rM) :
    IsCocontinuouslyTensored.{w} (reversedMonoidal (associativeMonoidal q))
      (rightRestrictionToMonoidal q sM rM hM.1.comp_eq) := by
  have hl := isCocontinuouslyTensored_left hq hM
  obtain ⟨h₁, h₂⟩ := RightTensored.hasSmallColimits_reversedMonoidal hM.2.1.isDeltaMonoidal
    hl.hasSmallColimits_acting hl.product
  have hr := FurtherNotions.isLeftTensored_right hM.1
  refine ⟨hr, h₁, ?_, h₂, fun T hT => ?_⟩
  · obtain ⟨T, hT⟩ := exists_isActionFunctor_of_isLeftTensored hr
    obtain ⟨-, e, -⟩ := exists_isActionFunctor_of_right hM.1 hT
    obtain ⟨_, hp⟩ := hM.2.2.1
    have := hr.isCoCartesianFibration.1
    have := quasicategory_nDelta_one.{w + 1}
    have : Quasicategory (tensoredUnderlying (reversedMonoidal (associativeMonoidal q))
      (rightRestrictionToMonoidal q sM rM hM.1.comp_eq) : SSet.{w + 1}) := quasicategory_fibre _ _
    exact exists_isColimitCocone_of_iso e.symm hp.1
  · obtain ⟨a, e, h⟩ := exists_isActionFunctor_of_right hM.1 hT
    have h' := (hl.action _ h).conj a e e.symm
    convert h' using 1
    simp

/-- **The bar construction of two presentable modules exists.** Let `N` and `M` be presentable
infinity-categories tensored over the presentably symmetric monoidal infinity-category `V`. Then
there is a simplicial object `[n] ↦ M ⊗ Vⁿ ⊗ N` of `Cat_∞(𝒦)`. -/
theorem exists_isBarConstruction_of_modules
    (hq : ∃ h, SymmetricMonoidalInfinityCategory.IsPresentablySymmetricMonoidal.{w} ⟨V, q, h⟩)
    (hN : IsPresentableCommutativeModule.{w} q sN rN)
    (hM : IsPresentableCommutativeModule.{w} q sM rM) :
    ∃ (B : SSet.uliftFunctor.{w + 2, w + 1}.obj (NDelta.{w + 1} 1) ⟶
        (cocompleteCategories.{w, w + 1} : SSet.{w + 2}))
      (θ : pullback (rightRestrictionToMonoidal q sM rM hM.1.comp_eq)
        (commutativeModuleRestrictionToMonoidal q sN rN hN.1.comp_eq) ⟶
          catElements (B ≫ cocompleteCategories.{w, w + 1}.ι)),
      IsBarConstruction.{w} (associativeMonoidal q) _ _ IsCocompleteCategory.{w} _ θ := by
  have hr := isCocontinuouslyTensored_right hq hM
  refine BarExistence.exists_isBarConstruction hr (isCocontinuouslyTensored_left hq hN) ?_ ?_
    hN.2.2.1
  · obtain ⟨h, hq⟩ := hq
    obtain ⟨h, P, hp, -⟩ := hq.exists_product
    exact ⟨h, hp⟩
  · obtain ⟨e⟩ := nonempty_tensoredUnderlying_iso hM.1.comp_eq
    obtain ⟨_, hp⟩ := hM.2.2.1
    have := quasicategory_of_iso e.symm
    exact ⟨this, (isEquivalence_of_isIso e.hom).isPresentable_iff.2 hp⟩

end InfinityCat.BarRealization
