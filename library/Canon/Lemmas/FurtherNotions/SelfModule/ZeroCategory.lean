import Canon.Lemmas.FurtherTheory.ZeroTensor
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.Stable.Additive.ZeroObject
import Canon.Lemmas.FurtherNotions.SelfModule.FunctorColimits
import Canon.Lemmas.FurtherNotions.SelfModule.TerminalAlgebra

/-!
# The zero category as a module

Every symmetric monoidal infinity-category acts on the zero category, through the functor to the
terminal symmetric monoidal infinity-category.  This is a stable module in presentable
infinity-categories, and every module has a linear functor to it.

## Main results

* `FurtherNotions.isPresentableStable_zero`
* `FurtherNotions.isZero_functorModule_zero`
* `FurtherNotions.exists_linear_zero`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherNotions

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- The functor to the terminal symmetric monoidal infinity-category. -/
theorem isSymMonFunctor_toTerminal (q : V ⟶ NFin.{u}) : IsSymMonFunctor q (𝟙 NFin.{u}) q :=
  ⟨Category.comp_id _, fun _ _ => isCoCartesianEdge_of_isIso _ _⟩

/-- The zero category is a stable module in presentable infinity-categories. -/
theorem isPresentableStable_zero (hq : IsSymmetricMonoidal q) :
    IsPresentableCommutativeModule.{w} q (functorModule.toBase (𝟙 NFin.{u}) q)
        (functorModule.toAlgebra (𝟙 NFin.{u}) q) ∧
      IsStableCategory (fibre (functorModule.toBase (𝟙 NFin.{u}) q) (NMarked.pt 0) : SSet.{u}) := by
  have h := FurtherTheory.ZeroTensor.isPresentablyStableSymmetricMonoidal_id.{w, u}
  exact (isPresentableStable_functorModule_iff hq h.1 (isSymMonFunctor_toTerminal q)).2
    ⟨h.2, FurtherTheory.ZeroTensor.preservesSmallColimits_of_isTerminal
      (FurtherTheory.ZeroTensor.isTerminalFibre _ _) _⟩

/-- The objects of the zero category are zero. -/
theorem isZero_functorModule_zero (hq : IsSymmetricMonoidal q)
    (X : hoFunctor.obj (fibre (functorModule.toBase (𝟙 NFin.{u}) q) (NMarked.pt 0) : SSet.{u})) :
    IsZero X := by
  have := isEquivalence_hoFunctor_map (isEquivalence_functorModuleFamily_zero hq inferInstance
    (isSymMonFunctor_toTerminal q))
  exact .of_full_of_faithful_of_isZero
    (hoFunctor.map (functorModuleFamily (𝟙 NFin) q 0)).toFunctor X
    (isZero_hoObj (isZeroVertex_of_isTerminal
      (FurtherTheory.ZeroTensor.isTerminalFibre (𝟙 NFin.{u}) (NFin.pt 1)) _))

/-- Every module has a linear functor to the zero category. -/
theorem exists_linear_zero {M : SSet.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
    (h : IsCommutativeModule q s r) :
    ∃ G : M ⟶ functorModule (𝟙 NFin.{u}) q,
      G ≫ lift (functorModule.toBase (𝟙 NFin) q) (functorModule.toAlgebra (𝟙 NFin) q) =
        lift s r := by
  have sq := isPullback_functorModule_of_isIso (qB := 𝟙 NFin.{u}) (Category.comp_id q)
  exact ⟨sq.lift r s h.comp_eq, by rw [comp_lift, sq.lift_fst, sq.lift_snd]⟩

end FurtherNotions
