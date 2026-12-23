/-
Evaluation at the unit of module modifications out of the regular module.
-/
import Canon.HigherFusion.FusionTwo.ModuleBicategory
import Canon.Lemmas.HigherFusion.FusionTwo.Module.EvaluationUnit

/-!
# Evaluation of module transformations at an object

The component at an object is a functor on module transformations. Out of the regular module it
is fully faithful at the unit, since a 2-morphism there extends in exactly one way to a module
modification.

* `HigherFusion.ModuleTwoFunctor.evalFunctor`: the component at an object, as a functor.
* `HigherFusion.ModuleTwoFunctor.evalFunctor_faithful`, `HigherFusion.ModuleTwoFunctor.evalFunctor_full`:
  it is fully faithful at the unit of the regular module.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion.ModuleTwoFunctor

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]

/-- The component at an object, as a functor of module transformations. -/
@[simps]
def evalFunctor {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N}
    (F G : ModuleTwoFunctor A B) (m : M) : (F ⟶ G) ⥤ (F.obj m ⟶ G.obj m) where
  obj θ := θ.trans.app m
  map Γ := Γ.1.as.app m

variable {B : ModuleTwoCategory MC N} {F G : ModuleTwoFunctor (ModuleTwoCategory.regular MC) B}

/-- The right unitor is an equivalence in `C`. -/
theorem isEquivalence_rApp (c : C) : IsEquivalence (MC.tensorUnit.rApp c) :=
  isEquivalence_app MC.tensorUnit.rightUnitor c

/-- A module modification out of the regular module is determined by its component at the
unit. -/
instance evalFunctor_faithful : (evalFunctor F G MC.tensorUnit.unit).Faithful where
  map_injective {θ φ Γ Δ} h := by
    obtain ⟨Γ', -, hu⟩ := existsUnique_isModuleModification (θ := θ) (φ := φ)
      (Δ.1.as.app MC.tensorUnit.unit)
    exact Subtype.ext ((hu Γ.1 ⟨Γ.2, h⟩).trans (hu Δ.1 ⟨Δ.2, rfl⟩).symm)

/-- Every 2-morphism between components at the unit extends to a module modification out of the
regular module. -/
instance evalFunctor_full : (evalFunctor F G MC.tensorUnit.unit).Full where
  map_surjective {θ φ} y := by
    obtain ⟨Γ, ⟨hΓ, hy⟩, -⟩ := existsUnique_isModuleModification (θ := θ) (φ := φ) y
    exact ⟨⟨Γ, hΓ⟩, hy⟩

end HigherFusion.ModuleTwoFunctor
