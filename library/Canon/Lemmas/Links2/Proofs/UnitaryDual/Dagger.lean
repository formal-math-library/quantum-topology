import Canon.Lemmas.TensorCat.UnitaryDual
import Canon.Published2.UnitaryDual.Dagger

/-!
# The unitary dual category of the proofs

The proofs use the unitary module functors from a module category over a C*-fusion category to
itself, with the opposite order of composition, and a dagger on them.  They are the objects of the
official unitary dual category, and the two daggers have the same components.

## Main results

* `Published2.Links.UnitaryDual.unitaryModuleEnd_eq`: the objects agree.
* `Published2.Links.UnitaryDual.isDaggerFunctor_unmop`: the daggers agree.
-/

universe v₁ v₂ u₁ u₂

namespace Published2.Links.UnitaryDual

open CategoryTheory MonoidalCategory TensorCat TensorCat.DaggerCategory

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M]
  [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M] [TensorCat.DaggerCategory M]

/-- The unitary module functors of the proofs are the official ones, for every monoidal category
acting on a category with a dagger. -/
theorem unitaryModuleEnd_eq :
    TensorCat.unitaryModuleEnd C M = Published2.UnitaryDual.unitaryModuleEnd C M :=
  rfl

/-- The dagger on the unitary module functors with the opposite order of composition is the official
one, for every C*-module category over a C*-fusion category: the functor that forgets the order of
composition commutes with the two daggers. -/
theorem isDaggerFunctor_unmop [Preadditive C] [Linear ℂ C] [IsFusion ℂ C]
    [TensorCat.DaggerCategory C] [IsCStarFusion C] [IsCStarModuleCategory C M] :
    letI := oppositeUnitaryModuleEndDagger C M
    letI := Published2.UnitaryDual.daggerCategory C (M := M)
      (fun c _ _ f => IsUnitaryModuleCategory.dagger_actionHomRight c f)
    IsDaggerFunctor ((Published2.UnitaryDual.unitaryModuleEnd C M).lift
      ((oppositeUnitaryModuleEnd C M).ι ⋙ unmopFunctor (ModuleEnd ℂ C M)) fun F => F.property) :=
  fun _ _ _ => rfl

end Published2.Links.UnitaryDual
