import Canon.TensorCat.ModuleCategory
import Canon.TensorCat.Unitary

/-!
# Proper module categories

The laws of a unitary module category with a weaker positivity: `f† ≫ f = 0` only for `f = 0`. The
signs of the adjoints between isomorphic objects are not fixed by these laws
(`FurtherNotions.SignedCopies`).

## Main definitions

* `FurtherNotions.IsProperModuleCategory C M`: these laws.
-/

universe v₁ u₁ v₂ u₂

namespace FurtherNotions

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat DaggerCategory

/-- A dagger category `M` on which a `ℂ`-linear monoidal dagger category `C` acts is a **proper
module category** when it is a finite semisimple module category, `f† ≫ f = 0` only for `f = 0`, the
module product commutes with the daggers, and the constraints of the action are unitary. -/
class IsProperModuleCategory (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] (M : Type u₂) [Category.{v₂} M] [Preadditive M]
    [Linear ℂ M] [MonoidalLeftAction C M] [DaggerCategory M] : Prop
    extends IsModuleCategory ℂ C M where
  finite_semisimple : IsFiniteAbelian ℂ M ∧ IsSemisimple M
  eq_zero_of_dagger_comp_self {m m' : M} (f : m ⟶ m') (h : dagger f ≫ f = 0) : f = 0
  dagger_actionHom {c c' : C} {m m' : M} (f : c ⟶ c') (g : m ⟶ m') :
    dagger (f ⊙ₗₘ g) = dagger f ⊙ₗₘ dagger g
  dagger_actionAssocIso (c c' : C) (m : M) : dagger (αₗ c c' m).hom = (αₗ c c' m).inv
  dagger_actionUnitIso (m : M) : dagger (λₗ[C] m).hom = (λₗ[C] m).inv

end FurtherNotions
