import Canon.BraidRep.Basic
import Mathlib.Algebra.Algebra.Hom
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.Data.Complex.Basic

/-!
# The endomorphism algebras of the tensor powers of an object

The homomorphism from the endomorphisms of a tensor power of an object to those of the next power.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published2.TensorPowerTower

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] (A : C)

/-- The homomorphism `f ↦ 1_A ⊗ f` from the endomorphisms of a tensor power of `A` to those of the
next one. -/
def step (n : ℕ) : End (BraidRep.tensorPow A n) →ₐ[ℂ] End (BraidRep.tensorPow A (n + 1)) :=
  AlgHom.ofLinearMap
    { toFun := fun f => A ◁ f
      map_add' := fun _ _ => MonoidalPreadditive.whiskerLeft_add _ _
      map_smul' := fun r f => MonoidalLinear.whiskerLeft_smul A r f }
    (whiskerLeft_id _ _) fun _ _ => MonoidalCategory.whiskerLeft_comp _ _ _

end Published2.TensorPowerTower
