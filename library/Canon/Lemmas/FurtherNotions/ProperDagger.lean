import Canon.Lemmas.TensorCat.Unitary

/-!
# Proper monoidal daggers

The laws of a unitary fusion category with a weaker positivity: `f† ≫ f = 0` only for `f = 0`, the
dagger respects the tensor product of morphisms, and the associator and the unitors are unitary.
Some constructions give only these laws. The adjoints then become those of a unitary fusion
category after multiplication by signs of their source and target
(`TensorCat.exists_resign_isPositiveDagger`, `FurtherNotions.isUnitaryFusion_of_isPositiveDagger`).

## Main definitions

* `FurtherNotions.IsProperMonoidalDagger C`: these five laws.
-/

universe v u

namespace FurtherNotions

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

/-- The dagger of a `ℂ`-linear monoidal category is a **proper monoidal dagger** when `f† ≫ f = 0`
only for `f = 0`, the dagger of a tensor product of morphisms is the tensor product of their
daggers, and the associator and the unitors are unitary. -/
class IsProperMonoidalDagger (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] : Prop where
  eq_zero_of_dagger_comp_self {X Y : C} (f : X ⟶ Y) (h : dagger f ≫ f = 0) : f = 0
  dagger_tensorHom {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z) :
    dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g
  dagger_associator (X Y Z : C) : dagger (α_ X Y Z).hom = (α_ X Y Z).inv
  dagger_leftUnitor (X : C) : dagger (λ_ X).hom = (λ_ X).inv
  dagger_rightUnitor (X : C) : dagger (ρ_ X).hom = (ρ_ X).inv

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C]

/-- The dagger of a unitary fusion category is a proper monoidal dagger. -/
instance [IsFusion ℂ C] [U : IsUnitaryFusion C] : IsProperMonoidalDagger C :=
  { U with }

/-- For a proper monoidal dagger `f ≫ f† = 0` only for `f = 0` as well. -/
theorem IsProperMonoidalDagger.eq_zero_of_comp_dagger_self [IsProperMonoidalDagger C] {X Y : C}
    (f : X ⟶ Y) (h : f ≫ dagger f = 0) : f = 0 :=
  (dagger_eq_zero_iff f).1 (eq_zero_of_dagger_comp_self (dagger f) (by rwa [dagger_dagger]))

end FurtherNotions
