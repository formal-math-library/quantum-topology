import Canon.FrobeniusSchur.Indicator
import Canon.Lemmas.TensorCat.PointedCharacter

/-!
# Tensor powers in the pointed category of a bicharacter

In the category `TensorCat.Pointed b` of a bicharacter `b` the tensor power
`BraidRep.tensorPow x n` of an object `x` has degree `n • x.deg`, and the reassociations
`FrobeniusSchur.tensorPowShift x n` have scalar one.
-/

universe v u

namespace FrobeniusSchur

open CategoryTheory MonoidalCategory TensorCat TensorCat.Pointed BraidRep

variable {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}

/-- The reassociation `x^{⊗n} ⊗ x ≅ x ⊗ x^{⊗n}` has scalar one. -/
theorem scalar_tensorPowShift_hom (x : Pointed b) (n : ℕ) :
    scalar (tensorPowShift x n).hom = 1 := by
  induction n with
  | zero =>
    show scalar ((λ_ x).hom ≫ (ρ_ x).inv) = 1
    simp
  | succ n ih =>
    show scalar ((α_ x (tensorPow x n) x).hom ≫ x ◁ (tensorPowShift x n).hom) = 1
    simp [ih]

/-- The inverse of the reassociation `x^{⊗n} ⊗ x ≅ x ⊗ x^{⊗n}` has scalar one. -/
theorem scalar_tensorPowShift_inv (x : Pointed b) (n : ℕ) :
    scalar (tensorPowShift x n).inv = 1 := by
  induction n with
  | zero =>
    show scalar ((ρ_ x).hom ≫ (λ_ x).inv) = 1
    simp
  | succ n ih =>
    show scalar (x ◁ (tensorPowShift x n).inv ≫ (α_ x (tensorPow x n) x).inv) = 1
    simp [ih]

end FrobeniusSchur
