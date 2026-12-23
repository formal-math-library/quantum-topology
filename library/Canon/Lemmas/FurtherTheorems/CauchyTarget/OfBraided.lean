/-
The cells of a braided linear category give back its braided monoidal structure.
-/
import Canon.Lemmas.FurtherTheorems.CauchyTarget.BraidedCells
import Canon.FurtherTheorems.CauchyTarget

/-!
# The braided category of the cells of a braided linear category

* `FurtherTheorems.CauchyTarget.BraidedCells.isBraidedEquivalenceOf_refl`: the identity of a Cauchy
  complete category `A` with a braided monoidal linear structure is a braided monoidal equivalence
  for the structure which the cells of `A` give to the category `A`.
-/

universe u

open CategoryTheory Bicategory MonoidalCategory HandleCalculus.CompletedTensor

namespace FurtherTheorems.CauchyTarget.BraidedCells

variable {k : Type u} [Field k] {V : CompletedSymMonBicat k} {A : TwoVect.{u, u, u + 1} k}
  [MonoidalCategory (Ob A)] [BraidedCategory (Ob A)] (K : BraidedCells V A)

/-- The braiding isomorphism which the cells give is that of `A`, read through `μ`. -/
theorem braid_eq (x y : Ob A) :
    braidObj V K.m K.c x y = (K.μ x y).symm ≪≫ β_ x y ≪≫ K.μ y x :=
  K.braid_conj x y

/-- The identity of `A` is a braided monoidal equivalence for the structure which the cells of
`A` give to the category `A`. -/
theorem isBraidedEquivalenceOf_refl :
    IsBraidedEquivalenceOf V K.m K.e K.α K.l K.r K.c
      (CategoryTheory.Equivalence.refl (C := Ob A)) :=
  ⟨inferInstanceAs (𝟭 (Ob A)).Additive, inferInstanceAs ((𝟭 (Ob A)).Linear k), K.μ, K.ν,
    fun f g => K.μ_natural f g, K.associator_comp, K.leftUnitor_eq, K.rightUnitor_eq,
    K.braiding_comp⟩

end FurtherTheorems.CauchyTarget.BraidedCells
