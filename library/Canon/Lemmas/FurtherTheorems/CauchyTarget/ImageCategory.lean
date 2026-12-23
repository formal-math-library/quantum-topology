/-
The balanced category which a field theory makes of a balanced pseudomonoid.
-/
import Canon.Lemmas.Bicategory.BalancedImage
import Canon.Lemmas.FurtherTheorems.CauchyTarget.BalancedCategory

/-!
# The category of the image of a balanced pseudomonoid

For a symmetric monoidal homomorphism `Z` to `2Vect_k` and a balanced pseudomonoid on an object `a`,
the category `Z a` is a balanced braided monoidal category, with the images of the cells of the
pseudomonoid as structure.

* `exists_isTwist_isBraidedEquivalenceOfImage_refl`.
-/

universe u w v u₁

open CategoryTheory Bicategory MonoidalCategory TensorCat HandleCalculus.CompletedTensor

namespace FurtherTheorems.CauchyTarget

variable {k : Type u} [Field k] (V : CompletedSymMonBicat k) {M : SymMonBicat.{w, v, u₁}}

/-- The value of `Z` at the object of a balanced pseudomonoid `P` is a balanced braided monoidal
category for the structure which the images of the cells of `P` under `Z` make, with the components
of the image of the twist of `P` as twist. -/
theorem exists_isTwist_isBraidedEquivalenceOfImage_refl
    (Z : SymmetricMonoidalHomomorphism M V.toSymMonBicat) (P : BalancedPseudomonoid M) :
    ∃ (_ : MonoidalCategory (Ob (Z.obj P.carrier))) (_ : BraidedCategory (Ob (Z.obj P.carrier)))
      (θ : 𝟭 (Ob (Z.obj P.carrier)) ≅ 𝟭 (Ob (Z.obj P.carrier))),
      IsTwist θ ∧ (∀ x, θ.app x = appIso (Z.mapTwist P.twist) x) ∧
        IsBraidedEquivalenceOfImage V Z P
          (@CategoryTheory.Equivalence.refl (Ob (Z.obj P.carrier)) _) :=
  exists_isTwist_isBraidedEquivalenceOf_refl V (Z.mapBalanced P)

end FurtherTheorems.CauchyTarget
