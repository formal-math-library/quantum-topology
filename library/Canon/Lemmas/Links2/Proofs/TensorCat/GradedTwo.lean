import Canon.QuantumInvariant.Dichromatic.Proofs.NonModularIdentity
import Canon.TensorCat.AbelianCocycleCategory

/-!
# The trivially braided `ℤ/2`-graded vector spaces

`Dichromatic.GradedTwo` is the official pointed braided category
`TensorCat.AbelianCocycleCategory` for the group `ℤ/2` and the trivial abelian 3-cocycle.

## Main results

* `Published2.Links.GradedTwo.bundle_eq`: the two braided categories are equal, with all their
  structure.
-/

open CategoryTheory MonoidalCategory groupCohomology

namespace Published2.Links.GradedTwo

/-- **The trivially braided `ℤ/2`-graded complex vector spaces** are the official category of an
abelian 3-cocycle, for the trivial cocycle of the group with two elements: the objects, morphisms,
linear structure, tensor product and braiding are the same. -/
theorem bundle_eq :
    (⟨Dichromatic.GradedTwo, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance⟩ :
      Σ' (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C) (_ : Linear ℂ C)
        (_ : MonoidalCategory C), BraidedCategory C) =
      TensorCat.AbelianCocycleCategory.bundle ℂ
        (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ) :=
  rfl

end Published2.Links.GradedTwo
