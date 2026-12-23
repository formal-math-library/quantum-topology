import Canon.Lemmas.BorderedKnot.Duality.Cone
import Canon.Published2.DABimodule.Morphism

/-!
# The identity morphism of a type DA bimodule

The proofs about cones of type DA bimodules use the family of maps that takes a generator without
inputs to itself. It is the identity morphism.

## Main result

* `Published2.Links.BorderedKnot.unitFamily_eq`: the two are equal.
-/

namespace Published2.Links.BorderedKnot

open _root_.BorderedKnot

/-- The family of the identity in the proofs is the identity morphism. -/
theorem unitFamily_eq {m₂ k₂ m₁ k₁ : ℕ} {S₂ S₁ : Finset ℕ}
    (X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) : Duality.unitFamily X = DABimodule.identity X := by
  funext x as y
  unfold Duality.unitFamily DABimodule.identity
  congr

end Published2.Links.BorderedKnot
