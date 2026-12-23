import Canon.Lemmas.QuantumAffine.HernandezLeclerc.Monomials
import Canon.Published2.HernandezLeclerc.Truncation

/-!
# The variables of the categories of Hernandez and Leclerc

The variables `QuantumGroup.QuantumAffine.categoryVariables` that the proofs work with are the
official ones.
-/

namespace Published2.Links.HernandezLeclerc

/-- The two sets of variables of the category with a given level are equal. -/
theorem categoryVariables_eq {I : Type*} (q : ℂˣ) (ξ : I → ℤ) (ℓ : ℕ) :
    QuantumGroup.QuantumAffine.categoryVariables q ξ ℓ =
      Published2.HernandezLeclerc.categoryVariables q ξ ℓ :=
  rfl

end Published2.Links.HernandezLeclerc
