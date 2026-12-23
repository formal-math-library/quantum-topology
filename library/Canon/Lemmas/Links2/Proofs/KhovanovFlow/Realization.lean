import Canon.Lemmas.StatementNotions.FlowRealization.Framing

/-!
# The space of a framed flow category

The proofs on the Khovanov homotopy type attach a space to a flow category with immersions and
frames and to a choice of the sizes of the boxes. It is the official Cohen-Jones-Segal space of
these immersions, frames and sizes.

## Main statement

* `Published2.Links.KhovanovFlow.realization_eq`
-/

open CategoryTheory StatementNotions

namespace Published2.Links.KhovanovFlow

/-- The space of a framed flow category, in the sense of the proofs, is the official one for the
same immersions and frames and the same sizes `ε` and `R` of the boxes. -/
theorem realization_eq {C : Type*} [Category C] [∀ x y : C, TopologicalSpace (x ⟶ y)] {g : C → ℕ}
    {N : ℕ} {d : Fin N → ℕ} {I : FlowFraming C g d} (T : I.Thickening) :
    T.realization = flowRealization g I.immersion I.frame T.radius T.bound :=
  rfl

end Published2.Links.KhovanovFlow
