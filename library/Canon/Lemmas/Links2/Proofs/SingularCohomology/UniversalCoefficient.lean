/-
The universal coefficient isomorphism in degree one is given by the Kronecker pairing.
-/
import Canon.Lemmas.Links2.Proofs.SingularCohomology.CocycleHom

/-!
# The universal coefficient isomorphism in degree one

The proofs identify the first real singular cohomology of a space with the homomorphisms from its
first integral homology to `ℝ`, by `AlgebraicTopology.otherRealCohomologyEquiv`.  Officially the
comparison map of the universal coefficient theorem is the Kronecker pairing
`AlgebraicTopology.singularCohomologyB.kronecker`.

## Main result

* `Published2.Links.CocycleHom.otherRealCohomologyEquiv_apply`: the isomorphism is the pairing.
-/

open AlgebraicTopology

namespace Published2.Links.CocycleHom

variable {X : Type} [TopologicalSpace X]

/-- **The universal coefficient isomorphism is the Kronecker pairing**: for every space `X`, the
homomorphism on first homology that belongs to the class of a real 1-cocycle `φ` takes at every
integral class `a` the value of the official pairing over `ℤ` of the class of `φ` with `a`. -/
theorem otherRealCohomologyEquiv_apply (φ : singularCocyclesB ℝ X ℝ 1)
    (a : singularHomology ℤ 1 X) :
    otherRealCohomologyEquiv X (Submodule.Quotient.mk φ) (otherHomologyEquiv 1 X a) =
      singularCohomologyB.kronecker ℤ X ℝ 1 (Submodule.Quotient.mk (intCocycle φ)) a :=
  (kronecker_int φ a).symm

end Published2.Links.CocycleHom
