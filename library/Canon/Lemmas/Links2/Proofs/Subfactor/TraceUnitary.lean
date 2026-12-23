import Canon.Lemmas.Links2.Proofs.Subfactor.TraceSpace
import Canon.Other.Proofs.Lemmas.Subfactor.TowerFiniteIndex
import Canon.Published2.TracialUnitary

/-!
# The unitary of a trace-preserving isomorphism

An isomorphism of finite von Neumann algebras that preserves the traces gives a unitary of their
Hilbert spaces `L²`. The unitary of the proofs is the official one.
-/

open Canon FiniteVonNeumannAlgebra

universe u

namespace Published2.Links.Subfactor

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M]
  {M' : Type u} [CStarAlgebra M'] [FiniteVonNeumannAlgebra M']

/-- The isomorphisms of the Hilbert spaces `L²` of the proofs with the official ones carry the
unitary of a trace-preserving isomorphism `θ` to the official unitary of `θ`. -/
theorem l2Equiv_congrL2 (θ : M ≃⋆ₐ[ℂ] M') (hθ : ∀ x, tr (θ x) = tr x) (ξ : L2 M) :
    l2Equiv M' (congrL2 θ hθ ξ) = AdmissibleFunctional.congrL2
      (φ := (traceState M).toAdmissibleFunctional) (ψ := (traceState M').toAdmissibleFunctional) θ
        (by simpa using hθ) (l2Equiv M ξ) :=
  denseRange_toL2.induction_on ξ (isClosed_eq (by fun_prop) (by fun_prop)) fun a ↦ by
    rw [congrL2_toL2, l2Equiv_toL2, l2Equiv_toL2, AdmissibleFunctional.congrL2_toL2]

end Published2.Links.Subfactor
