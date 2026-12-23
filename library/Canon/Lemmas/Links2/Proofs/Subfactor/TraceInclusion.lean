/-
The inclusion of the Hilbert space of a subfactor: the proofs' and the official version.
-/
import Canon.Lemmas.Links2.Proofs.Subfactor.TraceSpace
import Canon.Other.Proofs.Lemmas.Subfactor.Index
import Canon.Published2.L2Inclusion

/-!
# The inclusion of the Hilbert space of a subfactor

For a subfactor `N` of a II₁ factor `M` the isometry of `L²(N)` into `L²(M)` and the operator from
`L²(N)` to `L²(M)` that an element of `M` gives are, in the proofs and officially, the same, for the
traces of `N` and `M`.

## Main results

* `Published2.Links.Subfactor.l2Equiv_inclL2`: the isometry.
* `Published2.Links.Subfactor.l2Equiv_vectorMap`: the operator of an element.
-/

open Canon FiniteVonNeumannAlgebra

universe u

namespace Published2.Links.Subfactor

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  (N : Canon.Subfactor M)

/-- The isomorphisms of the Hilbert spaces of the proofs with the official ones carry the isometry
of `L²(N)` into `L²(M)` of the proofs to the official one of the inclusion of `N` in `M`. -/
theorem l2Equiv_inclL2 (ξ : L2 N) : l2Equiv M (N.inclL2 ξ) =
    AdmissibleFunctional.l2Map (φ := (traceState N).toAdmissibleFunctional)
      (ψ := (traceState M).toAdmissibleFunctional) N.toStarSubalgebra.subtype (fun _ => rfl)
      (l2Equiv N ξ) :=
  denseRange_toL2.induction_on ξ (isClosed_eq (by fun_prop) (by fun_prop)) fun a => by
    rw [l2Equiv_toL2, Canon.Subfactor.inclL2_toL2, l2Equiv_toL2]
    exact (AdmissibleFunctional.l2Map_toL2 N.toStarSubalgebra.subtype _ a).symm

/-- The isomorphisms of the Hilbert spaces of the proofs with the official ones carry the operator
from `L²(N)` to `L²(M)` of an element of `M` in the proofs to the official one. -/
theorem l2Equiv_vectorMap (x : M) (ξ : L2 N) : l2Equiv M (N.vectorMap x ξ) =
    TracialState.vectorMap (σ := traceState N) (τ := traceState M) N.toStarSubalgebra.subtype
      (fun _ => rfl) x (l2Equiv N ξ) :=
  (l2Equiv_rightMul M x _).trans (congrArg _ (l2Equiv_inclL2 N ξ))

end Published2.Links.Subfactor
