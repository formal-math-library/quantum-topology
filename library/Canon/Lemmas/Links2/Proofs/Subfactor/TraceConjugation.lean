import Canon.Lemmas.Links2.Proofs.Subfactor.TraceSpace
import Canon.Other.Proofs.Lemmas.Subfactor.StandardForm
import Canon.Published2.TracialConjugation

/-!
# The conjugation of the Hilbert space of the trace

The standard form of a finite von Neumann algebra `M` has a conjugation `J` on `L²(M)`, which
extends the involution of `M`. The conjugation of the proofs is the official one.
-/

open Canon FiniteVonNeumannAlgebra

universe u

namespace Published2.Links.Subfactor

variable (M : Type u) [CStarAlgebra M] [FiniteVonNeumannAlgebra M]

/-- The isomorphism of the Hilbert space `L²(M)` of the proofs with the official one carries the
conjugation of the proofs to the official conjugation. -/
theorem l2Equiv_conjL2 (ξ : L2 M) :
    l2Equiv M (conjL2 ξ) = (traceState M).conjugation (l2Equiv M ξ) :=
  denseRange_toL2.induction_on ξ
    (isClosed_eq ((l2Equiv M).continuous.comp conjL2.continuous)
      ((traceState M).conjugation.continuous.comp (l2Equiv M).continuous)) fun a ↦ by simp

end Published2.Links.Subfactor
