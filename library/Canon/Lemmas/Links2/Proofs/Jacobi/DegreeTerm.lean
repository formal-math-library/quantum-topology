import Canon.Aarhus.Proofs.IntegralTruncated
import Canon.Published2.JacobiDiagram.HomogeneousPart

/-!
# The homogeneous parts of coloured open diagrams

The proofs about the Aarhus integral take the term of one degree of a combination of coloured open
diagrams. It is the official homogeneous part.

## Main results

* `Published2.Links.Jacobi.colouredDegreeTerm_eq`
-/

open Jacobi

namespace Published2.Links.Jacobi

/-- **The term of degree `d` of a combination of open diagrams with legs of `k` colours is the
official homogeneous part** of degree `d`. -/
theorem colouredDegreeTerm_eq (K : Type) [Field K] [CharZero K] (k d : ℕ) :
    colouredDegreeTerm K d = JacobiDiagram.homogeneousPart K (colourKinds k) d :=
  rfl

end Published2.Links.Jacobi
