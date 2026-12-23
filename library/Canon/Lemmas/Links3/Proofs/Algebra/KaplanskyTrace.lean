/-
The Kaplansky trace: two versions.
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.CharTrace
import Canon.Published3.Algebra.KaplanskyTrace

/-!
# The Kaplansky trace

The coefficient of the neutral element in the trace of a matrix over a group ring is the Kaplansky
trace of the matrix.

## Main results

* `Published3.Links.KaplanskyTrace.traceOne_eq`: the two versions are equal.
-/

namespace Published3.Links.KaplanskyTrace

/-- The two versions of the Kaplansky trace of a matrix over a group ring are equal. -/
theorem traceOne_eq {k G ι : Type*} [CommRing k] [Group G] [Fintype ι] :
    (NormalSurfaces.SeifertClass.traceOne : Matrix ι ι (MonoidAlgebra k G) → k) =
      Published3.kaplanskyTrace :=
  rfl

end Published3.Links.KaplanskyTrace
