/-
The trace of a von Neumann algebra as a linear functional.
-/
import Canon.Published2.GNS.Trace
import Canon.Subfactor.Witnesses.JonesTowerAmplification

/-!
# The functional of a trace

The proofs restrict a trace to the star algebra of the elements of a von Neumann algebra,
`Subfactor.JonesAmplification.traceFunctional`. This is the linear functional of the official
tracial state of the trace.

## Main results

* `Published2.Links.TraceFunctional.toLinearMap_ofIsTrace`
-/

namespace Published2.Links.TraceFunctional

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {N : VonNeumannAlgebra K} {τ : (K →L[ℂ] K) → ℂ}

/-- **The functional of a trace** is that of its official tracial state. -/
theorem toLinearMap_ofIsTrace (hτ : N.IsTrace τ) :
    (TracialState.ofIsTrace hτ).toLinearMap = Subfactor.JonesAmplification.traceFunctional hτ :=
  rfl

end Published2.Links.TraceFunctional
