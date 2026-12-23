import Canon.Lemmas.Subfactor.JonesTowerTraceVector
import Canon.Published2.JonesTower.UnionTrace

/-!
# The trace on the union of a Jones tower

The proofs on Jones towers of von Neumann algebras represent the union of the levels on the Hilbert
space of its trace.  Their algebra with a trace, `Subfactor.IsAlgebraicJonesTower.tracialData`, is
defined from the algebraic properties of Jones towers alone.  For every Jones tower it is the union
of the levels with the official trace.

## Main results

* `Published2.Links.JonesTower.alg_tracialData`: the algebra.
* `Published2.Links.JonesTower.unionTrace_eq`: the trace.
-/

namespace Published2.Links.JonesTower

universe u

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {N M : VonNeumannAlgebra K}
  {L : ℕ → VonNeumannAlgebra H} {e : ℕ → H →L[ℂ] H} {tr : (H →L[ℂ] H) →ₗ[ℂ] ℂ}
  (h : Subfactor.IsJonesTower N M (fun k => (L k).toStarSubalgebra) e tr)
  (htr : ∀ k, (L k).IsTrace fun x => tr x)

/-- The algebra of the proofs is the union of the levels. -/
theorem alg_tracialData : (h.isAlgebraic.tracialData htr).alg = ⨆ k, (L k).toStarSubalgebra := rfl

/-- The trace of the proofs on the union of the levels is the official trace. -/
theorem unionTrace_eq :
    (Published2.JonesTower.unionTrace h).toLinearMap = (h.isAlgebraic.tracialData htr).tr := rfl

end Published2.Links.JonesTower
