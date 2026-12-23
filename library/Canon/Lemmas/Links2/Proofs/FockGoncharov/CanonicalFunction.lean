import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IAStates
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Valuation.Eval

/-!
# The canonical function of a lamination as a Laurent polynomial

The proof of the duality of Fock and Goncharov writes the canonical function of an integral
`A`-lamination in the chart of a trivalent ribbon graph as a Laurent polynomial.  The official
function is a rational function in the coordinates of the chart.  The polynomial is the only one
whose value at these coordinates is the official function.

## Main results

* `Published2.Links.CanonicalFunction.evalLP_eq_canonicalA_iff`.
-/

open FockGoncharov ConjectureProofs.FGDuality

namespace Published2.Links.CanonicalFunction

/-- **Canonical function.**  A Laurent polynomial has the official canonical function of a
lamination as its value at the coordinates of the chart exactly when it is the proof's Laurent
polynomial `iaPoly` of this lamination. -/
theorem evalLP_eq_canonicalA_iff {E : Type*} [Fintype E] [DecidableEq E]
    {Γ : TrivalentRibbonGraph E} (l : ATropicalPoint Γ) {P : LPoly E} :
    evalLP coord P = canonicalA Γ l ↔ P = IA.iaPoly l := by
  rw [IA.canonicalA_eq_evalLP_iaPoly]
  exact (evalLP_injective (algebraicIndependent_xAtlas (Γ := Γ) [])).eq_iff

end Published2.Links.CanonicalFunction
