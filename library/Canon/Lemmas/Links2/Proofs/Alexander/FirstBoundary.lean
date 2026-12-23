import Canon.Lemmas.Gauge.SplittingTorsion.Fox
import Canon.Published2.TwistedPresentation

/-!
# The column of the generators in the twisted chain complex

The proof of the splitting of torsions uses, next to the matrix of the Fox derivatives of the
relators, the column of the blocks `ρ xᵢ - 1` of the generators. It is the official first boundary
matrix of the twisted chain complex of the presentation.

## Main results

* `Published2.Links.Alexander.foxColumn_eq_firstBoundary`
-/

namespace Published2.Links.Alexander

/-- **The column of the generators.** For a representation `ρ` of a free group the proofs' column is
the official first boundary matrix for the free generators. -/
theorem foxColumn_eq_firstBoundary {ι n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (ρ : FreeGroup ι →* Matrix n n R) :
    Gauge.SplittingTorsion.foxColumn ρ = TwistedPresentation.firstBoundary ρ FreeGroup.of :=
  rfl

end Published2.Links.Alexander
