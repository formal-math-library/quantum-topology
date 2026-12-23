/-
The square of the norm of the graph 3311.
-/
import Canon.Lemmas.Checks.PrincipalGraph.GoodmanHarpeJonesIndex
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.GHJSquare

/-!
# The norm of the graph 3311

The proof that the subfactor of Goodman, de la Harpe and Jones is unique uses a number for the
square of the norm of its principal graph.  It is the official norm, squared.

## Main result

* `Published2.Links.SmallIndexSubfactors.graphNorm_sq_ghj3311`
-/

namespace Published2.Links.SmallIndexSubfactors

/-- **The norm of the graph 3311.**  Its square is the number that the proofs use. -/
theorem graphNorm_sq_ghj3311 :
    PointedGraph.ghj3311.graphNorm ^ 2 = ENNReal.ofReal SmallIndexSubfactors.ghjD :=
  Checks.Ghj3311.graphNorm_sq

end Published2.Links.SmallIndexSubfactors
