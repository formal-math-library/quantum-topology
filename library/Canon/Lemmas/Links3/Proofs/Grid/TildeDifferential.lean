import Canon.Lemmas.GridConcordance.Mirror.TildeComplex
import Canon.Published3.Grid.TildeDifferential

/-!
# The tilde differential of a grid diagram

The proofs on mirror images of grid diagrams use the grid complex with all variables set to zero.
Its differential is the official one.

## Main results

* `Published3.Links.TildeDifferential.tildeDifferential_eq`
-/

namespace Published3.Links.TildeDifferential

/-- **The tilde differentials are equal.** -/
theorem tildeDifferential_eq {n : ℕ} (G : _root_.Grid.Diagram n) :
    GridConcordance.tildeDifferential G = Published3.Grid.tildeDifferential G :=
  rfl

end Published3.Links.TildeDifferential
