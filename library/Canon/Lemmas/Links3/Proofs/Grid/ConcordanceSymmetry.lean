/-
The symmetries of grid diagrams in the proofs on concordance.
-/
import Canon.Lemmas.GridConcordance.Symmetry.Presentation
import Canon.Published3.Grid.Symmetry

/-!
# Symmetries of grid diagrams

The proofs on concordance exchange the two kinds of decorations of a grid diagram, and put its
columns in the opposite order.  These are the official exchange and reflection.

## Main results

* `Published3.Links.swapMarks_eq_exchange`: the exchange of the decorations.
* `Published3.Links.reflectCols_eq_reflect`: the reflection in a vertical line.
-/

namespace Published3.Links

variable {n : ℕ} (G : Grid.Diagram n)

/-- **The exchange** of the decorations in the proofs is the official one. -/
theorem swapMarks_eq_exchange : GridConcordance.swapMarks G = Published3.Grid.exchange G := rfl

/-- **The reflection** in the proofs is the official one. -/
theorem reflectCols_eq_reflect : GridConcordance.reflectCols G = Published3.Grid.reflect G := rfl

end Published3.Links
