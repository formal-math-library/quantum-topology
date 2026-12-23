/-
The grid diagram of size two presents the unknot.
-/
import Canon.Lemmas.Grid.GridCurve
import Canon.Lemmas.FurtherProofs.RationalSurgery.Grid.LinkExamples

/-!
# The `2 × 2` grid of the unknot

## Main results

* `GridConcordance.presents_unknotTwo`: `Grid.Diagram.unknotTwo` presents the unknot of the
  three-sphere.
-/

open scoped Manifold

namespace FurtherProofs.RationalSurgery.GridConcordance

open _root_.Grid Diagram FurtherProofs.RationalSurgery.Grid.Diagram in
/-- The `2 × 2` grid diagram presents the unknot of the three-sphere. -/
theorem presents_unknotTwo : Grid.Diagram.unknotTwo.Presents Knot.unknot.toSphere :=
  ((presentsAt_toSphere unknotTwo_bijective
    (isGridCurve_gridLink _ _ unknotTwo_injective)).of_isotopic
    isotopic_gridLink_unknotTwo.toSphere).presents

end FurtherProofs.RationalSurgery.GridConcordance
