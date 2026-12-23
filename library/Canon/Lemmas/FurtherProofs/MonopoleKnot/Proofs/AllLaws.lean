/-
The laws of monopole Floer homology hold.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.ExistsOrientations
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Proofs.Laws

/-!
# All laws of monopole Floer homology

All laws of the groups follow from the orientations on all bordisms.

## Main result

* `FurtherProofs.MonopoleKnot.allLaws`
-/

namespace FurtherProofs.MonopoleKnot

/-- **The laws of monopole Floer homology** hold. -/
theorem allLaws : Laws :=
  nonempty_orientations.elim Orientations.laws

end FurtherProofs.MonopoleKnot
