/-
The laws of monopole Floer homology follow from orientations of the linearised equations.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Orientations
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Reduction.Proofs.Laws

/-!
# The laws of monopole Floer homology from orientations

## Main result

* `FurtherProofs.MonopoleKnot.Orientations.laws`: the laws of the groups follow from those of the
  orientations.
-/

namespace FurtherProofs.MonopoleKnot

/-- **The laws of monopole Floer homology** follow from those of the orientations. -/
theorem Orientations.laws (σ : Orientations) : Laws :=
  σ.numbers.exists_values.elim fun V _ => V.laws σ.cutLaw

end FurtherProofs.MonopoleKnot
