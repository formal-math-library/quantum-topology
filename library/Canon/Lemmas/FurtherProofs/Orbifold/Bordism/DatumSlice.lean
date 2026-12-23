/-
Closed three-orbifolds with a bundle and a perturbation as slices of bordisms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Basic

/-!
# Slices without numbers of trajectories

The number of a bordism, which gives the index of the linearised equation, only depends on the
bundles and the perturbations at its ends.  So bordisms are also considered between closed
three-orbifolds without data of instanton homology.  These need not be connected.
-/

open scoped Manifold

namespace FurtherProofs.Orbifold

/-- Closed three-orbifolds with a metric, a bundle and a perturbation are slices of bordisms.  The
orders of the local groups divide four. -/
noncomputable instance : SliceType (SliceDatum (𝓡 3)) where
  datum N := N
  indexStep := 2

end FurtherProofs.Orbifold
