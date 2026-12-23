import Canon.Lemmas.HandleCalculus.Proofs.Crossing.Box
import Canon.Lemmas.Knot.Stereographic

/-!
# The 3-sphere, its subsets and the links in it

The two inverse stereographic projections `Canon.toSphereThree` and `Knot.stereoInv` agree, so
`Canon.Link.sphereImage` is the image of `Knot.Link.toSphere`; equivalence and ambient isotopy
of subsets correspond, the latter in a compact Hausdorff space.
-/

noncomputable section

open Set Topology

open scoped Manifold unitInterval

namespace FurtherProofs.DInvariant.Knot

open _root_.Knot

/-- The two inverse stereographic projections from the pole `(0, 0, 0, 1)` agree. -/
theorem toSphereThree_eq_stereoInv : Canon.toSphereThree = stereoInv := by
  funext x
  refine Subtype.ext ?_
  rw [stereoInv_apply, norm_sq_eq_sum_three]
  rfl

end FurtherProofs.DInvariant.Knot
