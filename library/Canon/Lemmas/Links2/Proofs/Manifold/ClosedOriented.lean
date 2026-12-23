/-
Closed oriented manifolds, the empty one and disjoint unions, in the proofs and officially.
-/
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Published2.ClosedOrientedManifold

/-!
# Closed oriented manifolds

`Canon.ClosedOrientedManifold d` and the official `BordismB.ClosedOrientedManifold d` are the same
notion in every dimension: a compact Hausdorff space with a smooth atlas and an orientation, which
is given by the positive frames of the tangent spaces in the proofs and by a ray of alternating
forms officially.

## Main definition

* `Published2.Links.ClosedOrientedManifold.officialEquiv`: the bijection, which keeps the space and
  the atlas.

## Main results

* `Published2.Links.ClosedOrientedManifold.preserves_officialEquiv_iff`: the same maps preserve the
  orientations.
* `Published2.Links.ClosedOrientedManifold.officialEquiv_empty` and
  `Published2.Links.ClosedOrientedManifold.officialEquiv_disjointUnion`: the empty manifolds and
  disjoint unions correspond.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.ClosedOrientedManifold

/-- The closed oriented manifolds of the proofs and the official ones correspond, in every
dimension `d`.  The space and its atlas stay the same, and only the way in which the orientation is
given changes. -/
def officialEquiv (d : ℕ) : Canon.ClosedOrientedManifold d ≃ BordismB.ClosedOrientedManifold d :=
  BordismB.ClosedOrientedManifold.otherEquiv.symm

variable {d : ℕ}

/-- A map between two closed manifolds preserves the orientations of the proofs exactly when it
preserves the official ones. -/
theorem preserves_officialEquiv_iff (M N : Canon.ClosedOrientedManifold d)
    (f : M.carrier → N.carrier) :
    (officialEquiv d M).orientation.Preserves (officialEquiv d N).orientation f ↔
      Canon.IsOrientationPreserving M.orientation N.orientation f :=
  Manifold.Orientation.preserves_ofOther_iff M.orientation N.orientation f

/-- The empty manifold of the proofs is the official one, in every dimension. -/
theorem officialEquiv_empty (d : ℕ) :
    officialEquiv d (Canon.ClosedOrientedManifold.empty d) =
      Published2.ClosedOrientedManifold.empty d := rfl

/-- The disjoint union of two closed oriented manifolds in the proofs is the official one. -/
theorem officialEquiv_disjointUnion (M N : Canon.ClosedOrientedManifold d) :
    officialEquiv d (M.disjointUnion N) =
      Published2.ClosedOrientedManifold.disjointUnion (officialEquiv d M) (officialEquiv d N) :=
  BordismB.ClosedOrientedManifold.ofOther_disjointUnion M N

end Published2.Links.ClosedOrientedManifold

end
