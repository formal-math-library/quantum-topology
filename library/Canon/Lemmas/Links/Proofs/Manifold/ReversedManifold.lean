/-
Reversal of closed oriented manifolds: the two definitions agree.
-/
import Canon.Bridge.Proofs.Manifold.ClosedOriented

/-!
# The manifold with the opposite orientation

Closed oriented smooth manifolds are bundled twice.  `Canon.ClosedOrientedManifold` orients every
tangent space by its positive frames, and `BordismB.ClosedOrientedManifold` by a ray of top forms.
The bijection `BordismB.ClosedOrientedManifold.otherEquiv` between the two types keeps the points,
the topology, the atlas and the orientation of every tangent space, so it also keeps the maps that
preserve orientation.  This file shows that it carries one operation of reversal to the other.

## Main results

* `Published.Links.Manifold.closedOrientedManifold_reverse`: the reversed manifolds correspond.
-/

open scoped Manifold

namespace Published.Links.Manifold

open BordismB.ClosedOrientedManifold

variable {m : ℕ}

/-- Corresponding closed oriented manifolds have the same points, and at each point the same
orientation of the tangent space. -/
theorem otherEquiv_orient (M : BordismB.ClosedOrientedManifold m) (x : M.carrier) :
    (otherEquiv M).orientation.orient x = M.orientation.toFun x :=
  rfl

/-- A map between closed oriented manifolds preserves orientation in one description exactly when
it does in the other. -/
theorem preserves_otherEquiv_iff (M N : BordismB.ClosedOrientedManifold m)
    (f : M.carrier → N.carrier) :
    Canon.IsOrientationPreserving (otherEquiv M).orientation (otherEquiv N).orientation f ↔
      M.orientation.Preserves N.orientation f :=
  M.orientation.preserves_toOther_iff N.orientation f

/-- `Canon.ClosedOrientedManifold.reverse` agrees with `BordismB.ClosedOrientedManifold.reverse`:
the bijection between the two types of closed oriented manifolds carries the manifold with the
opposite orientation to the manifold with the opposite orientation. -/
theorem closedOrientedManifold_reverse (M : BordismB.ClosedOrientedManifold m) :
    otherEquiv M.reverse = (otherEquiv M).reverse :=
  toOther_reverse M

/-- The same agreement from the other side: `Canon.ClosedOrientedManifold.reverse` is
`BordismB.ClosedOrientedManifold.reverse`, read through the bijection. -/
theorem closedOrientedManifold_reverse_eq (X : Canon.ClosedOrientedManifold m) :
    X.reverse = otherEquiv (otherEquiv.symm X).reverse :=
  (toOther_reverse (otherEquiv.symm X)).symm

end Published.Links.Manifold
