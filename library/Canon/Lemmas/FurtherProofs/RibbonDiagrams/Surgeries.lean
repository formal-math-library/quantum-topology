/-
Sequences of surgeries on framed zero-spheres and on framed knots.
-/
import Canon.Bordism.Basic
import Canon.Manifold.Surgery
import Canon.Manifold3.OrientedSurgery

/-!
# Surgeries of connected three-manifolds

A one-handle leads from a connected three-manifold to the result of the surgery on a framed
zero-sphere, a two-handle to that of the surgery on a framed knot.

## Main definitions

* `FurtherProofs.RibbonDiagrams.IsOneHandleSurgery`,
  `FurtherProofs.RibbonDiagrams.IsTwoHandleSurgery`: the two kinds of surgeries.
* `FurtherProofs.RibbonDiagrams.IsSurgerySequence r k M N`: `k` surgeries of the kind `r` lead
  from `M` to `N`.
-/

open scoped Manifold ContDiff

namespace FurtherProofs.RibbonDiagrams

/-- The manifold `N` is connected and the result of the surgery on a framed zero-sphere of `M`. -/
def IsOneHandleSurgery (M N : BordismB.ClosedOrientedManifold 3) : Prop :=
  ConnectedSpace N.carrier ∧
    ∃ S : Manifold.FramedSphere.Embedding M.orientation 0 3, S.IsSurgery N.orientation

/-- The manifold `N` is connected and the result of the surgery on a framed knot of `M`. -/
def IsTwoHandleSurgery (M N : BordismB.ClosedOrientedManifold 3) : Prop :=
  ConnectedSpace N.carrier ∧ ∃ (K : Knot.Link (𝓡 3) M.carrier 1) (T : Knot.Tube K),
    T.PreservesOrientation M.orientation ∧
      Manifold3.IsOrientedDehnSurgery M.orientation T (fun _ => 0) (fun _ => 1) N.orientation

/-- Surgeries of the kind `r`, as many as the number says, lead from one manifold to the other, up
to an orientation-preserving diffeomorphism. -/
def IsSurgerySequence
    (r : BordismB.ClosedOrientedManifold 3 → BordismB.ClosedOrientedManifold 3 → Prop) :
    ℕ → BordismB.ClosedOrientedManifold 3 → BordismB.ClosedOrientedManifold 3 → Prop
  | 0, M, N => M.orientation.Diffeomorphic N.orientation
  | k + 1, M, N => ∃ M', r M M' ∧ IsSurgerySequence r k M' N

end FurtherProofs.RibbonDiagrams
