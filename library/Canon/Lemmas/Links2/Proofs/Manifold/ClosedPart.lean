/-
Open and closed parts of closed oriented manifolds, in the proofs and officially.
-/
import Canon.Bridge.Proofs.Manifold.OrientationConstructions
import Canon.Lemmas.Links2.Proofs.Manifold.ClosedOriented
import Canon.Other.Proofs.Lemmas.Manifold.ComponentInduction
import Canon.Published2.ClosedManifold.Part

/-!
# Parts of closed oriented manifolds

An open and closed subset of a closed oriented manifold is a closed oriented manifold, in the proofs
`Canon.ClosedOrientedManifold.part` and officially `Published2.ClosedManifold.part`.

## Main result

* `Published2.Links.ClosedOrientedManifold.officialEquiv_part`
-/

open TopologicalSpace

namespace Published2.Links.ClosedOrientedManifold

variable {d : ℕ}

/-- For every open and closed subset `U` of a closed oriented manifold `X` the part `U` of the
proofs is the official one. -/
theorem officialEquiv_part (X : Canon.ClosedOrientedManifold d) (U : Clopens X.carrier) :
    officialEquiv d (X.part U.toOpens U.isClopen.isClosed) =
      Published2.ClosedManifold.part (officialEquiv d X) U := by
  have : CompactSpace U.toOpens := isCompact_iff_compactSpace.1 U.isClopen.isClosed.isCompact
  refine (officialEquiv d).symm.injective ?_
  exact congrArg (fun o => (⟨U.toOpens, o⟩ : Canon.ClosedOrientedManifold d))
    (Manifold.Orientation.toOther_restrictOpens (officialEquiv d X).orientation U.toOpens).symm

end Published2.Links.ClosedOrientedManifold
