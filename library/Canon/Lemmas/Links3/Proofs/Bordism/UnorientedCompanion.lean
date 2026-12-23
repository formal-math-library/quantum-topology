/-
The bordism of a diffeomorphism, in its two versions.
-/
import Canon.Bordism.Unoriented.Companion
import Canon.Bridge.Proofs.Bordism.Unoriented.Functor

/-!
# The bordism of a diffeomorphism

The published notion `Unoriented.CobBicat.companion` and the morphism
`Canon.UnorientedBord.ofDiffeomorph` of the proofs are one notion: under the equivalence
`Unoriented.BordismB.toUnorientedBord` of the two unoriented bordism categories, which keeps the
manifolds and the bordisms, the class of the first is the second.

## Main results

* `Published3.Links.toUnorientedBord_map_companion`: the class of the companion of `φ` goes to the
  morphism of `φ`.
* `Published3.Links.ofDiffeomorph_eq_companion`: every morphism `ofDiffeomorph φ` arises so.
-/

open scoped Manifold ContDiff
open Unoriented Unoriented.BordismB

noncomputable section

namespace Published3.Links

variable {m : ℕ}

/-- The equivalence of the two unoriented bordism categories carries the class of the companion of
a diffeomorphism to the morphism which the other part of the library attaches to it. -/
theorem toUnorientedBord_map_companion {X Y : CobBicat m} (φ : CobBicat.Tight X Y) :
    (toUnorientedBord m).map (Hom.mk (CobBicat.companion φ)) =
      Canon.UnorientedBord.ofDiffeomorph (X := (toUnorientedBord m).obj X)
        (Y := (toUnorientedBord m).obj Y) φ :=
  Hom.toOther_ofDiffeo φ

/-- Every morphism that the other part of the library attaches to a diffeomorphism is the image of the class
of the companion of the same diffeomorphism, between the same manifolds. -/
theorem ofDiffeomorph_eq_companion {X Y : Canon.UnorientedBord m}
    (φ : X.manifold.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ Y.manifold.carrier) :
    Canon.UnorientedBord.ofDiffeomorph φ =
      (toUnorientedBord m).map (Hom.mk (CobBicat.companion (X := ClosedManifold.ofOther X.manifold)
        (Y := ClosedManifold.ofOther Y.manifold) φ)) :=
  (toUnorientedBord_map_companion (X := ClosedManifold.ofOther X.manifold)
    (Y := ClosedManifold.ofOther Y.manifold) φ).symm

end Published3.Links
