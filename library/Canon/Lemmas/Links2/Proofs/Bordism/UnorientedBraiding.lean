/-
The braiding of unoriented bordisms, in the proofs and officially.
-/
import Canon.Bridge.Proofs.Bordism.Unoriented.Functor
import Canon.Lemmas.Links2.Proofs.Bordism.UnorientedClass

/-!
# The braiding of unoriented bordisms

The exchange `Canon.UnorientedBord.braidingIso X Y` of two closed manifolds in the bordism category
of the proofs is the braiding of the official symmetric monoidal category
`Unoriented.BordismB.ClosedManifold.symmetricCategory`.

## Main results

* `Published2.Links.UnorientedBordism.officialHomEquiv_braidingIso`: the two braidings are the same
  class of bordisms.
-/

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff
open Canon (UnorientedBord)
open Canon.UnorientedBord (braidingIso ofDiffeomorph)
open Unoriented.BordismB (Hom)
open Unoriented.BordismB.ClosedManifold (ofOther)

noncomputable section

namespace Published2.Links.UnorientedBordism

variable {m : ℕ} {X Y : UnorientedBord m}

/-- The morphism that a diffeomorphism gives in the proofs is its official class. -/
theorem officialHomEquiv_ofDiffeomorph
    (φ : X.manifold.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ Y.manifold.carrier) :
    officialHomEquiv (ofDiffeomorph φ) =
      Hom.ofDiffeo (M := ofOther X.manifold) (N := ofOther Y.manifold) φ :=
  officialHomEquiv.eq_symm_apply.1
    (Hom.toOther_ofDiffeo (M := ofOther X.manifold) (N := ofOther Y.manifold) φ).symm

/-- **The braiding.**  The exchange of two closed manifolds in the bordism category of the proofs is
the braiding of the official bordism category. -/
theorem officialHomEquiv_braidingIso (X Y : UnorientedBord m) :
    officialHomEquiv (braidingIso X Y).hom =
      (β_ (ofOther X.manifold) (ofOther Y.manifold)).hom :=
  (officialHomEquiv_ofDiffeomorph _).trans (Hom.ofDiffeo_congr fun x => by
    rcases x with x | x <;> rfl)

end Published2.Links.UnorientedBordism

end
