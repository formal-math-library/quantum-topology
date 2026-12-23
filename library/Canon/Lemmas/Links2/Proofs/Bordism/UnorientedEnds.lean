/-
Another parametrisation of the outgoing boundary of a bordism, in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.Bordism.UnorientedComp
import Canon.Published2.UnorientedBordism.Reparametrise

/-!
# Another parametrisation of the outgoing boundary

Parametrising the outgoing boundary of a bordism without orientation through a diffeomorphism of its
target is the same operation in the proofs and officially, in every dimension.

## Main results

* `Published2.Links.UnorientedBordism.official_postcomp`
-/

open scoped Manifold ContDiff

namespace Published2.Links.UnorientedBordism

/-- **Another parametrisation of the outgoing boundary.**  The bijection of the bordisms of the
proofs with the official ones carries `Canon.UnorientedBordism.postcomp` to the official operation,
for every bordism and every diffeomorphism of its target. -/
theorem official_postcomp {m : ℕ} {X Y Y' : Canon.ClosedManifold m}
    (W : Canon.UnorientedBordism X Y) (φ : Y.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ Y'.carrier) :
    official (W.postcomp φ) = Published2.UnorientedBordism.reparamOut (official W) φ :=
  rfl

end Published2.Links.UnorientedBordism
