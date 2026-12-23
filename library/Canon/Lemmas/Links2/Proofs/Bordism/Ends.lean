/-
The ends of oriented bordisms: incoming and outgoing boundary, relabelling, cylinders.
-/
import Canon.Lemmas.Links2.Proofs.Bordism.Cylinder
import Canon.Published2.Bordism.Boundary
import Canon.Published2.Bordism.Cylinder
import Canon.Published2.Bordism.Reparametrise

/-!
# The ends of oriented bordisms

Along the bijection `Published2.Links.Bordism.officialEquiv` of the bordisms of the proofs with the
official ones, in every dimension, the incoming and the outgoing boundary are the same sets of
points, and relabelling an end along an orientation-preserving diffeomorphism is the same operation.
The mapping cylinder of such a diffeomorphism is equivalent to the official one.

## Main results

* `Published2.Links.Bordism.image_inBoundary`, `Published2.Links.Bordism.image_outBoundary`: the
  boundary.
* `Published2.Links.Bordism.official_precomp`, `Published2.Links.Bordism.official_postcomp`: the
  relabelling.
* `Published2.Links.Bordism.official_cylinder_equiv`: mapping cylinders.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Published2.Links.Bordism

variable {m : ℕ} {X Y X' Y' : Canon.ClosedOrientedManifold m}

/-- **The incoming boundary** of a bordism of the proofs is that of the official bordism. -/
theorem image_inBoundary (W : Canon.Bordism X Y) :
    officialPoint W '' W.inBoundary = Published2.Bordism.inBoundary (official W) := by
  rw [Canon.Bordism.inBoundary, ← range_comp]
  refine congrArg range (funext fun x => ?_)
  show officialPoint W (W.inCollar (x, 0)) = (official W).inCollar (Manifold.halfLineMk 0, x)
  rw [BordismB.halfLineMk_zero]
  rfl

/-- **The outgoing boundary** of a bordism of the proofs is that of the official bordism. -/
theorem image_outBoundary (W : Canon.Bordism X Y) :
    officialPoint W '' W.outBoundary = Published2.Bordism.outBoundary (official W) := by
  rw [Canon.Bordism.outBoundary, ← range_comp]
  refine congrArg range (funext fun x => ?_)
  show officialPoint W (W.outCollar (x, 0)) = (official W).outCollar (Manifold.halfLineMk 0, x)
  rw [BordismB.halfLineMk_zero]
  rfl

/-- **Relabelling the incoming end** of a bordism along an orientation-preserving diffeomorphism is
the same operation in the proofs and officially. -/
theorem official_precomp (W : Canon.Bordism X Y) (φ : X'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ X.carrier)
    (hφ : Canon.IsOrientationPreserving X'.orientation X.orientation φ) :
    official (W.precomp φ hφ) =
      Published2.Bordism.reparamIn (official W) φ (preserves_ofOther_iff.2 hφ) :=
  rfl

/-- **Relabelling the outgoing end** of a bordism along an orientation-preserving diffeomorphism is
the same operation in the proofs and officially. -/
theorem official_postcomp (W : Canon.Bordism X Y) (φ : Y.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ Y'.carrier)
    (hφ : Canon.IsOrientationPreserving Y.orientation Y'.orientation φ) :
    official (W.postcomp φ hφ) =
      Published2.Bordism.reparamOut (official W) φ (preserves_ofOther_iff.2 hφ) :=
  rfl

/-- **Mapping cylinders.**  The cylinder of an orientation-preserving diffeomorphism in the proofs
is equivalent to its official mapping cylinder. -/
theorem official_cylinder_equiv (φ : X.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ Y.carrier)
    (hφ : Canon.IsOrientationPreserving X.orientation Y.orientation φ) :
    (official (Canon.Bordism.cylinder φ hφ)).Equiv
      (Published2.Bordism.mappingCylinder φ (preserves_ofOther_iff.2 hφ)) :=
  (ofDiffeo_equiv_official_cylinder φ hφ).symm

end Published2.Links.Bordism

end
