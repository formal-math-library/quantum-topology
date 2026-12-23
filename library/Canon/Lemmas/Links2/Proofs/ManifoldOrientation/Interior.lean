/-
The orientation of the interior of a bordism, in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.ManifoldOrientation.Induced
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Interior
import Canon.Published2.ManifoldOrientation.Interior

/-!
# The orientation of the interior of a bordism

In the proofs the interior of a bordism has charts in Euclidean space, officially those of the
manifold with boundary.  The identity between the two is a diffeomorphism and preserves the two
orientations.

## Main results

* `Published2.Links.ManifoldOrientation.preserves_interiorOrientation`
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.ManifoldOrientation

variable {m : ℕ} {X Y : Canon.ClosedOrientedManifold m} (W : Canon.Bordism X Y)

/-- The identity from the interior of a bordism with charts in Euclidean space to the interior as an
open subset of the manifold with boundary. -/
def interiorDiffeomorph :
    W.Interior ≃ₘ^∞⟮𝓡 (m + 1), Canon.collarModel m⟯ W.interiorOpens :=
  have h := Canon.contMDiff_rechartedSpace (Homeomorph.refl W.interiorOpens)
    (fun x => (Canon.collarModel m).isInteriorPoint_iff_isInteriorPoint_val.2 x.2)
    (Canon.Bordism.modelEquiv (d := m))
  ⟨Equiv.refl _, h.1, h.2⟩

/-- **The orientation of the interior.**  For every bordism of the proofs the identity preserves the
orientation `Canon.Bordism.interiorOrientation` of its interior and the official one. -/
theorem preserves_interiorOrientation :
    (Manifold.Orientation.ofOther W.interiorOrientation).Preserves
      (Published2.ManifoldOrientation.interior (Manifold.Orientation.ofOther W.orientation))
      (interiorDiffeomorph W) := by
  have h : (Published2.ManifoldOrientation.interior
      (Manifold.Orientation.ofOther W.orientation)).toOther =
        W.orientation.restrict W.interiorOpens :=
    otherEquiv_restrict (Manifold.Orientation.ofOther W.orientation) W.interiorOpens
  refine (Manifold.Orientation.preserves_toOther_iff _ _ _).1 fun x => ?_
  rw [h]
  exact Canon.PreservesOrientationAt.of_comp_left (g := Subtype.val)
    (W.orientation.isOrientationPreserving_restrict W.interiorOpens _)
    (W.isOrientationPreserving_interiorIncl x)
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    ((interiorDiffeomorph W).mdifferentiable (by simp) x)

end Published2.Links.ManifoldOrientation
