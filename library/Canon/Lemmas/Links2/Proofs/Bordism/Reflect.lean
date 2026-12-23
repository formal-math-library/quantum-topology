/-
The reversal of all orientations of a bordism, in the proofs and officially.
-/
import Canon.Bridge.Proofs.CGP.State.Reflect.Cobordism
import Canon.Lemmas.Links2.Proofs.Bordism.Structure
import Canon.Published2.Bordism.OrientationReversal

/-!
# Orientation reversal of a bordism

Reversing the orientation of a bordism and of its two ends is the same operation in the proofs and
officially, in every dimension.

## Main results

* `Published2.Links.Bordism.official_reflect`
-/

noncomputable section

namespace Published2.Links.Bordism

/-- **Orientation reversal.**  The bijection of the bordisms of the proofs with the official ones
carries `Canon.Bordism.reflect`, which reverses the orientation of the bordism and of both ends, to
the official orientation reversal. -/
theorem official_reflect {m : ℕ} {X Y : Canon.ClosedOrientedManifold m} (W : Canon.Bordism X Y) :
    official W.reflect = Published2.Bordism.orientationReversal (official W) := by
  refine bordismB_ext rfl HEq.rfl HEq.rfl (heq_of_eq ?_) HEq.rfl HEq.rfl
  have h : signed m (Manifold.Orientation.ofOther (-W.orientation)) =
      -signed m (Manifold.Orientation.ofOther W.orientation) := by
    rw [Manifold.Orientation.ofOther_neg, signed_neg]
  exact (congrArg (Manifold.ModelChange.orientation _ _) h).trans
    (Manifold.ModelChange.orientation_neg _ _ _)

end Published2.Links.Bordism

end
