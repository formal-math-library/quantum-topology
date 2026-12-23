/-
The reversed bordism: the version of the proofs and the official one.
-/
import Canon.Bordism.Reverse
import Canon.Lemmas.Links2.Proofs.Bordism.Structure
import Canon.Other.Proofs.TQFT.BordismReversal

/-!
# The reversed bordism

A bordism from `X` to `Y` with the opposite orientation is a bordism from `Y` to `X`.  The bijection
of the bordisms of the proofs with the official ones carries one reversal to the other.

## Main results

* `Published2.Links.Bordism.official_reverse`
-/

open BordismB.ClosedOrientedManifold (ofOther)

noncomputable section

namespace Published2.Links.Bordism

variable {m : ℕ} {X Y : Canon.ClosedOrientedManifold m}

/-- The reverse of a bordism of the proofs is officially the official reverse. -/
theorem official_reverse (W : Canon.Bordism X Y) : official W.reverse = (official W).reverse := by
  refine bordismB_ext rfl HEq.rfl HEq.rfl (heq_of_eq ?_) HEq.rfl HEq.rfl
  have h : signed m (Manifold.Orientation.ofOther (-W.orientation)) =
      -signed m (Manifold.Orientation.ofOther W.orientation) := by
    rw [Manifold.Orientation.ofOther_neg, signed_neg]
  exact (congrArg (Manifold.ModelChange.orientation _ _) h).trans
    (Manifold.ModelChange.orientation_neg _ _ _)

end Published2.Links.Bordism

end
