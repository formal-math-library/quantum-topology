/-
Reversal of oriented bordisms in their two versions.
-/
import Canon.Bordism.Reverse
import Canon.Lemmas.Links3.Proofs.Bordism.Equivalence
import Canon.Other.Proofs.TQFT.BordismReversal

/-!
# Reversal of oriented bordisms

The proofs reverse a bordism by `Canon.Bordism.reverse`, officially it is reversed by
`BordismB.reverse`.  Both keep the points and exchange the two ends, in every dimension, so this is
the same operation.

## Main results

* `Published3.Links.OrientedBordism.ofOfficial_reverse`,
  `Published3.Links.OrientedBordism.official_reverse`: reversal commutes with the change of
  description.
-/

noncomputable section

namespace Published3.Links.OrientedBordism

open BordismB (ClosedOrientedManifold)

variable {d : ℕ} {M N : ClosedOrientedManifold d}

/-- Reversal is the same operation, starting from the official bordisms. -/
theorem ofOfficial_reverse (W : BordismB M N) : ofOfficial W.reverse = (ofOfficial W).reverse := by
  have h : Manifold.ModelChange.orientation
      (Unoriented.BordismB.contMDiffOn_collarHomeomorph_symm d 1)
      (Unoriented.BordismB.contMDiffOn_collarHomeomorph_symm_symm d 1)
      (twist d (-W.orientation)) = -_ :=
    (congrArg _ (twist_neg d W.orientation)).trans (Manifold.ModelChange.orientation_neg _ _ _)
  have h' := congrArg Manifold.Orientation.toOther h
  unfold ofOfficial Canon.Bordism.reverse
  congr 1

/-- Reversal is the same operation, starting from the bordisms of the proofs. -/
theorem official_reverse {X Y : Canon.ClosedOrientedManifold d} (V : Canon.Bordism X Y) :
    official V.reverse = (official V).reverse := by
  have h : officialOrientation V.reverse = -officialOrientation V :=
    (congrArg _ (twist_neg d (Manifold.Orientation.ofOther V.orientation))).trans
      (Manifold.ModelChange.orientation_neg _ _ _)
  unfold official BordismB.reverse
  congr 1

end Published3.Links.OrientedBordism
