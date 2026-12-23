/-
The numbers for necks around surfaces of genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Counting
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SurfaceNeck

/-!
# Necks around surfaces of genus two

Four further insertions in a neck of genus two multiply the number by a constant, which has the same
absolute value for all spaces.

## Main definition

* `FurtherProofs.PropertyP.SurfaceNeck.HasRate K n R`: the effect of four further insertions.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- Four further insertions in the neck multiply the numbers by `R` or `-R`. -/
def SurfaceNeck.HasRate (K : SurfaceNeck) (n : Counting) (R : ℚ) : Prop :=
  ∀ ⦃X : TwistedSpace⦄ ⦃k : K.piece → X.toPiece⦄ (hk : Piece.IsPart k), X.IsConnected →
    ∃ c : ℚ, |c| = R ∧ ∀ l : List (Place X.toPiece), IsSeparated l →
      (∀ p ∈ l, Disjoint p.zeros (range k)) → ∀ m,
        (n X (K.places hk (m + 5) ++ l) : ℚ) = c * n X (K.places hk (m + 1) ++ l)

end FurtherProofs.PropertyP
