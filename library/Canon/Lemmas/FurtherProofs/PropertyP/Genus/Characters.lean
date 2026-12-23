/-
Halves of spaces with sign characters which are trivial off a wall.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.SignedTurn
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.StartInsertions
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.SignedField

/-!
# Characters which are trivial off a wall

The neck of a half consists of `k` three-tori.  Every family of signs for the tori with product one
belongs to a double covering of the half.  The coverings are trivial off a wall, so that they do not
change insertions there.

## Main definition

* `FurtherProofs.PropertyP.TwistedHalf.HasCharacters`
-/

open scoped Manifold Quaternion NNReal
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- **Characters which are trivial off a wall.**  Every family of signs for the tori of the neck
with product one is given by a signed field.  On the region `W` off the wall and far out the signed
fields are one up to sign.  Every point of `U` lies in a component of `W` which contains a strip of
the neck. -/
structure TwistedHalf.HasCharacters {k : ℕ} [NeZero k] {m : Fin 2 → ℤ}
    (L : TwistedHalf (slicesFrame k) (slicesTurn m) fun _ => unitI) (U W : Set L.toPiece) (b : ℝ≥0)
    (C : rootsOfUnity k ℂ → TorusColumn (𝓡 3) (HalfTori k) (Fin 2 → ℤˣ)) : Prop where
  isOpen : IsOpen W
  smul_mem (g : Fin 2 → ℤˣ) : ∀ x ∈ W, g • x ∈ W
  isColumnSystem : IsColumnSystem univ C
  neck_mem (ζ t x) : 0 < t → (L.later b).neck (t, (C ζ).coord x) ∈ W
  neckTime_lt : ∀ x ∈ U, L.neckTime x < 0
  hasStrip : ∀ x ∈ U, x ∈ W ∧ (L.later b).HasStrip (connectedComponentIn W x)
  exists_isSignedField (σ : rootsOfUnity k ℂ → ℤˣ) : ∏ᶠ ζ, σ ζ = 1 → ∃ w : L.toPiece → ℍ[ℝ],
    IsSignedField (𝓡 4) pairTwist univ w ∧
    (∀ ζ, ∃ u, IsSignedTurn (σ ζ) u ∧ ∀ t x, 0 < t →
      w ((L.later b).neck (t, slicePoint ζ x)) = u x ∨
      w ((L.later b).neck (t, slicePoint ζ x)) = -u x) ∧
    (∀ x ∈ W, w x = 1 ∨ w x = -1) ∧ ∃ r, ∀ x, r < L.time x → w x = 1 ∨ w x = -1

end FurtherProofs.PropertyP
