/-
Four copies of the surface of a separating neck of genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Counting
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SurfaceNeck
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Cover

/-!
# Necks which separate

Let a neck over a surface of genus two separate a twisted space, and let the complex structure be
constant in the frame of the neck.  Then all solutions on the neck are even, and four insertions at
copies of the surface do not make the numbers zero.

## Main definitions

* `FurtherProofs.PropertyP.SurfaceNeck.IsSeparating K k`: the neck separates the twisted space.
* `FurtherProofs.PropertyP.SurfaceNeck.IsFourfold K n hk`: four insertions do not make the numbers
  zero.
* `FurtherProofs.PropertyP.HasFourfold n`: this holds for all such necks.
-/

open Set

noncomputable section

namespace FurtherProofs.PropertyP

/-- **The neck separates the space**: the open set `U` is the side of its beginning. -/
def SurfaceNeck.IsSeparating (K : SurfaceNeck) {X : TwistedSpace} (k : K.piece → X.toPiece) :
    Prop :=
  ∃ U : Set X.toPiece, IsOpen U ∧ (∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U, g • x ∈ U) ∧
    IsClosed (U ∪ k '' {x | ‖K.plane x‖ = 1}) ∧ k '' {x | ‖K.plane x‖ < 1} ⊆ U ∧
      Disjoint U (k '' {x | 1 < ‖K.plane x‖})

/-- **Four insertions at copies of the surface** do not make the numbers zero.  The rest of the
space is divided into two open sets, and each of the other surfaces lies in one of them. -/
def SurfaceNeck.IsFourfold (K : SurfaceNeck) (n : Counting) {X : TwistedSpace}
    {k : K.piece → X.toPiece} (hk : Piece.IsPart k) : Prop :=
  ∃ V W : Set X.toPiece, (IsOpen V ∧ IsOpen W) ∧
    ((∀ (g : Fin 2 → ℤˣ), ∀ x ∈ V, g • x ∈ V) ∧ ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ W, g • x ∈ W) ∧
    Disjoint V W ∧ (range k)ᶜ ⊆ V ∪ W ∧ ∀ ⦃l⦄, IsSeparated l →
      (∀ p ∈ l, Disjoint p.zeros (range k)) → (∀ p ∈ l, p.zeros ⊆ V ∨ p.zeros ⊆ W) →
      n X l ≠ 0 → n X (K.places hk 4 ++ l) ≠ 0

/-- **The effect of four insertions** at copies of the surface of a separating neck of genus two, if
the complex structure is constant in the frame of the neck and the first map of the surface to the
circle is a power of the second one. -/
def HasFourfold (n : Counting) : Prop :=
  ∀ ⦃K : SurfaceNeck⦄ ⦃X : TwistedSpace⦄ ⦃k : K.piece → X.toPiece⦄ (hk : Piece.IsPart k),
    K.complexity = 2 → (∃ m : ℕ, ∀ s, K.left s = K.right s ^ m) →
      Piece.CarriesField k (fun _ => unitI) X.complexField → K.IsSeparating k → X.IsConnected →
        K.IsFourfold n hk

end FurtherProofs.PropertyP
