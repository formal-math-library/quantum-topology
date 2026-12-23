/-
The 3-sphere with cone angle `π` along a link is a closed orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Double
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Quotient
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The sphere as a quotient by an involution

The 3-sphere with cone angle `π` along a link is connected, and it is the quotient of a closed
manifold by the exchange of two sheets.
-/

open scoped Manifold Quaternion

namespace FurtherProofs.Orbifold

variable {ζ : SimpleFunction}

/-- The sphere is the quotient of its double cover by the exchange of the sheets. -/
instance : IsInvolutive (𝓡 3) (ConeSphere ζ) :=
  DoubleCover.isFiniteQuotient.isInvolutive (by simp) (by decide) fun y =>
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans (by simp)

instance : ConnectedSpace (ConeSphere ζ) :=
  isConnected_iff_connectedSpace.1 (isConnected_sphere (by simp [Quaternion.rank_eq_four]) 0
    zero_le_one)

end FurtherProofs.Orbifold
