/-
Necks which are closed up to a ring.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Spectrum
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Number

/-!
# Closed necks

A neck around a surface is closed up by a connected space, so that the number of solutions with some
copies of the surface is not zero.

## Main definition

* `FurtherProofs.PropertyP.SurfaceNeck.HasClosure K m`: the number with `m` copies is not zero.
-/

noncomputable section

namespace FurtherProofs.PropertyP

/-- The neck is closed up to a ring, and the number of solutions with `m` copies of the surface is
not zero. -/
def SurfaceNeck.HasClosure (K : SurfaceNeck) (m : ℕ) : Prop :=
  ∃ (X : TwistedSpace) (k : K.piece → X.toPiece) (hk : K.IsIn X k), X.IsConnected ∧
    (K.cut hk.isPart).IsConnected ∧ number X (K.places hk.isPart m) ≠ 0

end FurtherProofs.PropertyP
