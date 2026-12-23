/-
The twin piece between the birth and the death of the pair.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Chain.Proofs.Sweep
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Geometry.Proofs.Passage

/-!
# The life of the pair

When the pair runs alike, a fine sweep and the opposite sweep make one twin piece over every
interval between the contacts with no passage at its ends: each passage in between has a piece.

## Main result

* `KhovanovStudies.LasagnaBraid.isTwinPiece_life`: **the piece of the life of the pair.**
-/

noncomputable section

open Set FoamCat Lasagna.CableBraid FurtherProofs.LasagnaBraid
open Knot (Link)
open scoped Manifold

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k] {m n : ℕ} {W : Winding m} {X : Exchange W n}
  {S : X.Sweep} {η σ γ d : ℝ}

/-- **The piece of the life of the pair.** -/
theorem isTwinPiece_life (hN : 2 ≤ N) (h : S.IsFine η σ γ d) (h' : S.opposite.IsFine η σ γ d)
    (hdir : X.dir X.fst = X.dir X.snd) {s t : ℝ} (hst : s ≤ t)
    (hlevel : ∀ u ∈ Icc s t, |S.profile.level u| < 1)
    (hs : ∀ j υ, ¬ S.IsPassage η s j υ) (ht : ∀ j υ, ¬ S.IsPassage η t j υ) :
    IsTwinPiece N k
      (Link.Isotopy.alongTo (isLinkFamily_sweepLink h)
        (rfl : sweepLink h s = sweepLink h s) (rfl : sweepLink h t = sweepLink h t))
      (Link.Isotopy.alongTo (isLinkFamily_sweepLink h')
        (rfl : sweepLink h' s = sweepLink h' s) (rfl : sweepLink h' t = sweepLink h' t))
      (fun i => (X.fst, pairEnd S i s)) fun i => (X.fst, pairEnd S i t) :=
  isTwinPiece_sweep hN h h' hst hlevel hs ht fun _ _ _ _ hp => isTwinPiece_passage hN h h' hdir hp

end KhovanovStudies.LasagnaBraid

end
