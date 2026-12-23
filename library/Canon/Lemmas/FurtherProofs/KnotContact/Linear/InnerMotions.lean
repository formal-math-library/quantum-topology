/-
Motions of the half plane near all punctures but the first.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Motion

/-!
# Motions near the punctures but the first

A disc that is turned about has its first puncture at infinity.  The motions of the half plane near
the other punctures serve for the disc and for the one that is turned about.

## Main definitions

* `KnotContact.innerMotion x κ ρ`: dilation about these punctures and translation there.
* `KnotContact.outerMotion x ρ`: dilation about the first puncture, cut off at the others.
* `KnotContact.turnedSpeeds κ`: the speeds at the ends of a disc turned about.
-/

noncomputable section

namespace KnotContact

open Gluing (bump)

variable {k : ℕ} (x : Fin (k + 1) → ℝ) (κ : Option (Fin (k + 1)) → ℝ) (ρ : ℝ)

/-- Motions of the half plane near all punctures but the first, two at each: dilation about it, such
that a disc with the speeds `κ` is scaled with speed one, and translation. -/
def innerMotion (j : Fin (k * 2)) (z : ℂ) : ℂ :=
  bump (x j.divNat.succ) ρ z • if (j.modNat : ℕ) = 0 then
    (κ (some j.divNat.succ))⁻¹ • (z - x j.divNat.succ) else 1

/-- Dilation about the first puncture, cut off at the others. -/
def outerMotion (z : ℂ) : ℂ :=
  (1 - ∑ i : Fin k, bump (x i.succ) ρ z) • (z - x 0)

/-- The speeds at the ends of a disc turned about: its first puncture is at infinity, and infinity
is its last puncture. -/
def turnedSpeeds (e : Option (Fin (k + 1))) : ℝ :=
  e.elim (-κ (some 0)) (Fin.snoc (α := fun _ => ℝ) (fun i => κ (some i.succ)) (-κ none))

end KnotContact

end
