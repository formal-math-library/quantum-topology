/-
The boundaries of buildings of discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Chords
import Canon.Lemmas.FurtherProofs.KnotContact.Data
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Ends

/-!
# Traces of buildings

For structures near a given one each disc is near a building of discs of this structure.  So its
boundary is near that of the building, and the chords at its punctures are those at the free ends of
the building, in order.

## Main definitions

* `KnotContact.IsTrace`: the free ends and the boundary of a building.
-/

noncomputable section

namespace KnotContact

open Compactness (Chord stripCylinder)

/-- Over the chord `c` there is a building of discs for the structure `J` with the free ends `l`, in
order, and with the unit covectors `B` along its boundary: the chord itself with its two ends, or a
disc with buildings over the chords at its punctures. -/
inductive IsTrace {L : Set Phase} (J : Phase → Phase →L[ℝ] Phase) :
    Chord L → List (Chord L) → Set Phase → Prop
  | chord (c : Chord L) : IsTrace J c [c] {c.start, reebFlow c.length c.start}
  | disc {c : Chord L} {k : ℕ} {x : Fin k → ℝ} {e : Fin k → Chord L} {u : ℂ → Phase}
      {l : Fin k → List (Chord L)} {B : Fin k → Set Phase}
      (isDisc : IsDisc L J x u (stripCylinder (c, false)) fun i => stripCylinder (e i, false))
      (part : ∀ i, IsTrace J (e i) (l i) (B i)) :
      IsTrace J c (List.ofFn l).flatten
        ({y | ∃ s : ℝ, (∀ i, s ≠ x i) ∧ unitCovector (u s) = y} ∪ ⋃ i, B i)

end KnotContact
