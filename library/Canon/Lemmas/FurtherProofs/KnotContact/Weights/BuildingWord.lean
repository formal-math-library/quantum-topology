/-
Words of buildings of discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Chords
import Canon.Lemmas.FurtherProofs.KnotContact.Data
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Chord

/-!
# Words of buildings

A sequence of discs for structures that converge tends to a building: a disc for the limit
structure, at whose punctures further buildings hang.  Its word is that of the disc with the words
of these buildings put in for the letters.

## Main definitions

* `KnotContact.LinkCoordinates.IsDiscClass`: the classes of the discs with given ends.
* `KnotContact.IsBuildingWord`: the words of buildings.
-/

noncomputable section

namespace KnotContact

open Compactness (Chord stripCylinder)

/-- Some disc for the structure `J` with boundary on `L`, which tends to the chord `c` at infinity
and to the chords `e i` at its punctures, has the classes `A`. -/
def LinkCoordinates.IsDiscClass {K : SpaceKnot} {p : Space} (S : LinkCoordinates K p)
    {L : Set Phase} (J : Phase → Phase →L[ℝ] Phase) (F : Chord L → S.FramedChord) (c : Chord L)
    (k : ℕ) (e : Fin k → Chord L) (A : Fin (k + 1) → Fin 3 → ℤ) : Prop :=
  ∃ (x : Fin k → ℝ) (u : ℂ → Phase),
    IsDisc L J x u (stripCylinder (c, false)) (fun i => stripCylinder (e i, false)) ∧
      S.HasClasses u x (fun i => F (e i)) (F c) A

variable {ι W : Type*} [Monoid W]

/-- The words of the buildings over a chord: its letter, or the classes of a disc with the words of
buildings over the chords at its punctures between them. -/
inductive IsBuildingWord (κ : Multiplicative (Fin 3 → ℤ) →* W) (letter : ι → W)
    (discs : ι → ∀ k, (Fin k → ι) → (Fin (k + 1) → Fin 3 → ℤ) → Prop) : ι → W → Prop
  | letter (c : ι) : IsBuildingWord κ letter discs c (letter c)
  | disc {c : ι} {k : ℕ} {e : Fin k → ι} {A : Fin (k + 1) → Fin 3 → ℤ} {v : Fin k → W}
      (mem : discs c k e A) (word : ∀ i, IsBuildingWord κ letter discs (e i) (v i)) :
      IsBuildingWord κ letter discs c (arcWord κ A v)

end KnotContact
