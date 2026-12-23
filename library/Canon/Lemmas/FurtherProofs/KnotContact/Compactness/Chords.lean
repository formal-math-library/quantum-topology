/-
Reeb chords of a conical Lagrangian and the cylinders over them.
-/
import Canon.Lemmas.KnotContact.StripMap
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Setting

/-!
# Chords of a conical Lagrangian

For the contact form `p dq / ‖p‖` a chord of a conical Lagrangian is a segment of a straight line
with a unit covector along it.  Oriented lines are given by their direction and their point next to
the origin; a chord is nondegenerate when the lines through the points of the Lagrangian near its
beginning and near its end differ as much from each other as from the line of the chord.

## Main definitions

* `KnotContact.Compactness.Chord L`: the chords.
* `KnotContact.Compactness.chordCylinders L`, `KnotContact.Compactness.stripCylinder`: the cylinders
  over them and these turned about.
* `KnotContact.Compactness.endDifference`: the distance from a cylinder, with a direction.
* `KnotContact.Compactness.Chord.IsNondegenerate`: nondegenerate chords.
-/

open Set
open scoped RealInnerProductSpace

noncomputable section

namespace KnotContact.Compactness

/-- A chord of `L`: a segment of the Reeb flow of positive length that begins and ends on `L`. -/
@[ext]
structure Chord (L : Set Phase) where
  /-- The point where the chord begins. -/
  start : Phase
  /-- The length. -/
  length : ℝ
  /-- The length is positive. -/
  length_pos : 0 < length
  /-- The covector is a unit vector. -/
  norm_start : ‖start.2‖ = 1
  /-- The chord begins on `L`. -/
  start_mem : start ∈ L
  /-- The chord ends on `L`. -/
  finish_mem : reebFlow length start ∈ L

/-- The cylinders over the chords of `L`, on the half plane without the origin, and the same with
the ends exchanged by `z ↦ -1 / z`. -/
def chordCylinders (L : Set Phase) : Cylinders (Chord L × Bool) where
  map c z := flowCylinder c.1.start c.1.length
    (bif c.2 then Real.pi * Complex.I - halfLog z else halfLog z)
  action c := bif c.2 then -c.1.length else c.1.length

/-- The same cylinders in the coordinate `w = log z`. -/
def stripCylinder {L : Set Phase} (c : Chord L × Bool) (w : ℂ) : Phase :=
  flowCylinder c.1.start c.1.length (bif c.2 then Real.pi * Complex.I - w else w)

/-- How far the map `u` is from `s` times the cylinder `U`, in the coordinate `w = log (z - x)`; the
covectors are compared relative to their length. -/
def endDifference (u : ℂ → Phase) (x s : ℝ) (U : ℂ → Phase) (w : ℂ) : Phase :=
  ((u (x + Complex.exp w)).1 - (U w).1,
    ‖(s • (U w).2)‖⁻¹ • ((u (x + Complex.exp w)).2 - s • (U w).2))

/-- The oriented line through `x` along its covector: the direction and the point of the line next
to the origin. -/
def orientedLine (x : Phase) : Phase :=
  (x.1 - ⟪x.1, ‖x.2‖⁻¹ • x.2⟫ • ‖x.2‖⁻¹ • x.2, ‖x.2‖⁻¹ • x.2)

/-- A chord is nondegenerate when two points of `L` near its beginning and its end are on lines whose
distance bounds their distances from the line of the chord. -/
def Chord.IsNondegenerate {L : Set Phase} (c : Chord L) : Prop :=
  ∃ C ε : ℝ, 0 < ε ∧ ∀ x ∈ L, ∀ y ∈ L, relDist x c.start ≤ ε →
    relDist y (reebFlow c.length c.start) ≤ ε →
      ‖orientedLine x - orientedLine c.start‖ ≤ C * ‖orientedLine x - orientedLine y‖

end KnotContact.Compactness
