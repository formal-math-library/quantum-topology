/-
Lemmas only: the finite facts on the colours round a shifted piece of rim.
-/
import Canon.Lemmas.FloerLinks.Detection.Balance.RimSpot
import Canon.Lemmas.FloerLinks.Detection.Balance.StackCheck

/-!
# The pattern of a rim shift

In coordinates along the rim and away from it the twelve vertices of the moved cubes see a fixed
pattern of colours.  Before and after the shift each of them is a stack of colours, the vertices of
a part are linked by its faces, each part comes out of the window at the first vertex of the rim,
and for each part the vertices at which it is the free one change by an odd number.
-/

open Grid.Cubical

namespace FloerLinks.Detection

/-- The colours after the shift in the coordinates of the spot. -/
def shiftedRimColour (low mixed moved : Bool) (x : ℤ × ℤ × ℤ) : Fin 3 :=
  if moved = true ∧ (x.1 = 0 ∨ x.1 = 1) ∧ x.2.1 = 0 ∧ x.2.2 = 0 then 1
  else rimColour low mixed x

/-- The colours round a point, its axis of the rim first. -/
def rimPattern (low mixed moved : Bool) (v : ℤ × ℤ × ℤ) (o : Lattice.Octant) : Fin 3 :=
  shiftedRimColour low mixed moved
    (v.1 - (if o.1 then 0 else 1), v.2.1 - (if o.2.1 then 0 else 1),
      v.2.2 - (if o.2.2 then 0 else 1))

/-- The corners of the moved cubes. -/
def rimPoints : List (ℤ × ℤ × ℤ) :=
  [0, 1, 2].flatMap fun i => [0, 1].flatMap fun j => [(i, j, 0), (i, j, 1)]

/-- The neighbour of a point. -/
def pointStep (v : ℤ × ℤ × ℤ) (r : Plane) (ε : Bool) : ℤ × ℤ × ℤ :=
  match r with
  | .yz => (v.1 + dirSign ε, v.2.1, v.2.2)
  | .xz => (v.1, v.2.1 + dirSign ε, v.2.2)
  | .xy => (v.1, v.2.1, v.2.2 + dirSign ε)

/-- A face of the part at one point has the other as a neighbour on it. -/
def PointLink (low mixed moved : Bool) (P : Fin 3) (v w : ℤ × ℤ × ℤ) : Prop :=
  ∃ b ∈ partViews (rimPattern low mixed moved v) P, ∃ r ∈ planeList,
    r ≠ b.2 ∧ pointStep v r (b.1.side r) = w

instance (low mixed moved : Bool) (P : Fin 3) (v w : ℤ × ℤ × ℤ) :
    Decidable (PointLink low mixed moved P v w) :=
  inferInstanceAs (Decidable (∃ b ∈ _, _))

/-- The points with a face of the part. -/
def partPoints (low mixed moved : Bool) (P : Fin 3) : List (ℤ × ℤ × ℤ) :=
  rimPoints.filter fun v => !(partViews (rimPattern low mixed moved v) P).isEmpty

/-- One step outwards among the points of a part. -/
def growPoints (low mixed moved : Bool) (P : Fin 3) (L : List (ℤ × ℤ × ℤ)) :
    List (ℤ × ℤ × ℤ) :=
  (partPoints low mixed moved P).filter fun w =>
    L.contains w || L.any fun v => decide (PointLink low mixed moved P v w)

/-- The free part, as a check on the listed views. -/
def FreePartCheck (col : Lattice.Octant → Fin 3) (P : Fin 3) : Prop :=
  ∃ b ∈ partViews col P, PlainCheck col (col b.1) ∧ PlainCheck col (col (b.1.flip b.2))

instance (col : Lattice.Octant → Fin 3) (P : Fin 3) : Decidable (FreePartCheck col P) :=
  inferInstanceAs (Decidable (∃ b ∈ _, _))

/-- The listed check finds the free part. -/
theorem isFreePart_iff_check {col : Lattice.Octant → Fin 3} {P : Fin 3} :
    IsFreePart col P ↔ FreePartCheck col P := by
  constructor
  · rintro ⟨b, hs, h₁, h₂, hP⟩
    exact ⟨b, List.mem_filter.2 ⟨Lattice.mem_allFaces b, by simp [hs, hP]⟩,
      by simpa [IsPlainColour, PlainCheck, Lattice.mem_allFaces] using h₁,
      by simpa [IsPlainColour, PlainCheck, Lattice.mem_allFaces] using h₂⟩
  · rintro ⟨b, hb, h₁, h₂⟩
    obtain ⟨-, hb⟩ := List.mem_filter.1 hb
    rw [decide_eq_true_iff] at hb
    exact ⟨b, hb.1, by simpa [IsPlainColour, PlainCheck, Lattice.mem_allFaces] using h₁,
      by simpa [IsPlainColour, PlainCheck, Lattice.mem_allFaces] using h₂, hb.2⟩

/-- **Each point is a stack of colours.** -/
theorem stackCheck_rimPattern :
    ∀ low mixed moved, ∀ v ∈ rimPoints, StackCheck (rimPattern low mixed moved v) := by
  decide +kernel

/-- **The points of a part are linked.** -/
theorem linked_rimPattern : ∀ low mixed moved, ∀ P : Fin 3,
    ∀ v ∈ (partPoints low mixed moved P).take 1, ∀ w ∈ partPoints low mixed moved P,
      w ∈ (growPoints low mixed moved P)^[5] [v] := by
  decide +kernel

/-- **Every part comes out of the window at the first edge of the rim**, and is the same there
before and after the shift. -/
theorem exits_rimPattern : ∀ low mixed, ∀ P : Fin 3, ∃ b ∈ Lattice.allFaces,
    b.2 ≠ Plane.yz ∧ b.1.1 = false ∧
    IsShown (rimPattern low mixed false (0, 0, 0)) b ∧
    viewPart (rimPattern low mixed false (0, 0, 0)) b = P ∧
    rimPattern low mixed true (0, 0, 0) b.1 = rimPattern low mixed false (0, 0, 0) b.1 ∧
    rimPattern low mixed true (0, 0, 0) (b.1.flip b.2) =
      rimPattern low mixed false (0, 0, 0) (b.1.flip b.2) := by
  decide +kernel

/-- **For every part an odd number of the points changes** between having it free and not. -/
theorem odd_rimPattern : ∀ low mixed, ∀ P : Fin 3,
    ((rimPoints.countP fun v => decide (FreePartCheck (rimPattern low mixed true v) P)) +
      rimPoints.countP fun v => decide (FreePartCheck (rimPattern low mixed false v) P)) % 2 = 1 := by
  decide +kernel

end FloerLinks.Detection
