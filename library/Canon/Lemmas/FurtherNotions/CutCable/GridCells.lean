/-
The grid of crossings that replaces a crossing in a cable, seen from any side.
-/
import Canon.Lemmas.Diagram.CableSide

/-!
# The grid of a crossing in a cable

In a cable a crossing is replaced by a grid of crossings.  Each of them has a place counted from a
chosen side of the grid, and in these places the arcs and the sides look alike for all four sides.

## Main definitions

* `FurtherNotions.CutCable.gridCell`: the crossing at a place.

## Main results

* `FurtherNotions.CutCable.cableEdge_gridCell_right`, `FurtherNotions.CutCable.cableEdge_gridCell_left`: the
  arcs of the grid.
* `FurtherNotions.CutCable.cableEntry_eq` and its companions: the four sides.
-/

namespace FurtherNotions.CutCable

open Diagram Diagram.PD

variable {P : PD} {m : P.Component → ℕ}

/-- The crossing in the grid of `d.1` that lies `a` steps behind the position `b` of the side
`d.2`. -/
def gridCell (m : P.Component → ℕ) (d : P.Dart) (a b : ℕ) : P.Crossing × ℕ × ℕ :=
  if d.2 = 0 then (d.1, a, b)
  else if d.2 = 1 then (d.1, b, P.strandMult m (d.1, 0) - 1 - a)
  else if d.2 = 2 then (d.1, P.strandMult m (d.1, 1) - 1 - a, P.strandMult m (d.1, 0) - 1 - b)
  else (d.1, P.strandMult m (d.1, 1) - 1 - b, a)

/-- The four residues modulo four. -/
theorem zmod_four_cases : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide

/-- They are different, and this is how they add. -/
theorem zmod_four_table : ((1 : ZMod 4) ≠ 0 ∧ (2 : ZMod 4) ≠ 0 ∧ (2 : ZMod 4) ≠ 1 ∧
    (3 : ZMod 4) ≠ 0 ∧ (3 : ZMod 4) ≠ 1 ∧ (3 : ZMod 4) ≠ 2) ∧
    ((1 : ZMod 4) + 1 = 2 ∧ (2 : ZMod 4) + 1 = 3 ∧ (3 : ZMod 4) + 1 = 0) ∧
    ((1 : ZMod 4) + 2 = 3 ∧ (2 : ZMod 4) + 2 = 0 ∧ (3 : ZMod 4) + 2 = 1) ∧
    (1 : ZMod 4) + 3 = 0 ∧ (2 : ZMod 4) + 3 = 1 ∧ (3 : ZMod 4) + 3 = 2 := by decide

variable {d : P.Dart} {a b p : ℕ}

/-- It belongs to the grid. -/
theorem gridCell_fst : (gridCell m d a b).1 = d.1 := by
  unfold gridCell
  split_ifs <;> rfl

/-- These are crossings of the cable. -/
theorem gridCell_valid (ha : a < P.strandMult m (P.rot d)) (hb : b < P.strandMult m d) :
    P.CableValid m (gridCell m d a b) := by
  obtain ⟨c, i⟩ := d
  have e2 := P.strandMult_two m c
  have e3 := P.strandMult_three m c
  rcases zmod_four_cases i with rfl | rfl | rfl | rfl <;>
    simp [gridCell, CableValid, PD.rot, zmod_four_table] at ha hb ⊢ <;> omega

/-- Different places are different crossings. -/
theorem gridCell_inj {a' b' : ℕ} (ha : a < P.strandMult m (P.rot d)) (hb : b < P.strandMult m d)
    (ha' : a' < P.strandMult m (P.rot d)) (hb' : b' < P.strandMult m d)
    (h : gridCell m d a b = gridCell m d a' b') : a = a' ∧ b = b' := by
  obtain ⟨c, i⟩ := d
  have e2 := P.strandMult_two m c
  have e3 := P.strandMult_three m c
  rcases zmod_four_cases i with rfl | rfl | rfl | rfl <;>
    simp [gridCell, PD.rot, zmod_four_table] at ha hb ha' hb' h <;> omega

/-- The side `d.2` of the grid. -/
theorem cableEntry_eq : P.cableEntry m d p = (gridCell m d 0 p, d.2) := by
  obtain ⟨c, i⟩ := d
  rcases zmod_four_cases i with rfl | rfl | rfl | rfl <;>
    simp [gridCell, cableEntry, zmod_four_table]

/-- The next side of the grid. -/
theorem cableEntry_rot_eq : P.cableEntry m (P.rot d) p =
    (gridCell m d p (P.strandMult m d - 1), d.2 + 1) := by
  obtain ⟨c, i⟩ := d
  have e2 := P.strandMult_two m c
  have e3 := P.strandMult_three m c
  rcases zmod_four_cases i with rfl | rfl | rfl | rfl <;>
    simp [gridCell, cableEntry, PD.rot, zmod_four_table, e2, e3]

/-- The opposite side of the grid. -/
theorem cableEntry_opp_eq (hp : p < P.strandMult m d) : P.cableEntry m (P.opp d) p =
    (gridCell m d (P.strandMult m (P.rot d) - 1) (P.strandMult m d - 1 - p), d.2 + 2) := by
  obtain ⟨c, i⟩ := d
  have e2 := P.strandMult_two m c
  have e3 := P.strandMult_three m c
  rcases zmod_four_cases i with rfl | rfl | rfl | rfl <;>
    simp [gridCell, cableEntry, PD.rot, PD.opp, zmod_four_table, e2, e3] at hp ⊢ <;> omega

/-- The side before. -/
theorem cableEntry_opp_rot_eq (hp : p < P.strandMult m (P.rot d)) :
    P.cableEntry m (P.opp (P.rot d)) p =
      (gridCell m d (P.strandMult m (P.rot d) - 1 - p) 0, d.2 + 3) := by
  obtain ⟨c, i⟩ := d
  have e2 := P.strandMult_two m c
  have e3 := P.strandMult_three m c
  rcases zmod_four_cases i with rfl | rfl | rfl | rfl <;>
    simp [gridCell, cableEntry, PD.rot, PD.opp, zmod_four_table, e2, e3] at hp ⊢ <;> omega

/-- The arcs along the side. -/
theorem cableEdge_gridCell_right (ha : a < P.strandMult m (P.rot d))
    (hb : b + 1 < P.strandMult m d) :
    P.cableEdge m (gridCell m d a b, d.2 + 1) = (gridCell m d a (b + 1), d.2 + 3) := by
  obtain ⟨c, i⟩ := d
  have e2 := P.strandMult_two m c
  have e3 := P.strandMult_three m c
  obtain ⟨⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, ⟨a₁, a₂, a₃⟩, -, b₁, b₂, b₃⟩ := zmod_four_table
  rcases zmod_four_cases i with rfl | rfl | rfl | rfl <;>
    simp only [gridCell, cableEdge, PD.rot, h₁, h₂, h₃, h₄, h₅, h₆, a₁, a₂, a₃, b₁, b₂, b₃, if_true,
      if_false, zero_add] at ha hb ⊢ <;>
      rw [if_pos (by omega)] <;> simp only [Prod.mk.injEq, true_and, and_true] <;> omega

/-- The arcs into the grid. -/
theorem cableEdge_gridCell_left (ha : a + 1 < P.strandMult m (P.rot d))
    (hb : b < P.strandMult m d) :
    P.cableEdge m (gridCell m d a b, d.2 + 2) = (gridCell m d (a + 1) b, d.2) := by
  obtain ⟨c, i⟩ := d
  have e2 := P.strandMult_two m c
  have e3 := P.strandMult_three m c
  obtain ⟨⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, ⟨a₁, a₂, a₃⟩, ⟨b₁, b₂, b₃⟩, -⟩ := zmod_four_table
  rcases zmod_four_cases i with rfl | rfl | rfl | rfl <;>
    simp only [gridCell, cableEdge, PD.rot, h₁, h₂, h₃, h₄, h₅, h₆, a₁, a₂, a₃, b₁, b₂, b₃, if_true,
      if_false, zero_add] at ha hb ⊢ <;>
      rw [if_pos (by omega)] <;> simp only [Prod.mk.injEq, true_and, and_true] <;> omega

/-- The points of a grid on its sides, counted from the side `d`. -/
theorem of_gridCell_eq_cableEntry {d' : P.Dart} {q : ZMod 4} (ha : a < P.strandMult m (P.rot d))
    (hb : b < P.strandMult m d) (hp : p < P.strandMult m d')
    (h : P.cableEntry m d' p = (gridCell m d a b, d.2 + q)) :
    (q = 0 → a = 0) ∧ (q = 1 → b + 1 = P.strandMult m d) ∧
      (q = 2 → a + 1 = P.strandMult m (P.rot d)) ∧ (q = 3 → b = 0) := by
  obtain rfl : d' = (d.1, d.2 + q) := Prod.ext
    ((P.cableEntry_fst m d' p).symm.trans ((congrArg (fun x => x.1.1) h).trans gridCell_fst))
    ((P.cableEntry_snd m d' p).symm.trans (congrArg Prod.snd h))
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl
  · have h0 : ((d.1, d.2 + 0) : P.Dart) = d := Prod.ext rfl (add_zero _)
    rw [h0] at h hp
    rw [cableEntry_eq] at h
    exact (gridCell_inj (by omega) hp ha hb (congrArg Prod.fst h)).1.symm
  · have h1 : ((d.1, d.2 + 1) : P.Dart) = P.rot d := rfl
    rw [h1] at h hp
    rw [cableEntry_rot_eq] at h
    have := (gridCell_inj hp (by omega) ha hb (congrArg Prod.fst h)).2
    omega
  · have h2 : ((d.1, d.2 + 2) : P.Dart) = P.opp d := rfl
    rw [h2] at h hp
    rw [strandMult_opp] at hp
    rw [cableEntry_opp_eq hp] at h
    have := (gridCell_inj (by omega) (by omega) ha hb (congrArg Prod.fst h)).1
    omega
  · have h3 : ((d.1, d.2 + 3) : P.Dart) = P.opp (P.rot d) :=
      Prod.ext rfl (by
        change d.2 + 3 = d.2 + 1 + 2
        rw [add_assoc]
        rfl)
    rw [h3] at h hp
    rw [strandMult_opp] at hp
    rw [cableEntry_opp_rot_eq hp] at h
    exact (gridCell_inj (by omega) (by omega) ha hb (congrArg Prod.fst h)).2.symm

end FurtherNotions.CutCable
