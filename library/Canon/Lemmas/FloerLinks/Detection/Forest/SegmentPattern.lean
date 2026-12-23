/-
Lemmas only: the cells at the segments of the border of a square array.
-/
import Canon.Lemmas.FloerLinks.Detection.Forest.RingForest

/-!
# Cells at the segments of the border

Entered from inside, the cell at any segment of a side of a square array, the two at the ends
included, has the ends of the segment for its new points
(`FloerLinks.Detection.borderCell_newPoints`).  At an end the door is a side of the cell next to
it along the other side at the corner (`FloerLinks.Detection.cellAcross_cornerCell`), and no
such cell is one of the ring pattern but the one of its door
(`FloerLinks.Detection.IsRingPush.eq_door_of_borderCell`).
-/

open Grid.Cubical

namespace FloerLinks.Detection

variable {k j r x x' m m' : ℕ} {e e' d : CellSide}

/-- The side across the corner of the cell at the first or last segment of a side. -/
def turnSide : CellSide → ℕ → CellSide
  | .bottom, 0 | .top, 0 => .left
  | .bottom, _ | .top, _ => .right
  | .left, 0 | .right, 0 => .bottom
  | .left, _ | .right, _ => .top

/-- The segment of that side next to the cell at the corner. -/
def turnPlace (k : ℕ) : CellSide → ℕ
  | .bottom | .left => 1
  | .top | .right => k - 2

/-- The side turned to is another one and not the opposite one. -/
theorem turnSide_ne (e : CellSide) (x : ℕ) :
    turnSide e x ≠ e ∧ (turnSide e x).opposite ≠ e := by
  cases e <;> cases x <;> simp [turnSide, CellSide.opposite]

/-- Entered from inside, the cell at a segment lies in the array and has the ends of the segment
for its new points. -/
theorem borderCell_newPoints (hx : x < k) :
    ((borderCell k e x).1 < k ∧ (borderCell k e x).2 < k) ∧
      ∀ p, IsNewPoint (borderCell k e x) e.opposite p ↔
        p = borderPoint k e x ∨ p = borderPoint k e (x + 1) := by
  cases e <;> refine ⟨by simp [borderCell]; omega, fun p => ?_⟩ <;>
    simp [borderCell, borderPoint, CellSide.opposite, IsNewPoint, Prod.ext_iff] <;> omega

/-- **The cell at a corner is entered from the hanging cell round the corner.** -/
theorem cellAcross_cornerCell (hk : 4 ≤ k) (hx : x = 0 ∨ x + 1 = k) :
    cellAcross (borderCell k e x) e.opposite = borderCell k (turnSide e x) (turnPlace k e) ∧
      cellAcross (borderCell k e x) e.opposite ≠ borderCell k e x ∧
      borderPoint k e (if x = 0 then 0 else k) =
        borderPoint k (turnSide e x) (if turnPlace k e = 1 then 0 else k) := by
  have h₂ : ¬k - 2 = 1 := by omega
  rcases hx with rfl | hx
  · cases e <;> simp [turnSide, turnPlace, borderCell, borderPoint, cellAcross, CellSide.opposite,
      Prod.ext_iff, h₂] <;> omega
  · obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
    cases e <;> simp [turnSide, turnPlace, borderCell, borderPoint, cellAcross, CellSide.opposite,
      Prod.ext_iff, h₂] <;> omega

/-- A point within a side is on no other. -/
theorem borderPoint_inj (hm : 0 < m) (hm' : m < k) (hle : m' ≤ k)
    (h : borderPoint k e m = borderPoint k e' m') : e = e' ∧ m = m' := by
  cases e <;> cases e' <;> simp [borderPoint] at h ⊢ <;> omega

/-- Points of a side are apart. -/
theorem borderPoint_injective (h : borderPoint k e m = borderPoint k e m') : m = m' := by
  cases e <;> simp [borderPoint] at h <;> exact h

/-- The points within a side are not inner. -/
theorem not_isInnerPoint_borderPoint : ¬IsInnerPoint k (borderPoint k e m) := by
  cases e <;> simp [borderPoint, IsInnerPoint]

/-- Two segments have one cell only at a corner. -/
theorem borderCell_inj (hk : 2 ≤ k) (hx : x < k) (hx' : x' < k)
    (h : borderCell k e x = borderCell k e' x') :
    (e = e' ∧ x = x') ∨ ((x = 0 ∨ x + 1 = k) ∧ (x' = 0 ∨ x' + 1 = k)) := by
  cases e <;> cases e' <;> simp [borderCell] at h ⊢ <;> omega

/-- The only cell of the ring pattern at the border is that of its door. -/
theorem IsRingPush.eq_door_of_borderCell (hk : 7 ≤ k) (hj : 1 ≤ j) (hj' : j + 4 ≤ k)
    (h : IsRingPush k j (borderCell k e x) d r) : e = .bottom ∧ x = j := by
  cases e <;> simp [IsRingPush, borderCell] at h ⊢ <;> omega

end FloerLinks.Detection
