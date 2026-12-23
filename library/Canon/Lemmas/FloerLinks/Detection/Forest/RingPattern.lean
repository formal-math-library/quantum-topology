/-
Lemmas only: one tongue pattern that fills the inside of a refined square from any door.
-/
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Common

/-!
# The ring pattern

A square of odd side `k ≥ 7`, in coordinates `0` to `k`, is entered by a tongue across the segment
from `(j, 0)` to `(j + 1, 0)`, where `1 ≤ j` and `j + 4 ≤ k` (otherwise reflect it).  A ring of
pushed cells of width one runs from the door to the left round the square and back, leaving one
cell next to the door, and teeth hang from its upper part in every second column
(`FloerLinks.Detection.IsRingPush`).

* Every push but the first enters across a side of a push of less rank
  (`FloerLinks.Detection.IsRingPush.exists_parent`).
* The new points of the pushes are exactly the inner points, each once
  (`FloerLinks.Detection.existsUnique_ringPush`,
  `FloerLinks.Detection.IsRingPush.inner`).
* All segments next to the three other sides of the square, and all but two next to the side of
  the door, are sides of pushes across which nothing is entered, so they are on the curve and any
  pair of border points hangs from them
  (`FloerLinks.Detection.exists_ringPush_top` and the three others).

So the inside of a square needs no case distinction on what is owned on its border.
-/

namespace FloerLinks.Detection

/-- A side of a unit cell. -/
inductive CellSide
  /-- The side of least second coordinate. -/
  | bottom
  /-- The side of greatest second coordinate. -/
  | top
  /-- The side of least first coordinate. -/
  | left
  /-- The side of greatest first coordinate. -/
  | right
deriving DecidableEq

/-- The opposite side. -/
def CellSide.opposite : CellSide → CellSide
  | .bottom => .top
  | .top => .bottom
  | .left => .right
  | .right => .left

/-- The cell across a side. -/
def cellAcross (c : ℕ × ℕ) : CellSide → ℕ × ℕ
  | .bottom => (c.1, c.2 - 1)
  | .top => (c.1, c.2 + 1)
  | .left => (c.1 - 1, c.2)
  | .right => (c.1 + 1, c.2)

/-- The two corners of a cell opposite to the side by which it is entered. -/
def IsNewPoint (c : ℕ × ℕ) : CellSide → ℕ × ℕ → Prop
  | .bottom, p => p.2 = c.2 + 1 ∧ (p.1 = c.1 ∨ p.1 = c.1 + 1)
  | .top, p => p.2 = c.2 ∧ (p.1 = c.1 ∨ p.1 = c.1 + 1)
  | .left, p => p.1 = c.1 + 1 ∧ (p.2 = c.2 ∨ p.2 = c.2 + 1)
  | .right, p => p.1 = c.1 ∧ (p.2 = c.2 ∨ p.2 = c.2 + 1)

/-- The pushes of the ring pattern: a cell, the side by which it is entered and its rank. -/
def IsRingPush (k j : ℕ) (c : ℕ × ℕ) (d : CellSide) (r : ℕ) : Prop :=
  (c.1 = j ∧ c.2 < 2 ∧ d = .bottom ∧ r = c.2) ∨
  (1 ≤ c.1 ∧ c.1 < j ∧ c.2 = 1 ∧ d = .right ∧ r = 1 + (j - c.1)) ∨
  (c.1 = 1 ∧ 2 ≤ c.2 ∧ c.2 + 2 ≤ k ∧ d = .bottom ∧ r = j + c.2 - 1) ∨
  (2 ≤ c.1 ∧ c.1 + 2 ≤ k ∧ c.2 + 2 = k ∧ d = .left ∧ r + 4 = j + k + c.1) ∨
  (c.1 + 2 = k ∧ 1 ≤ c.2 ∧ c.2 + 3 ≤ k ∧ d = .top ∧ r + 8 + c.2 = j + 3 * k) ∨
  (j + 2 ≤ c.1 ∧ c.1 + 3 ≤ k ∧ c.2 = 1 ∧ d = .right ∧ r + 11 + c.1 = j + 4 * k) ∨
  (c.1 % 2 = 1 ∧ 3 ≤ c.1 ∧ c.1 + 4 ≤ k ∧ 3 ≤ c.2 ∧ c.2 + 3 ≤ k ∧ d = .top ∧
    r + 7 + c.2 = j + 3 * k)

variable {k j : ℕ} {c c' : ℕ × ℕ} {d d' : CellSide} {r r' : ℕ}

/-- The first push enters at the door. -/
theorem isRingPush_entry (k j : ℕ) : IsRingPush k j (j, 0) .bottom 0 :=
  Or.inl ⟨rfl, Nat.zero_lt_two, rfl, rfl⟩

/-- A cell is pushed once. -/
theorem IsRingPush.unique (hk : 7 ≤ k) (hj : 1 ≤ j) (hj' : j + 4 ≤ k)
    (h : IsRingPush k j c d r) (h' : IsRingPush k j c d' r') : d = d' ∧ r = r' := by
  obtain ⟨x, y⟩ := c
  unfold IsRingPush at h h'
  rcases h with ⟨a₁, a₂, rfl, a₃⟩ | ⟨a₁, a₂, a₃, rfl, a₄⟩ | ⟨a₁, a₂, a₃, rfl, a₄⟩ |
      ⟨a₁, a₂, a₃, rfl, a₄⟩ | ⟨a₁, a₂, a₃, rfl, a₄⟩ | ⟨a₁, a₂, a₃, rfl, a₄⟩ |
      ⟨a₁, a₂, a₃, a₄, a₅, rfl, a₆⟩ <;>
    rcases h' with ⟨b₁, b₂, rfl, b₃⟩ | ⟨b₁, b₂, b₃, rfl, b₄⟩ | ⟨b₁, b₂, b₃, rfl, b₄⟩ |
      ⟨b₁, b₂, b₃, rfl, b₄⟩ | ⟨b₁, b₂, b₃, rfl, b₄⟩ | ⟨b₁, b₂, b₃, rfl, b₄⟩ |
      ⟨b₁, b₂, b₃, b₄, b₅, rfl, b₆⟩ <;>
    simp only at * <;> first | omega | exact ⟨trivial, by omega⟩

/-- **Every push but the first hangs from one of less rank**, on a side by which that one is not
entered. -/
theorem IsRingPush.exists_parent (hk : 7 ≤ k) (hj : 1 ≤ j) (hj' : j + 4 ≤ k)
    (h : IsRingPush k j c d r) :
    c = (j, 0) ∨ ∃ d' r', IsRingPush k j (cellAcross c d) d' r' ∧ r' < r ∧ d' ≠ d.opposite := by
  obtain ⟨x, y⟩ := c
  simp only [IsRingPush] at h
  rcases h with ⟨rfl, hy, rfl, hr⟩ | ⟨h₁, h₂, rfl, rfl, rfl⟩ | ⟨rfl, h₂, h₃, rfl, rfl⟩ |
    ⟨h₁, h₂, h₃, rfl, h₅⟩ | ⟨h₁, h₂, h₃, rfl, h₅⟩ | ⟨h₁, h₂, h₃, rfl, h₅⟩ |
    ⟨h₁, h₂, h₃, h₄, h₅, rfl, h₇⟩
  · rcases Nat.eq_zero_or_pos y with rfl | hy'
    · exact Or.inl rfl
    · exact Or.inr ⟨.bottom, 0, Or.inl ⟨rfl, by simp [cellAcross]; omega, rfl,
        by simp [cellAcross]; omega⟩, by omega, by decide⟩
  · refine Or.inr ?_
    rcases Nat.eq_or_lt_of_le (show x + 1 ≤ j by omega) with hx | hx
    · exact ⟨.bottom, 1, Or.inl ⟨by simpa [cellAcross], by simp [cellAcross], rfl, rfl⟩,
        by omega, by decide⟩
    · exact ⟨.right, 1 + (j - (x + 1)), Or.inr (Or.inl ⟨by simp [cellAcross],
        by simpa [cellAcross], rfl, rfl, rfl⟩), by omega, by decide⟩
  · refine Or.inr ?_
    rcases Nat.eq_or_lt_of_le h₂ with hy | hy
    · rcases Nat.eq_or_lt_of_le hj with hj₁ | hj₁
      · exact ⟨.bottom, 1, Or.inl ⟨by simpa [cellAcross], by simp [cellAcross]; omega, rfl,
          by simp [cellAcross]; omega⟩, by omega, by decide⟩
      · exact ⟨.right, 1 + (j - 1), Or.inr (Or.inl ⟨by simp [cellAcross],
          by simpa [cellAcross], by simp [cellAcross]; omega, rfl, rfl⟩), by omega, by decide⟩
    · exact ⟨.bottom, j + (y - 1) - 1, Or.inr (Or.inr (Or.inl ⟨by simp [cellAcross],
        by simp [cellAcross]; omega, by simp [cellAcross]; omega, rfl,
        by simp [cellAcross]⟩)), by omega, by decide⟩
  · refine Or.inr ?_
    rcases Nat.eq_or_lt_of_le h₁ with hx | hx
    · exact ⟨.bottom, j + y - 1, Or.inr (Or.inr (Or.inl ⟨by simp [cellAcross]; omega,
        by simp [cellAcross]; omega, by simp [cellAcross]; omega, rfl, rfl⟩)),
        by omega, by decide⟩
    · exact ⟨.left, r - 1, Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [cellAcross]; omega,
        by simp [cellAcross]; omega, by simpa [cellAcross], rfl,
        by simp [cellAcross]; omega⟩))), by omega, by decide⟩
  · refine Or.inr ?_
    rcases Nat.eq_or_lt_of_le h₃ with hy | hy
    · exact ⟨.left, j + 2 * k - 6, Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [cellAcross]; omega,
        by simp [cellAcross]; omega, by simp [cellAcross]; omega, rfl,
        by simp [cellAcross]; omega⟩))), by omega, by decide⟩
    · exact ⟨.top, r - 1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simpa [cellAcross],
        by simp [cellAcross], by simp [cellAcross]; omega, rfl,
        by simp [cellAcross]; omega⟩)))), by omega, by decide⟩
  · refine Or.inr ?_
    rcases Nat.eq_or_lt_of_le h₂ with hx | hx
    · exact ⟨.top, j + 3 * k - 9, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by simp [cellAcross]; omega, by simp [cellAcross]; omega, by simp [cellAcross]; omega,
          rfl, by simp [cellAcross]; omega⟩)))), by omega, by decide⟩
    · exact ⟨.right, r - 1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by simp [cellAcross]; omega, by simp [cellAcross]; omega, by simpa [cellAcross],
          rfl, by simp [cellAcross]; omega⟩))))), by omega, by decide⟩
  · refine Or.inr ?_
    rcases Nat.eq_or_lt_of_le h₅ with hy | hy
    · exact ⟨.left, j + k + x - 4, Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [cellAcross]; omega,
        by simp [cellAcross]; omega, by simp [cellAcross]; omega, rfl,
        by simp [cellAcross]; omega⟩))), by omega, by decide⟩
    · exact ⟨.top, r - 1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨by simpa [cellAcross], by simpa [cellAcross], by simpa [cellAcross],
          by simp [cellAcross]; omega, by simp [cellAcross]; omega, rfl,
          by simp [cellAcross]; omega⟩))))), by omega, by decide⟩

/-- The new points are inner points. -/
theorem IsRingPush.inner (hk : 7 ≤ k) (hj : 1 ≤ j) (hj' : j + 4 ≤ k)
    (h : IsRingPush k j c d r) {p : ℕ × ℕ} (hp : IsNewPoint c d p) :
    0 < p.1 ∧ p.1 < k ∧ 0 < p.2 ∧ p.2 < k := by
  obtain ⟨x, y⟩ := c
  obtain ⟨a, b⟩ := p
  simp only [IsRingPush] at h
  cases d <;> simp only [IsNewPoint, reduceCtorEq, false_and, and_false, false_or, or_false,
    true_and] at h hp <;> simp only <;> omega

/-- **Every inner point is new in exactly one push.** -/
theorem existsUnique_ringPush (hodd : k % 2 = 1) (hk : 7 ≤ k) (hj : 1 ≤ j) (hj' : j + 4 ≤ k)
    {p : ℕ × ℕ} (hp : 0 < p.1 ∧ p.1 < k ∧ 0 < p.2 ∧ p.2 < k) :
    ∃! c : ℕ × ℕ, ∃ d r, IsRingPush k j c d r ∧ IsNewPoint c d p := by
  obtain ⟨a, b⟩ := p
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hp
  refine existsUnique_of_exists_of_unique ?_ ?_
  · simp only at h₁ h₂ h₃ h₄
    by_cases hlow : b ≤ 2
    · by_cases hjj : a = j ∨ a = j + 1
      · exact ⟨(j, b - 1), .bottom, b - 1, Or.inl ⟨rfl, by simp; omega, rfl, rfl⟩,
          by simp [IsNewPoint]; omega⟩
      by_cases hl : a < j
      · exact ⟨(a, 1), .right, 1 + (j - a),
          Or.inr (Or.inl ⟨h₁, hl, rfl, rfl, rfl⟩), by simp [IsNewPoint]; omega⟩
      by_cases hb : k ≤ a + 2 ∧ 1 ≤ b
      · exact ⟨(k - 2, b), .top, j + 3 * k - 8 - b, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨by simp; omega, by simpa using hb.2, by simp; omega, rfl, by simp; omega⟩)))),
          by simp [IsNewPoint]; omega⟩
      · exact ⟨(a, 1), .right, j + 4 * k - 11 - a, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨by simp; omega, by simp; omega, rfl, rfl, by simp; omega⟩))))),
          by simp [IsNewPoint]; omega⟩
    by_cases hleft : a ≤ 2
    · exact ⟨(1, b - 1), .bottom, j + (b - 1) - 1, Or.inr (Or.inr (Or.inl
        ⟨rfl, by simp; omega, by simp; omega, rfl, rfl⟩)), by simp [IsNewPoint]; omega⟩
    by_cases hup : k ≤ b + 2
    · exact ⟨(a - 1, k - 2), .left, j + k + (a - 1) - 4, Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by simp; omega, by simp; omega, by simp; omega, rfl, by simp; omega⟩))),
        by simp [IsNewPoint]; omega⟩
    by_cases hright : k ≤ a + 2
    · exact ⟨(k - 2, b), .top, j + 3 * k - 8 - b, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by simp; omega, by simp; omega, by simp; omega, rfl, by simp; omega⟩)))),
        by simp [IsNewPoint]; omega⟩
    · rcases Nat.mod_two_eq_zero_or_one a with ha | ha
      · exact ⟨(a - 1, b), .top, j + 3 * k - 7 - b, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨by simp; omega, by simp; omega, by simp; omega, by simp; omega, by simp; omega, rfl,
            by simp; omega⟩))))), by simp [IsNewPoint]; omega⟩
      · exact ⟨(a, b), .top, j + 3 * k - 7 - b, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨by simp; omega, by simp; omega, by simp; omega, by simp; omega, by simp; omega, rfl,
            by simp; omega⟩))))), by simp [IsNewPoint]⟩
  · rintro ⟨x, y⟩ ⟨x', y'⟩ ⟨e, r, h, hn⟩ ⟨e', r', h', hn'⟩
    simp only [IsRingPush] at h h'
    cases e <;> cases e' <;>
      simp only [IsNewPoint, reduceCtorEq, false_and, and_false, false_or, or_false, true_and]
        at h h' hn hn' <;>
      simp only [Prod.mk.injEq] <;> omega

/-- Segments next to the top side are sides of pushes not entered there. -/
theorem exists_ringPush_top (hk : 7 ≤ k) {x : ℕ} (hx : 1 ≤ x) (hx' : x + 2 ≤ k) :
    ∃ d r, IsRingPush k j (x, k - 2) d r ∧ d ≠ .top := by
  rcases Nat.eq_or_lt_of_le hx with h | h
  · exact ⟨.bottom, j + (k - 2) - 1, Or.inr (Or.inr (Or.inl
      ⟨h.symm, by simp; omega, by simp; omega, rfl, rfl⟩)), by decide⟩
  · exact ⟨.left, j + k + x - 4, Or.inr (Or.inr (Or.inr (Or.inl
      ⟨h, hx', by simp; omega, rfl, by simp; omega⟩))), by decide⟩

/-- Segments next to the left side are sides of pushes not entered there. -/
theorem exists_ringPush_left (hj : 1 ≤ j) {y : ℕ} (hy : 1 ≤ y) (hy' : y + 2 ≤ k) :
    ∃ d r, IsRingPush k j (1, y) d r ∧ d ≠ .left := by
  rcases Nat.eq_or_lt_of_le hy with h | h
  · rcases Nat.eq_or_lt_of_le hj with hj₁ | hj₁
    · exact ⟨.bottom, y, Or.inl ⟨hj₁, by simp; omega, rfl, rfl⟩, by decide⟩
    · exact ⟨.right, 1 + (j - 1), Or.inr (Or.inl ⟨le_rfl, hj₁, h.symm, rfl, rfl⟩), by decide⟩
  · exact ⟨.bottom, j + y - 1, Or.inr (Or.inr (Or.inl ⟨rfl, h, hy', rfl, rfl⟩)), by decide⟩

/-- Segments next to the right side are sides of pushes not entered there. -/
theorem exists_ringPush_right (hk : 7 ≤ k) {y : ℕ} (hy : 1 ≤ y) (hy' : y + 2 ≤ k) :
    ∃ d r, IsRingPush k j (k - 2, y) d r ∧ d ≠ .right := by
  rcases Nat.eq_or_lt_of_le hy' with h | h
  · exact ⟨.left, j + k + (k - 2) - 4, Or.inr (Or.inr (Or.inr (Or.inl
      ⟨by simp; omega, by simp; omega, h, rfl, by simp; omega⟩))), by decide⟩
  · exact ⟨.top, j + 3 * k - 8 - y, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨by simp; omega, hy, by simp; omega, rfl, by simp; omega⟩)))), by decide⟩

/-- All but two segments next to the side of the door are sides of pushes not entered there. -/
theorem exists_ringPush_bottom (hk : 7 ≤ k) {x : ℕ} (hx : 1 ≤ x) (hx' : x + 2 ≤ k)
    (hj : x < j ∨ j + 2 ≤ x) : ∃ d r, IsRingPush k j (x, 1) d r ∧ d ≠ .bottom := by
  rcases hj with h | h
  · exact ⟨.right, 1 + (j - x), Or.inr (Or.inl ⟨hx, h, rfl, rfl, rfl⟩), by decide⟩
  rcases Nat.eq_or_lt_of_le hx' with h' | h'
  · exact ⟨.top, j + 3 * k - 9, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨h', le_rfl, by simp; omega, rfl, by simp; omega⟩)))), by decide⟩
  · exact ⟨.right, j + 4 * k - 11 - x, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨h, by simp; omega, rfl, rfl, by simp; omega⟩))))), by decide⟩

end FloerLinks.Detection
