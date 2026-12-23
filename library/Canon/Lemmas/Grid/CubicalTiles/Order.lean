/-
Lemmas only: an order on the vertices of the cubical lattice in which every square is a tile.
-/
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Common

/-!
# The order that straightens lattice squares

The vertices of the lattice `ℤ³` are ordered first by the level `x + y + z`; within a level the
layers of odd height come first, from below and each from the right, and then the layers of even
height, from above and each from the left.  A square has a lowest vertex (`base`), a highest one
(`top`) and two middle ones, one after the other (`first`, `second`).  The two extreme vertices
bound an interval (`start`, `stop`), which runs around the back for upright squares whose base has
odd height.

The point of this order is `Grid.Cubical.Square.not_between`: no lattice edge has one end strictly
between the middle vertices of a square and the other strictly inside the interval of the extreme
ones.  So, when the vertices of one parity number the columns and those of the other parity the
rows of a grid, each square is a tile whose interior contains no lattice edge.
-/

namespace Grid.Cubical

/-- A vertex of the cubical lattice. -/
@[ext]
structure Vertex where
  /-- The first coordinate. -/
  x : ℤ
  /-- The second coordinate. -/
  y : ℤ
  /-- The height. -/
  z : ℤ
deriving DecidableEq

/-- The level of a vertex. -/
def Vertex.level (v : Vertex) : ℤ := v.x + v.y + v.z

/-- `v` comes before `w` within one level: odd heights first, upwards and from the right, then
even heights, downwards and from the left. -/
def PrecedesInLevel (v w : Vertex) : Prop :=
  (v.z % 2 = 1 ∧ w.z % 2 = 0) ∨
    (v.z % 2 = 1 ∧ w.z % 2 = 1 ∧ (v.z < w.z ∨ v.z = w.z ∧ w.x < v.x)) ∨
    (v.z % 2 = 0 ∧ w.z % 2 = 0 ∧ (w.z < v.z ∨ v.z = w.z ∧ v.x < w.x))

/-- `v` comes before `w` in the straightening order. -/
def Precedes (v w : Vertex) : Prop :=
  v.level < w.level ∨ v.level = w.level ∧ PrecedesInLevel v w

/-- Precedence is irreflexive. -/
theorem Precedes.irrefl (v : Vertex) : ¬ Precedes v v := by
  unfold Precedes PrecedesInLevel
  omega

/-- Precedence is asymmetric. -/
theorem Precedes.asymm {v w : Vertex} (h : Precedes v w) : ¬ Precedes w v := by
  unfold Precedes PrecedesInLevel at *
  omega

/-- Precedence is transitive. -/
theorem Precedes.trans {u v w : Vertex} (h : Precedes u v) (h' : Precedes v w) :
    Precedes u w := by
  unfold Precedes PrecedesInLevel at *
  omega

/-- Two different vertices are comparable. -/
theorem precedes_or_eq_or_precedes (v w : Vertex) : Precedes v w ∨ v = w ∨ Precedes w v := by
  rcases v with ⟨x, y, z⟩
  rcases w with ⟨x', y', z'⟩
  simp only [Precedes, PrecedesInLevel, Vertex.level, Vertex.mk.injEq]
  omega

/-- Two vertices are joined by an edge of the lattice. -/
def Adjacent (v w : Vertex) : Prop :=
  (v.x - w.x).natAbs + (v.y - w.y).natAbs + (v.z - w.z).natAbs = 1

/-- Adjacency is symmetric. -/
theorem Adjacent.symm {v w : Vertex} (h : Adjacent v w) : Adjacent w v := by
  unfold Adjacent at *
  omega

/-- The three coordinate planes, in one of which a square lies. -/
inductive Plane
  /-- The horizontal plane. -/
  | xy
  /-- The upright plane along the first axis. -/
  | xz
  /-- The upright plane along the second axis. -/
  | yz
deriving DecidableEq

/-- A square of the lattice, given by its lowest vertex and its plane. -/
@[ext]
structure Square where
  /-- The lowest vertex. -/
  base : Vertex
  /-- The plane of the square. -/
  plane : Plane
deriving DecidableEq

namespace Square

variable (s : Square)

/-- The highest vertex of a square. -/
def top : Vertex :=
  match s.plane with
  | .xy => ⟨s.base.x + 1, s.base.y + 1, s.base.z⟩
  | .xz => ⟨s.base.x + 1, s.base.y, s.base.z + 1⟩
  | .yz => ⟨s.base.x, s.base.y + 1, s.base.z + 1⟩

/-- The middle vertex of a square on the first axis of its plane. -/
def middle₁ : Vertex :=
  match s.plane with
  | .xy => ⟨s.base.x + 1, s.base.y, s.base.z⟩
  | .xz => ⟨s.base.x + 1, s.base.y, s.base.z⟩
  | .yz => ⟨s.base.x, s.base.y + 1, s.base.z⟩

/-- The middle vertex of a square on the second axis of its plane. -/
def middle₂ : Vertex :=
  match s.plane with
  | .xy => ⟨s.base.x, s.base.y + 1, s.base.z⟩
  | .xz => ⟨s.base.x, s.base.y, s.base.z + 1⟩
  | .yz => ⟨s.base.x, s.base.y, s.base.z + 1⟩

/-- The earlier of the two middle vertices. -/
def first : Vertex := if s.base.z % 2 = 1 then s.middle₁ else s.middle₂

/-- The later of the two middle vertices. -/
def second : Vertex := if s.base.z % 2 = 1 then s.middle₂ else s.middle₁

/-- The interval of the extreme vertices runs around the back. -/
def Wraps : Prop := s.plane ≠ .xy ∧ s.base.z % 2 = 1

instance : Decidable s.Wraps := inferInstanceAs (Decidable (_ ∧ _))

/-- The start of the interval of the extreme vertices. -/
def start : Vertex := if s.Wraps then s.top else s.base

/-- The end of the interval of the extreme vertices. -/
def stop : Vertex := if s.Wraps then s.base else s.top

/-- The middle vertices come in their order. -/
theorem precedes_first_second : Precedes s.first s.second := by
  obtain ⟨⟨x, y, z⟩, p⟩ := s
  rcases Int.emod_two_eq z with hz | hz <;> cases p <;>
    simp only [first, second, middle₁, middle₂, Precedes, PrecedesInLevel, Vertex.level, hz,
      ↓reduceIte, Int.reduceEq, and_true, true_and, and_false, false_and, or_false, false_or] <;>
    omega

/-- The level of the middle vertices. -/
theorem level_first_second :
    s.first.level = s.base.level + 1 ∧ s.second.level = s.base.level + 1 := by
  obtain ⟨⟨x, y, z⟩, p⟩ := s
  cases p <;> simp only [first, second, middle₁, middle₂] <;> split_ifs <;>
    simp only [Vertex.level] <;> omega

/-- The extreme vertices differ by two levels. -/
theorem level_top : s.top.level = s.base.level + 2 := by
  obtain ⟨⟨x, y, z⟩, p⟩ := s
  cases p <;> simp only [top, Vertex.level] <;> omega

/-- The two ends of the interval of the extreme vertices have levels two apart. -/
theorem level_start_stop :
    (s.start.level = s.base.level ∧ s.stop.level = s.base.level + 2) ∨
      (s.start.level = s.base.level + 2 ∧ s.stop.level = s.base.level) := by
  unfold start stop
  split_ifs <;> simp [s.level_top]

/-- Every middle vertex is joined to every extreme vertex. -/
theorem adjacent :
    Adjacent s.start s.first ∧ Adjacent s.start s.second ∧ Adjacent s.stop s.first ∧
      Adjacent s.stop s.second := by
  obtain ⟨⟨x, y, z⟩, p⟩ := s
  cases p <;> simp only [start, stop, first, second, middle₁, middle₂, top] <;> split_ifs <;>
    simp only [Adjacent] <;> omega

/-- `u` lies strictly inside the interval of the extreme vertices. -/
def InExtremeArc (u : Vertex) : Prop :=
  (Precedes s.start u ∧ Precedes u s.stop) ∨
    (Precedes s.stop s.start ∧ (Precedes s.start u ∨ Precedes u s.stop))

/-- The key property of the order: an edge with one end strictly between the middle vertices has
its other end outside the interval of the extreme vertices. -/
theorem not_between {u q : Vertex} (hq : Precedes s.first q) (hq' : Precedes q s.second)
    (hadj : Adjacent u q) : ¬ s.InExtremeArc u := by
  obtain ⟨⟨x, y, z⟩, p⟩ := s
  obtain ⟨a, b, c⟩ := q
  obtain ⟨a', b', c'⟩ := u
  rcases Int.emod_two_eq z with hz | hz <;> cases p <;>
    simp only [first, second, middle₁, middle₂, InExtremeArc, start, stop, Wraps, top, hz, ne_eq,
      reduceCtorEq, not_true_eq_false, not_false_eq_true, and_true, true_and, and_false, false_and,
      or_false, false_or,
      ↓reduceIte, Int.reduceEq, Precedes, PrecedesInLevel, Vertex.level, Adjacent] at hq hq' hadj ⊢ <;>
    omega

/-- A square is determined by the ends of the interval of its extreme vertices. -/
theorem eq_of_start_stop {s s' : Square} (h : s.start = s'.start) (h' : s.stop = s'.stop) :
    s = s' := by
  obtain ⟨⟨x, y, z⟩, p⟩ := s
  obtain ⟨⟨x', y', z'⟩, p'⟩ := s'
  cases p <;> cases p' <;>
    simp only [start, stop, top, Wraps, ne_eq, reduceCtorEq, not_true_eq_false, not_false_eq_true,
      true_and, false_and, ↓reduceIte] at h h' <;>
    (try split_ifs at h h') <;> simp only [Vertex.ext_iff] at h h' <;>
    simp only [Square.mk.injEq, Vertex.mk.injEq, reduceCtorEq, and_true, and_false] <;> omega

/-- A square is determined by its two middle vertices. -/
theorem eq_of_first_second {s s' : Square} (h : s.first = s'.first) (h' : s.second = s'.second) :
    s = s' := by
  obtain ⟨⟨x, y, z⟩, p⟩ := s
  obtain ⟨⟨x', y', z'⟩, p'⟩ := s'
  cases p <;> cases p' <;> simp only [first, second, middle₁, middle₂] at h h' <;>
    split_ifs at h h' <;> simp only [Vertex.ext_iff] at h h' <;>
    simp only [Square.mk.injEq, Vertex.mk.injEq, reduceCtorEq, and_true, and_false] <;> omega

/-- The middle vertices of one square are not the extreme vertices of another. -/
theorem not_start_stop_eq_first_second (s' : Square) :
    ¬ (s.start = s'.first ∧ s.stop = s'.second) := by
  rintro ⟨h, h'⟩
  have := congrArg Vertex.level h
  have := congrArg Vertex.level h'
  have := s.level_start_stop
  have := s'.level_first_second
  omega

end Square

end Grid.Cubical
