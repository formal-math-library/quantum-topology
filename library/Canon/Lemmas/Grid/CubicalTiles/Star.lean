/-
Lemmas only: the cyclic order of the six neighbours of a lattice vertex and the crossings of the
twelve squares there with the eight triangles of neighbours.
-/
import Canon.Lemmas.Grid.CubicalTiles.Order
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# The star of a vertex

The eight triangles formed by the neighbours of a vertex `a` are crossed by the tiles of the
twelve squares at `a` with the same signed numbers as by a small loop round `a`
(`Grid.Cubical.localIdentity`).  The statement is invariant under the translations that keep the
parities of the level and of the height, so it is checked at two vertices.
-/

open Finset

namespace Grid.Cubical

/-- `w` lies strictly inside the cyclic interval from `u` to `v` of the straightening order. -/
def Between (u v w : Vertex) : Prop :=
  (Precedes u w ∧ Precedes w v) ∨ (Precedes v u ∧ (Precedes u w ∨ Precedes w v))

instance (v w : Vertex) : Decidable (Precedes v w) := by
  unfold Precedes PrecedesInLevel; infer_instance

instance (u v w : Vertex) : Decidable (Between u v w) := by
  unfold Between; infer_instance

/-- The interval from `B` to `T` lies in the one from `b` to `t`. -/
def Nested (B T b t : Vertex) : Prop :=
  (B = b ∨ Between b t B) ∧ (T = t ∨ Between b t T) ∧ ¬ Between B T b

instance (B T b t : Vertex) : Decidable (Nested B T b t) := by
  unfold Nested; infer_instance

/-- The vertex translated by another. -/
def Vertex.translate (d v : Vertex) : Vertex := ⟨v.x + d.x, v.y + d.y, v.z + d.z⟩

/-- Translations of even height keep the order. -/
theorem precedes_translate {d : Vertex} (hd : d.z % 2 = 0) (v w : Vertex) :
    Precedes (d.translate v) (d.translate w) ↔ Precedes v w := by
  simp only [Vertex.translate, Precedes, PrecedesInLevel, Vertex.level]
  omega

namespace Square

variable (s : Square)

/-- The vertex numbering the left column of the tile of the square. -/
def colStart : Vertex := if s.base.level % 2 = 0 then s.start else s.first

/-- The vertex numbering the right column of the tile of the square. -/
def colStop : Vertex := if s.base.level % 2 = 0 then s.stop else s.second

/-- The vertex numbering the bottom row of the tile of the square. -/
def rowStart : Vertex := if s.base.level % 2 = 0 then s.first else s.start

/-- The vertex numbering the top row of the tile of the square. -/
def rowStop : Vertex := if s.base.level % 2 = 0 then s.second else s.stop

/-- The square translated. -/
def translate (d : Vertex) (s : Square) : Square := ⟨d.translate s.base, s.plane⟩

/-- The normal direction on whose side lies the corrected copy of the row diagonal: the normal
component of the product of the column diagonal with the edge to the bottom row. -/
def sideSign : ℤ :=
  let u : Vertex := ⟨s.colStop.x - s.colStart.x, s.colStop.y - s.colStart.y,
    s.colStop.z - s.colStart.z⟩
  let v : Vertex := ⟨s.rowStart.x - s.colStart.x, s.rowStart.y - s.colStart.y,
    s.rowStart.z - s.colStart.z⟩
  match s.plane with
  | .xy => u.x * v.y - u.y * v.x
  | .xz => u.z * v.x - u.x * v.z
  | .yz => u.y * v.z - u.z * v.y

variable {d : Vertex} (hd : d.z % 2 = 0)

include hd in
/-- Translations of even height and level commute with the ends of the tile. -/
theorem ends_translate (hl : d.level % 2 = 0) :
    (s.translate d).colStart = d.translate s.colStart ∧
      (s.translate d).colStop = d.translate s.colStop ∧
      (s.translate d).rowStart = d.translate s.rowStart ∧
      (s.translate d).rowStop = d.translate s.rowStop := by
  obtain ⟨⟨x, y, z⟩, p⟩ := s
  have e : (x + d.x + (y + d.y) + (z + d.z)) % 2 = (x + y + z) % 2 := by
    simp only [Vertex.level] at hl
    omega
  have e' : (z + d.z) % 2 = z % 2 := by omega
  rcases Int.emod_two_eq z with hz | hz <;> rcases Int.emod_two_eq (x + y + z) with hp | hp <;>
    cases p <;>
    simp only [colStart, colStop, rowStart, rowStop, start, stop, first, second, Wraps, top,
      middle₁, middle₂, translate, Vertex.translate, Vertex.level, e, e', hz, hp, ne_eq,
      reduceCtorEq, not_true_eq_false, not_false_eq_true, true_and, and_false,
      and_true, ↓reduceIte, Int.reduceEq, Vertex.mk.injEq] <;>
    omega

end Square

/-- The sign of a direction. -/
def dirSign (b : Bool) : ℤ := if b then 1 else -1

/-- The square at `a` in a plane, towards the sides chosen on its two axes. -/
def squareAt (a : Vertex) : Plane → Bool → Bool → Square
  | .xy, i, j => ⟨⟨a.x + if i then 0 else -1, a.y + if j then 0 else -1, a.z⟩, .xy⟩
  | .xz, i, j => ⟨⟨a.x + if i then 0 else -1, a.y, a.z + if j then 0 else -1⟩, .xz⟩
  | .yz, i, j => ⟨⟨a.x, a.y + if i then 0 else -1, a.z + if j then 0 else -1⟩, .yz⟩

/-- An octant at a vertex, by its three signs. -/
abbrev Octant : Type := Bool × Bool × Bool

/-- The three neighbours of `a` in an octant. -/
def octantRow (a : Vertex) (o : Octant) : Fin 3 → Vertex :=
  ![⟨a.x + dirSign o.1, a.y, a.z⟩, ⟨a.x, a.y + dirSign o.2.1, a.z⟩, ⟨a.x, a.y, a.z + dirSign o.2.2⟩]

/-- The three squares at `a` of an octant; the square `i` joins the neighbours `i` and `i + 1`. -/
def octantSquare (a : Vertex) (o : Octant) : Fin 3 → Square :=
  ![squareAt a .xy o.1 o.2.1, squareAt a .yz o.2.1 o.2.2, squareAt a .xz o.1 o.2.2]

/-- The sign of an edge of the triangle of an octant. -/
def octantSign (a : Vertex) (o : Octant) (i : Fin 3) : ℤ :=
  if (octantSquare a o i).rowStart = octantRow a o i then 1 else -1

/-- Whether the octant lies on the corrected side of its square. -/
def octantSide (a : Vertex) (o : Octant) (i : Fin 3) : Bool :=
  decide (dirSign (![o.2.2, o.1, o.2.1] i) = (octantSquare a o i).sideSign)

/-- The end at which the triangle of an octant winds. -/
def octantAtLeft (a : Vertex) (o : Octant) : Bool := xor o.1 (decide (a.z % 2 = 1))

/-- The winding number of the triangle of an octant. -/
def octantWinding (a : Vertex) (o : Octant) : ℤ :=
  ∑ i, octantSign a o i *
    if Precedes (octantSquare a o i).rowStop (octantSquare a o i).rowStart then 1 else 0

/-- Crossing of two squares at the vertex `a`, read off the rows. -/
def CrossesAt (a : Vertex) (s t : Square) : Prop :=
  (s.colStart = a ↔ t.colStart = a) ∧ Nested t.rowStart t.rowStop s.rowStart s.rowStop ∧ s ≠ t

instance (a : Vertex) (s t : Square) : Decidable (CrossesAt a s t) := by
  unfold CrossesAt; infer_instance

/-- The crossing identity of an octant with a square at `a`. -/
def LocalIdentity (a : Vertex) (o : Octant) (t : Square) : Prop :=
  ∑ i, octantSign a o i * ((if CrossesAt a (octantSquare a o i) t then 1 else 0) +
      if octantSquare a o i = t then (if octantSide a o i then 1 else 0) else 0) =
    octantWinding a o * if octantAtLeft a o then (if t.colStart = a then 1 else 0)
      else (if t.colStop = a then 1 else 0)

instance (a : Vertex) (o : Octant) (t : Square) : Decidable (LocalIdentity a o t) := by
  unfold LocalIdentity; infer_instance

/-- The identity at the two model vertices. -/
theorem localIdentity_model :
    ∀ z : Bool, ∀ o : Octant, ∀ i j : Bool, ∀ p : Fin 3,
      LocalIdentity (if z then ⟨1, 0, 1⟩ else ⟨0, 0, 0⟩) o
        (squareAt (if z then ⟨1, 0, 1⟩ else ⟨0, 0, 0⟩) (![Plane.xy, Plane.xz, Plane.yz] p) i j) := by
  decide +kernel

/-- The squares of an octant at a model vertex have it as a column and the neighbours as rows. -/
theorem octantSquare_ends_model :
    ∀ z : Bool, ∀ o : Octant, ∀ k : Fin 3,
      let a : Vertex := if z then ⟨1, 0, 1⟩ else ⟨0, 0, 0⟩
      ((octantSquare a o k).colStart = a ∨ (octantSquare a o k).colStop = a) ∧
        ((octantSign a o k = 1 ∧ (octantSquare a o k).rowStart = octantRow a o k ∧
            (octantSquare a o k).rowStop = octantRow a o (k + 1)) ∨
          (octantSign a o k = -1 ∧ (octantSquare a o k).rowStop = octantRow a o k ∧
            (octantSquare a o k).rowStart = octantRow a o (k + 1))) := by
  decide +kernel

/-- A vertex of even level is a model vertex moved by an even translation. -/
theorem exists_eq_translate_model {a : Vertex} (ha : a.level % 2 = 0) :
    ∃ z : Bool, ∃ d : Vertex, d.z % 2 = 0 ∧ d.level % 2 = 0 ∧
      a = d.translate (if z then ⟨1, 0, 1⟩ else ⟨0, 0, 0⟩) := by
  obtain ⟨x, y, z⟩ := a
  simp only [Vertex.level] at ha
  rcases Int.emod_two_eq z with hz | hz
  · refine ⟨false, ⟨x, y, z⟩, hz, ha, ?_⟩
    simp [Vertex.translate]
  · refine ⟨true, ⟨x - 1, y, z - 1⟩, ?_, ?_, ?_⟩
    · show (z - 1) % 2 = 0
      omega
    · show (x - 1 + y + (z - 1)) % 2 = 0
      omega
    · simp [Vertex.translate]

/-- Translating a vertex is injective. -/
theorem translate_inj (d v w : Vertex) : d.translate v = d.translate w ↔ v = w := by
  simp [Vertex.translate, Vertex.ext_iff]

/-- The squares of an octant move with the vertex. -/
theorem octantSquare_translate (d a : Vertex) (o : Octant) (k : Fin 3) :
    octantSquare (d.translate a) o k = (octantSquare a o k).translate d := by
  fin_cases k <;>
    simp [octantSquare, squareAt, Square.translate, Vertex.translate, Vertex.mk.injEq] <;> omega

/-- The neighbours in an octant move with the vertex. -/
theorem octantRow_translate (d a : Vertex) (o : Octant) (k : Fin 3) :
    octantRow (d.translate a) o k = d.translate (octantRow a o k) := by
  fin_cases k <;> simp [octantRow, Vertex.translate] <;> omega

/-- The squares of an octant at a vertex of even level have it as a column and join the
neighbours as rows. -/
theorem octantSquare_ends {a : Vertex} (ha : a.level % 2 = 0) (o : Octant) (k : Fin 3) :
    ((octantSquare a o k).colStart = a ∨ (octantSquare a o k).colStop = a) ∧
      ((octantSign a o k = 1 ∧ (octantSquare a o k).rowStart = octantRow a o k ∧
          (octantSquare a o k).rowStop = octantRow a o (k + 1)) ∨
        (octantSign a o k = -1 ∧ (octantSquare a o k).rowStop = octantRow a o k ∧
          (octantSquare a o k).rowStart = octantRow a o (k + 1))) := by
  obtain ⟨z, d, hd, hl, rfl⟩ := exists_eq_translate_model ha
  obtain ⟨h₁, h₂, h₃, h₄⟩ := Square.ends_translate
    (octantSquare (if z then ⟨1, 0, 1⟩ else ⟨0, 0, 0⟩) o k) hd hl
  simp only [octantSquare_translate, octantRow_translate, octantSign, h₁, h₂, h₃, h₄, translate_inj]
  exact octantSquare_ends_model z o k

/-- **The star of a vertex.**  At every vertex of even level the identity holds for every octant
and every square at it. -/
theorem localIdentity {a : Vertex} (ha : a.level % 2 = 0) (o : Octant) (p : Plane) (i j : Bool) :
    LocalIdentity a o (squareAt a p i j) := by
  obtain ⟨z, d, hd, hl, rfl⟩ := exists_eq_translate_model ha
  set a₀ : Vertex := if z then ⟨1, 0, 1⟩ else ⟨0, 0, 0⟩ with ha₀
  have hm : LocalIdentity a₀ o (squareAt a₀ p i j) := by
    cases p
    exacts [localIdentity_model z o i j 0, localIdentity_model z o i j 1,
      localIdentity_model z o i j 2]
  have hinj := translate_inj d
  have hsq : ∀ p i j, squareAt (d.translate a₀) p i j = (squareAt a₀ p i j).translate d := by
    intro p i j
    cases p <;> simp [squareAt, Square.translate, Vertex.translate, Vertex.mk.injEq] <;> omega
  have hoct := fun k => octantSquare_translate d a₀ o k
  have hrow := fun k => octantRow_translate d a₀ o k
  have htinj : ∀ s t : Square, s.translate d = t.translate d ↔ s = t := fun s t => by
    simp [Square.translate, Square.ext_iff, hinj]
  have hbet : ∀ u v w, Between (d.translate u) (d.translate v) (d.translate w) ↔ Between u v w :=
    fun u v w => by simp only [Between, precedes_translate hd]
  have hend := fun s : Square => Square.ends_translate s hd hl
  have hsign : ∀ k, octantSign (d.translate a₀) o k = octantSign a₀ o k := fun k => by
    simp only [octantSign, hoct, hrow, (hend _).2.2.1, hinj]
  have hss : ∀ s : Square, (s.translate d).sideSign = s.sideSign := fun s => by
    simp only [Square.sideSign, (hend s).1, (hend s).2.1, (hend s).2.2.1, Vertex.translate,
      add_sub_add_right_eq_sub]
    rfl
  have hside : ∀ k, octantSide (d.translate a₀) o k = octantSide a₀ o k := fun k => by
    simp only [octantSide, hoct, hss]
  have hleft : octantAtLeft (d.translate a₀) o = octantAtLeft a₀ o := by
    have : (a₀.z + d.z) % 2 = a₀.z % 2 := by omega
    simp only [octantAtLeft, Vertex.translate, this]
  have hwind : octantWinding (d.translate a₀) o = octantWinding a₀ o :=
    sum_congr rfl fun k _ => by
      simp only [hsign, hoct, (hend _).2.2.2, (hend _).2.2.1, precedes_translate hd]
  have := hm
  simp only [LocalIdentity, CrossesAt, Nested, hsign, hside, hleft, hwind, hoct, hsq,
    (hend _).1, (hend _).2.1, (hend _).2.2.1, (hend _).2.2.2, hinj, htinj, hbet, ne_eq] at this ⊢
  exact this

end Grid.Cubical
