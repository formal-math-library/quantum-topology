/-
Integer polygons in normal position about the circle of the dual handles.
-/
import Canon.Lemmas.PLAlexander.Move
import Mathlib.Data.Fintype.Pi

/-!
# Polygons in normal position for a slide

The unit of length is `1/1000000`.  Component `0` is the square inscribed in the unit circle of the
plane `z = 0`.  The edges of the other components avoid the open box
`2/5 < ρ < 11/5, |z| < 4/5` around the circle, apart from marked edges: for a slide vertical
strands through `(x, 0)` with `535000 ≤ 1000000 x ≤ 545000`, for the end position squares
of the plane `y = 0` around the circle.

A slide replaces a strand by a polygon that rises once around inside the circle: the centre
`(540000, 0)` goes round once, in steps of an eighth of a turn, and the offset `x - 540000` of the
strand twice, in steps of a quarter.  All conditions are decidable.

## Main definitions

* `Kirby.DualHandles.intPoint`, `Kirby.DualHandles.realLink`: the polygons in `ℝ³`.
* `Kirby.DualHandles.IsNormal`, `Kirby.DualHandles.IsSlide`: positions before and after a slide.
* `Kirby.DualHandles.IsMeridians`: squares around the circle.
-/

noncomputable section

namespace Kirby.DualHandles

/-- A point with integer coordinates in units of `1/1000000`. -/
abbrev IntPoint : Type := ℤ × ℤ × ℤ

/-- The point of `ℝ³` with given coordinates in units of `1/1000000`. -/
def intPoint (v : IntPoint) : PolyLink.R3 :=
  !₂[(v.1 : ℝ) / 1000000, (v.2.1 : ℝ) / 1000000, (v.2.2 : ℝ) / 1000000]

variable {n : ℕ}

/-- The polygonal link in `ℝ³` of integer vertex lists. -/
def realLink (u : Fin n → List IntPoint) : PolyLink n := fun i => (u i).map intPoint

/-- The edges of a closed integer polygon. -/
def intEdges (l : List IntPoint) : List (IntPoint × IntPoint) := l.zip (l.rotate 1)

/-- The square inscribed in the circle, counterclockwise from above. -/
def alphaSquare : List IntPoint :=
  [(1000000, 0, 0), (0, 1000000, 0), (-1000000, 0, 0), (0, -1000000, 0)]

/-- An edge is outside the open box `2/5 < ρ < 11/5, |z| < 4/5`: above, below, inside the inner
cylinder, or beyond one of eight tangent planes of the outer one. -/
def OutsideBox (e : IntPoint × IntPoint) : Prop :=
  (800000 ≤ e.1.2.2 ∧ 800000 ≤ e.2.2.2) ∨ (e.1.2.2 ≤ -800000 ∧ e.2.2.2 ≤ -800000) ∨
    (e.1.1 ^ 2 + e.1.2.1 ^ 2 ≤ 160000000000 ∧ e.2.1 ^ 2 + e.2.2.1 ^ 2 ≤ 160000000000) ∨
    (2200000 ≤ e.1.1 ∧ 2200000 ≤ e.2.1) ∨ (e.1.1 ≤ -2200000 ∧ e.2.1 ≤ -2200000) ∨
    (2200000 ≤ e.1.2.1 ∧ 2200000 ≤ e.2.2.1) ∨ (e.1.2.1 ≤ -2200000 ∧ e.2.2.1 ≤ -2200000) ∨
    (3112000 ≤ e.1.1 + e.1.2.1 ∧ 3112000 ≤ e.2.1 + e.2.2.1) ∨
    (e.1.1 + e.1.2.1 ≤ -3112000 ∧ e.2.1 + e.2.2.1 ≤ -3112000) ∨
    (3112000 ≤ e.1.1 - e.1.2.1 ∧ 3112000 ≤ e.2.1 - e.2.2.1) ∨
    (e.1.1 - e.1.2.1 ≤ -3112000 ∧ e.2.1 - e.2.2.1 ≤ -3112000)

instance : DecidablePred OutsideBox := fun _ =>
  inferInstanceAs (Decidable (_ ∨ _))

/-- A marked vertical strand of one of the components after the first. -/
structure Strand (n : ℕ) where
  /-- The component, counted after the circle. -/
  comp : Fin n
  /-- The first coordinate. -/
  x : ℤ
  /-- Whether the component runs upwards along the strand. -/
  up : Bool
  deriving DecidableEq

namespace Strand

/-- The vertex list in the direction of the component. -/
def orient (s : Strand n) (l : List IntPoint) : List IntPoint := if s.up then l else l.reverse

/-- The strand as an edge of its component. -/
def edge (s : Strand n) : IntPoint × IntPoint :=
  if s.up then ((s.x, 0, -800000), (s.x, 0, 800000)) else ((s.x, 0, 800000), (s.x, 0, -800000))

/-- The vertices of the rising polygon that replaces the strand, from below: counterclockwise
seen from above for `ccw`, mirrored otherwise. -/
def helix (ccw : Bool) (s : Strand n) : List IntPoint :=
  let d := s.x - 540000
  let g : ℤ := if ccw then 1 else -1
  [(s.x, 0, -800000), (540000 + d, 0, -200000), (382000, g * (382000 + d), -150000),
    (-d, g * 540000, -100000), (-382000, g * (382000 - d), -50000), (-540000 + d, 0, 0),
    (-382000, g * (-382000 + d), 50000), (-d, g * -540000, 100000),
    (382000, g * (-382000 - d), 150000), (540000 + d, 0, 200000), (s.x, 0, 800000)]

/-- The edges that replace the strand. -/
def helixEdges (ccw : Bool) (s : Strand n) : List (IntPoint × IntPoint) :=
  (s.orient (s.helix ccw)).zip (s.orient (s.helix ccw)).tail

end Strand

/-- Component `0` is the square, the strands are edges with distinct first coordinates, and the
other edges after component `0` avoid the box. -/
structure IsNormal (u : Fin (n + 1) → List IntPoint) (strands : List (Strand n)) : Prop where
  /-- The first component is the square. -/
  alpha : u 0 = alphaSquare
  /-- The strands are edges just inside the circle. -/
  strand_mem : ∀ s ∈ strands, (535000 ≤ s.x ∧ s.x ≤ 545000) ∧ s.edge ∈ intEdges (u s.comp.succ)
  /-- The strands have distinct first coordinates. -/
  nodup : (strands.map Strand.x).Nodup
  /-- Every other edge avoids the box. -/
  outside : ∀ i : Fin n, ∀ e ∈ intEdges (u i.succ),
    (∃ s ∈ strands, s.comp = i ∧ s.edge = e) ∨ OutsideBox e

instance (u : Fin (n + 1) → List IntPoint) (strands : List (Strand n)) :
    Decidable (IsNormal u strands) :=
  decidable_of_iff (u 0 = alphaSquare ∧
      (∀ s ∈ strands, (535000 ≤ s.x ∧ s.x ≤ 545000) ∧ s.edge ∈ intEdges (u s.comp.succ)) ∧
      (strands.map Strand.x).Nodup ∧
      ∀ i : Fin n, ∀ e ∈ intEdges (u i.succ),
        (∃ s ∈ strands, s.comp = i ∧ s.edge = e) ∨ OutsideBox e)
    ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

/-- The edges after a slide that replace an edge before it. -/
def slidEdges (ccw : Bool) (strands : List (Strand n)) (i : Fin n) (e : IntPoint × IntPoint) :
    List (IntPoint × IntPoint) :=
  match strands.find? fun s => decide (s.comp = i ∧ s.edge = e) with
  | some s => s.helixEdges ccw
  | none => [e]

/-- `u'` is `u` with the strands replaced by the rising polygons. -/
structure IsSlide (u u' : Fin (n + 1) → List IntPoint) (strands : List (Strand n))
    (ccw : Bool) : Prop where
  /-- The position before is normal. -/
  normal : IsNormal u strands
  /-- The first component does not move. -/
  alpha : u' 0 = alphaSquare
  /-- The new edges replace the strands. -/
  mem_new : ∀ i : Fin n, ∀ e ∈ intEdges (u i.succ), ∀ f ∈ slidEdges ccw strands i e,
    f ∈ intEdges (u' i.succ)
  /-- There are no further edges. -/
  mem_old : ∀ i : Fin n, ∀ f ∈ intEdges (u' i.succ), ∃ e ∈ intEdges (u i.succ),
    f ∈ slidEdges ccw strands i e

instance (u u' : Fin (n + 1) → List IntPoint) (strands : List (Strand n)) (ccw : Bool) :
    Decidable (IsSlide u u' strands ccw) :=
  decidable_of_iff (IsNormal u strands ∧ u' 0 = alphaSquare ∧
      (∀ i : Fin n, ∀ e ∈ intEdges (u i.succ), ∀ f ∈ slidEdges ccw strands i e,
        f ∈ intEdges (u' i.succ)) ∧
      ∀ i : Fin n, ∀ f ∈ intEdges (u' i.succ), ∃ e ∈ intEdges (u i.succ),
        f ∈ slidEdges ccw strands i e)
    ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

/-- The square around the circle in the plane `y = 0`, the `k`-th of a nested family:
counterclockwise seen from `(0, 1, 0)` for `rev`, clockwise otherwise. -/
def meridianSquare (k : ℕ) (rev : Bool) : List IntPoint :=
  let a : ℤ := 600000 + 20000 * k
  let l : List IntPoint :=
    [(1200000 - a, 0, -a), (1200000 + a, 0, -a), (1200000 + a, 0, a),
      (1200000 - a, 0, a)]
  if rev then l.reverse else l

/-- The components listed in `ms` (with their place among the nested squares and the direction)
are squares around the circle, the others avoid the box. -/
structure IsMeridians (u : Fin (n + 1) → List IntPoint) (ms : List (Fin n × ℕ × Bool)) :
    Prop where
  /-- The first component is the square. -/
  alpha : u 0 = alphaSquare
  /-- The listed components are the squares. -/
  meridian : ∀ m ∈ ms, m.2.1 ≤ 2 ∧ u m.1.succ = meridianSquare m.2.1 m.2.2
  /-- The components are distinct. -/
  nodup : (ms.map Prod.fst).Nodup
  /-- Different components are different squares. -/
  nodup_level : (ms.map fun m => m.2.1).Nodup
  /-- The other components avoid the box. -/
  outside : ∀ i : Fin n, i ∉ ms.map Prod.fst → ∀ e ∈ intEdges (u i.succ), OutsideBox e

instance (u : Fin (n + 1) → List IntPoint) (ms : List (Fin n × ℕ × Bool)) :
    Decidable (IsMeridians u ms) :=
  decidable_of_iff (u 0 = alphaSquare ∧
      (∀ m ∈ ms, m.2.1 ≤ 2 ∧ u m.1.succ = meridianSquare m.2.1 m.2.2) ∧
      (ms.map Prod.fst).Nodup ∧ (ms.map fun m => m.2.1).Nodup ∧
      ∀ i : Fin n, i ∉ ms.map Prod.fst → ∀ e ∈ intEdges (u i.succ), OutsideBox e)
    ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩,
      fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩⟩

end Kirby.DualHandles
