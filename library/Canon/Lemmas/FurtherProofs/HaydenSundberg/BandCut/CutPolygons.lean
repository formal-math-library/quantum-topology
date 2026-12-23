/-
The polygons of the fused knot after its band is cut, and the parts of a smooth link along them.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.BandCut.RingHulls
import Canon.Lemmas.FurtherProofs.HaydenSundberg.PackedPolygons

/-!
# The parts of the cut knot

After the band of the fused knot is cut, the link consists of stretches of the fused knot and of the
two turns that the cut leaves.  They are listed along the polygons of the two components, and what
is asked of neighbours in these lists is checked.

## Main definitions

* `FurtherProofs.HaydenSundberg.turnedPolygons`: the polygons.
* `FurtherProofs.HaydenSundberg.CutPart`, `FurtherProofs.HaydenSundberg.cutParts`: the parts.

## Main results

* `FurtherProofs.HaydenSundberg.hullsFitB_turnCells`: cells about the edges.
* `FurtherProofs.HaydenSundberg.partsFit`: what is checked of neighbours.
-/

open Knot.PolygonChain
open FarFloer.HaydenSundberg

namespace FurtherProofs.HaydenSundberg

/-- The polygons after the band is cut, in units of an eighth, with the ends of the two turns as
vertices. -/
def turnedPolygons : List (List Point) :=
  [(268, 160, 0) :: (bandEnd ++ knotArc ++ bandStart).map eighths ++
      [(268, 144, 0), (272, 144, 0), (272, 160, 0)],
    (292, 144, 0) :: unknotLoop.map eighths ++ [(292, 160, 0), (288, 160, 0), (288, 144, 0)]]

/-- Rectangles that contain the three parts of the left or the right turn. -/
def turnBox (right : Bool) (j : Fin 3) : List Point :=
  let e : ℤ := if right then -1 else 1
  let c : Point := if right then (560, 304, 0) else (0, 0, 0)
  let O : Point := ![(268, 144, 0), (272, 144, 0), (268, 156, 0)] j
  parCell (c.1 + e * O.1, c.2.1 + e * O.2.1, 0) (e * ![8, 4, 8] j, 0, 0) (0, e * ![4, 16, 4] j, 0) 0

/-- Cells about the edges of the polygons. -/
def turnCells : List (List (List Point)) :=
  turnedPolygons.zipIdx.map fun l => (l.1.zip (l.1.rotate 1)).zipIdx.map fun e =>
    e.1.1 :: e.1.2 :: if h : l.1.length - 3 ≤ e.2 ∧ e.2 - (l.1.length - 3) < 3 then
      turnBox (l.2 == 1) ⟨e.2 - (l.1.length - 3), h.2⟩ else paddedCell 3 e.1.1 e.1.2

/-- A part of the link: the stretch of the fused knot on its edge `k` from `a` to `b`, in units of
`1 / 27000` of the edge, or one of the three parts of the left or the right turn. -/
inductive CutPart
  | stretch (k : ℕ) (a b : ℤ)
  | turn (right : Bool) (j : Fin 3)
  deriving DecidableEq

/-- The whole of an edge of the fused knot.  The upright edges have the numbers that are even, and
the corners at their ends belong to them. -/
def wholeEdge (k : ℕ) : CutPart :=
  if k % 2 = 0 then .stretch k (-54) 27054 else .stretch k 54 26946

/-- The parts of the two components. -/
def cutParts : List (List CutPart) :=
  [.stretch 63 7250 26946 :: ((List.range 4).map fun k => wholeEdge (64 + k)) ++
      (List.range 43).map wholeEdge ++
      [.stretch 43 54 20250, .turn false 0, .turn false 1, .turn false 2],
    .stretch 43 21870 26946 :: ((List.range 19).map fun k => wholeEdge (44 + k)) ++
      [.stretch 63 54 5750, .turn true 0, .turn true 1, .turn true 2]]

/-- The edge `k` of the fused knot as a vector. -/
def fusedEdge (k : ℕ) : Point :=
  diff (fusedPolygon.getD ((k + 1) % 68) 0) (fusedPolygon.getD (k % 68) 0)

namespace CutPart

/-- The ends of the part that a stretch covers of its edge, the corners left away. -/
def trim (a : ℤ) : ℤ := if a ≤ 54 then 0 else if 26946 ≤ a then 27000 else a

/-- The stretch is a whole upright edge with its corners or a part of a level edge without them, and
off the places of the cut. -/
def Valid : CutPart → Prop
  | stretch k a b => k < 68 ∧ a < b ∧ if k % 2 = 0 then a = -54 ∧ b = 27054 else
      54 ≤ a ∧ b ≤ 26946 ∧ (k = 43 → b ≤ 20250 ∨ 21870 ≤ a) ∧ (k = 63 → b ≤ 5750 ∨ 7250 ≤ a)
  | turn _ _ => True

/-- The part is along the edge from `P` to `Q`, in eighths. -/
def Fits : CutPart → Point → Point → Prop
  | stretch k a b, P, Q =>
    (27000 * P.1, 27000 * P.2.1, 27000 * P.2.2) = eighths (27000 * (fusedPolygon.getD k 0).1 +
      trim a * (fusedEdge k).1, 27000 * (fusedPolygon.getD k 0).2.1 + trim a * (fusedEdge k).2.1,
        27000 * (fusedPolygon.getD k 0).2.2 + trim a * (fusedEdge k).2.2) ∧
    (27000 * Q.1, 27000 * Q.2.1, 27000 * Q.2.2) = eighths (27000 * (fusedPolygon.getD k 0).1 +
      trim b * (fusedEdge k).1, 27000 * (fusedPolygon.getD k 0).2.1 + trim b * (fusedEdge k).2.1,
        27000 * (fusedPolygon.getD k 0).2.2 + trim b * (fusedEdge k).2.2)
  | turn _ _, _, _ => True

/-- The second part begins where the first one ends. -/
def Joined : CutPart → CutPart → Prop
  | stretch k _ b, stretch k' a' _ => k' = (k + 1) % 68 ∧ a' + 27000 = b
  | stretch k _ b, turn r j => j = 0 ∧ k = (if r then 63 else 43) ∧ b = if r then 5750 else 20250
  | turn r j, turn r' j' => r' = r ∧ (j' : ℕ) = j + 1
  | turn r j, stretch k a _ => j = 2 ∧ k = (if r then 43 else 63) ∧ a = if r then 21870 else 7250

/-- The part runs forwards in the direction `w`. -/
def Forward (w : Point) : CutPart → Prop
  | stretch k a b => 0 < dot w (fusedEdge k) ∧ (a < 54 → 0 < dot w (fusedEdge (k + 67))) ∧
      (26946 < b → 0 < dot w (fusedEdge (k + 1)))
  | turn r j =>
    let e : ℤ := if r then -1 else 1
    ![0 < e * w.1 ∧ 0 ≤ e * w.2.1, 0 < e * w.2.1 ∧ |w.1| ≤ e * w.2.1,
      0 < -(e * w.1) ∧ 0 ≤ e * w.2.1] j

instance : DecidablePred Valid
  | stretch _ _ _ => inferInstanceAs (Decidable (_ ∧ _))
  | turn _ _ => inferInstanceAs (Decidable True)

instance : ∀ (p : CutPart) (P Q : Point), Decidable (p.Fits P Q)
  | stretch _ _ _, _, _ => inferInstanceAs (Decidable (_ ∧ _))
  | turn _ _, _, _ => inferInstanceAs (Decidable True)

instance : ∀ p q : CutPart, Decidable (p.Joined q)
  | stretch _ _ _, stretch _ _ _ => inferInstanceAs (Decidable (_ ∧ _))
  | stretch _ _ _, turn _ _ => inferInstanceAs (Decidable (_ ∧ _))
  | turn _ _, turn _ _ => inferInstanceAs (Decidable (_ ∧ _))
  | turn _ _, stretch _ _ _ => inferInstanceAs (Decidable (_ ∧ _))

instance (w : Point) : ∀ p : CutPart, Decidable (p.Forward w)
  | stretch _ _ _ => inferInstanceAs (Decidable (_ ∧ _))
  | turn _ 0 => inferInstanceAs (Decidable (_ ∧ _))
  | turn _ 1 => inferInstanceAs (Decidable (_ ∧ _))
  | turn _ 2 => inferInstanceAs (Decidable (_ ∧ _))

end CutPart

/-- The vertex `a` of the component `i`, in eighths. -/
def turnedVertex (i a : ℕ) : Point :=
  (turnedPolygons.getD i []).getD (a % (turnedPolygons.getD i []).length) 0

/-- The part `a` of the component `i`. -/
def cutPart (i a : ℕ) : CutPart :=
  (cutParts.getD i []).getD (a % (turnedPolygons.getD i []).length) (.turn false 0)

/-- The signs of the edge `a` of the component `i`. -/
def turnedSign (i a : ℕ) : Point :=
  let d := diff (turnedVertex i (a + 1)) (turnedVertex i a)
  (d.1.sign, d.2.1.sign, d.2.2.sign)

/-- A direction in which the parts `a` and `a + 1` of the component `i` run forwards. -/
def turnedDirection (i a : ℕ) : Point :=
  let s := turnedSign i
  s a + s (a + 1) + (if (s a).2.2 = 0 then 0 else s (a + (turnedPolygons.getD i []).length - 1)) +
    if (s (a + 1)).2.2 = 0 then 0 else s (a + 2)

/-- A cell about the part, along the edge from `P` to `Q`. -/
def CutPart.cell : CutPart → Point → Point → List Point
  | stretch _ _ _, P, Q => paddedCell 3 P Q
  | turn r j, _, _ => turnBox r j

/-- What is asked of the parts `a` and `a + 1` of the component `i`. -/
def PartsFit (i a : ℕ) : Prop :=
  let w := turnedDirection i a
  (cutPart i a).Valid ∧ (cutPart i a).Fits (turnedVertex i a) (turnedVertex i (a + 1)) ∧
    (∀ P ∈ (cutPart i a).cell (turnedVertex i a) (turnedVertex i (a + 1)),
      P ∈ (turnCells.getD i []).getD a []) ∧
    (cutPart i a).Joined (cutPart i (a + 1)) ∧ (cutPart i a).Forward w ∧
      (cutPart i (a + 1)).Forward w ∧ 0 < dot w (diff (turnedVertex i (a + 1)) (turnedVertex i a)) ∧
        0 < dot w (diff (turnedVertex i (a + 2)) (turnedVertex i (a + 1)))

instance (i a : ℕ) : Decidable (PartsFit i a) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The cells fit the polygons. -/
theorem hullsFitB_turnCells :
    hullsFitB [(1, 0, 0), (0, 1, 0), (0, 0, 1)] turnedPolygons turnCells = true := by
  decide +kernel

/-- Neighbours fit. -/
theorem partsFit : ∀ i < 2, ∀ a < (turnedPolygons.getD i []).length, PartsFit i a := by
  decide +kernel

/-- The parts cover the edges and the turns. -/
theorem mem_cutParts : (∀ k < 68, k ≠ 43 → k ≠ 63 → wholeEdge k ∈ cutParts.flatten) ∧
    (∀ p ∈ [CutPart.stretch 43 54 20250, .stretch 43 21870 26946, .stretch 63 54 5750,
      .stretch 63 7250 26946], p ∈ cutParts.flatten) ∧
    ∀ r j, .turn r j ∈ cutParts.flatten := by
  decide +kernel

/-- The cells avoid the rings. -/
theorem hullOffRings_turnCells : ∀ i < 2, ∀ a < (turnedPolygons.getD i []).length,
    hullOffRings ((turnCells.getD i []).getD a []) := by
  decide +kernel

/-- The polygons are embedded. -/
theorem isValid_turnedPolygons : IsValid turnedPolygons :=
  PackedPolygons.isValid_of_validB 1000 (by decide +kernel)

/-- Without the outer ends of the turns these are the polygons of the cut knot. -/
theorem turnedPolygons_run :
    run [.delete 0 51, .delete 0 48, .delete 1 23, .delete 1 20] turnedPolygons =
      some [((cutPolygons.getD 0 []).map eighths).rotate 43,
        ((cutPolygons.getD 1 []).map eighths).rotate 19] := by
  decide +kernel

end FurtherProofs.HaydenSundberg
