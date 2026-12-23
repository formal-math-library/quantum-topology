/-
The code of the counterexample of Manolescu and Marengon to the Knight Move Conjecture.
-/
import Canon.Diagram.Presents
import Canon.Lemmas.Diagram.ComponentsNat
import Canon.Lemmas.Diagram.ExistsLink
import Canon.Lemmas.Diagram.MoveSigns
import Canon.Lemmas.Diagram.PlanarTable
import Canon.Lemmas.Khovanov.ColourCycle.Points
import Canon.Lemmas.Khovanov.ColourCycle.Root

/-!
# A knot diagram with 38 crossings

Manolescu and Marengon draw their knot with 38 crossings: an unknot with a full twist put on six of
its strands. The code below has that number of crossings and writhe two. It is given by the table
of its arcs, four darts at each crossing counterclockwise; at the crossings `13`, `25`, `35`, `37`
the strand through the darts `1` and `3` is the upper one, at the others the strand through `0` and
`2`.

* `Knot.knightMoveDiagram`, `Knot.knightMoveOrientation`: the oriented code.
* `Knot.exists_isDiagramOfSphere_knightMoveDiagram`: it is a diagram of a knot of the 3-sphere.
* `Knot.card_sign_knightMoveDiagram`: it has 20 positive and 18 negative crossings.
* `Knot.knightMovePoints`, `Knot.knightMoveTable`: its points and the table of their circles.
-/

open scoped Manifold

namespace Knot

open KhovanovB

/-- The table of the arcs of `Knot.knightMoveDiagram`. -/
def knightMoveArcs : Fin 38 → Fin 4 → Fin 38 × ZMod 4 :=
  ![
    ![(17, 2), (6, 3), (3, 0), (4, 1)], ![(3, 2), (5, 2), (9, 1), (8, 1)],
    ![(4, 2), (3, 3), (8, 0), (14, 1)], ![(0, 2), (5, 3), (1, 0), (2, 1)],
    ![(16, 2), (0, 3), (2, 0), (15, 1)], ![(6, 2), (7, 2), (1, 1), (3, 1)],
    ![(19, 2), (7, 3), (5, 0), (0, 1)], ![(22, 2), (23, 2), (5, 1), (6, 1)],
    ![(2, 2), (1, 3), (9, 0), (12, 1)], ![(8, 2), (1, 2), (10, 1), (11, 1)],
    ![(11, 2), (9, 2), (24, 3), (13, 0)], ![(12, 2), (9, 3), (10, 0), (13, 3)],
    ![(14, 2), (8, 3), (11, 0), (35, 0)], ![(10, 3), (25, 3), (32, 1), (11, 3)],
    ![(15, 2), (2, 3), (12, 0), (37, 0)], ![(16, 3), (4, 3), (14, 0), (36, 0)],
    ![(18, 3), (17, 3), (4, 0), (15, 0)], ![(18, 2), (19, 3), (0, 0), (16, 1)],
    ![(21, 3), (20, 3), (17, 0), (16, 0)], ![(20, 2), (22, 3), (6, 0), (17, 1)],
    ![(21, 2), (26, 3), (19, 0), (18, 1)], ![(29, 3), (28, 3), (20, 0), (18, 0)],
    ![(26, 2), (23, 3), (7, 0), (19, 1)], ![(27, 2), (24, 0), (7, 1), (22, 1)],
    ![(23, 1), (25, 1), (25, 0), (10, 2)], ![(24, 2), (24, 1), (27, 1), (13, 1)],
    ![(28, 2), (27, 3), (22, 0), (20, 1)], ![(30, 2), (25, 2), (23, 0), (26, 1)],
    ![(29, 2), (30, 3), (26, 0), (21, 1)], ![(34, 3), (31, 3), (28, 0), (21, 0)],
    ![(31, 2), (32, 2), (27, 0), (28, 1)], ![(34, 2), (33, 3), (30, 0), (29, 1)],
    ![(33, 1), (13, 2), (30, 1), (33, 2)], ![(35, 1), (32, 0), (32, 3), (31, 1)],
    ![(36, 3), (35, 2), (31, 0), (29, 0)], ![(12, 3), (33, 0), (34, 1), (37, 1)],
    ![(15, 3), (37, 3), (37, 2), (34, 0)], ![(14, 3), (35, 3), (36, 2), (36, 1)]]

/-- A map of the crossings along arcs towards the crossing `1`. -/
def knightMoveStep : Fin 38 → Fin 38 :=
  ![
    3, 1, 3, 1, 0, 1, 5, 5, 1, 1, 9, 9, 8, 10, 2, 4, 4, 0, 17, 6, 19, 18, 7, 7, 10, 13, 22, 23,
    26, 34, 27, 33, 13, 35, 35, 12, 15, 14]

/-- The table of the arcs read on the numbers `4 c + i` of the darts, followed by a quarter
turn. -/
def knightMoveFaceStep (j : ℕ) : ℕ :=
  Diagram.look (Diagram.tab (fun k => [
    71, 24, 13, 18, 15, 23, 38, 34, 19, 12, 33, 58, 3, 20, 5, 10, 67, 0, 9, 62, 27, 31, 6, 14,
    79, 28, 21, 2, 91, 95, 22, 26, 11, 4, 37, 50, 35, 7, 42, 46, 47, 39, 96, 53, 51, 36, 41, 52,
    59, 32, 45, 141, 40, 100, 130, 44, 63, 8, 49, 149, 64, 16, 57, 145, 72, 68, 17, 61, 75, 76,
    1, 66, 84, 80, 69, 65, 83, 88, 25, 70, 87, 104, 77, 74, 116, 112, 81, 73, 107, 92, 29, 78,
    111, 97, 30, 90, 94, 102, 101, 43, 99, 98, 110, 54, 115, 108, 89, 82, 123, 103, 93, 106, 119,
    120, 105, 86, 136, 124, 113, 85, 127, 131, 109, 114, 139, 132, 121, 118, 134, 55, 122, 135,
    142, 129, 128, 126, 144, 143, 125, 117, 48, 133, 138, 150, 60, 148, 151, 137, 56, 140, 147,
    146].getD k 0) 152 152) 152 j

set_option maxRecDepth 100000 in
/-- The diagram of 38 crossings. -/
def knightMoveDiagram : Diagram.PD :=
  haveI : Fact (Diagram.IsPlanarPairing fun d : Fin 38 × ZMod 4 => knightMoveArcs d.1 d.2) :=
    ⟨Diagram.isPlanarPairing_of_natTable (by decide +kernel) knightMoveFaceStep
      (by decide +kernel) (by decide +kernel) knightMoveStep 1 5
      (by decide +kernel) (by decide +kernel) (by decide)⟩
  ⟨38, fun d => knightMoveArcs d.1 d.2, by decide +kernel, by decide +kernel,
    Diagram.PD.overOfOdd fun c => decide (c.val = 13 ∨ c.val = 25 ∨ c.val = 35 ∨ c.val = 37),
    Diagram.PD.overOfOdd_rot _, 0⟩

/-- The two darts by which the strands leave each crossing. -/
def knightMoveExits : Fin 38 → Fin 2 → ZMod 4 :=
  ![
    ![0, 1], ![0, 3], ![0, 3], ![0, 3], ![0, 1], ![2, 3], ![1, 2], ![1, 2], ![0, 3], ![0, 1],
    ![1, 2], ![1, 2], ![2, 3], ![0, 3], ![2, 3], ![1, 2], ![0, 3], ![0, 3], ![0, 1], ![2, 3],
    ![1, 2], ![1, 2], ![2, 3], ![0, 3], ![0, 1], ![0, 3], ![1, 2], ![0, 1], ![1, 2], ![2, 3],
    ![0, 1], ![0, 3], ![0, 1], ![2, 3], ![0, 3], ![1, 2], ![0, 1], ![1, 2]]

set_option maxRecDepth 100000 in
/-- The orientation of the code. -/
def knightMoveOrientation : knightMoveDiagram.Orientation :=
  ⟨fun d => decide (d.2 = knightMoveExits d.1 0 ∨ d.2 = knightMoveExits d.1 1),
    by decide +kernel, by decide +kernel, fun k => k.elim0⟩

set_option maxRecDepth 100000 in
/-- The diagram has one component. -/
theorem knightMoveDiagram_numComponentsB : knightMoveDiagram.numComponentsB = 1 :=
  Diagram.PD.numComponentsB_eq_of_natTable _
    ((List.finRange 38).flatMap fun c => (List.finRange 4).map fun i =>
      ((knightMoveArcs c i).1.val, ZMod.val (knightMoveArcs c i).2)) 1 (by decide +kernel)

/-- **The diagram is a diagram of a knot of the 3-sphere.** -/
theorem exists_isDiagramOfSphere_knightMoveDiagram :
    ∃ K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      knightMoveDiagram.IsDiagramOfSphere knightMoveOrientation K := by
  obtain ⟨k, L, hL⟩ := Diagram.PD.exists_isDiagramOf knightMoveDiagram knightMoveOrientation
  obtain rfl : k = 1 := hL.numComponents_eq.symm.trans knightMoveDiagram_numComponentsB
  exact ⟨L.toSphere, hL.toSphere⟩

/-- **The signs: 20 positive and 18 negative crossings.** -/
theorem card_sign_knightMoveDiagram (o : knightMoveDiagram.Orientation) :
    (Finset.univ.filter fun c => knightMoveDiagram.sign o c = 1).card = 20 ∧
      (Finset.univ.filter fun c => knightMoveDiagram.sign o c = -1).card = 18 := by
  have h1 := knightMoveDiagram_numComponentsB
  rw [knightMoveDiagram.card_filter_sign_eq_of_numComponents_eq_one h1 o knightMoveOrientation,
    knightMoveDiagram.card_filter_sign_eq_of_numComponents_eq_one h1 o knightMoveOrientation]
  decide +kernel

/-! ### Points -/

/-- The position of the first point at each crossing. -/
def knightMoveSlot : Fin 38 → ZMod 4 :=
  ![
    0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0,
    1, 0, 0, 0, 0, 0, 1]

/-- The dart of a point. -/
def knightMovePointDart (k : Fin 76) : knightMoveDiagram.Dart :=
  (⟨k.val / 2, by have := k.isLt; show k.val / 2 < 38; omega⟩,
    knightMoveSlot ⟨k.val / 2, by have := k.isLt; omega⟩ + 2 * (k.val % 2 : ℕ))

/-- The points of the diagram: `2 c` and `2 c + 1` are two opposite darts of the crossing `c`. -/
noncomputable def knightMovePoints : ColourCycle.Points knightMoveDiagram (Fin 76) :=
  ColourCycle.Points.ofInverse knightMovePointDart
    (fun d => ⟨2 * d.1.val + d.2.val / 2, by
      have h1 : d.1.val < 38 := d.1.isLt
      have h2 : d.2.val < 4 := ZMod.val_lt d.2
      omega⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun c => ⟨2 * c.val, by have h : c.val < 38 := c.isLt; omega⟩)
    (fun c => ⟨2 * c.val + 1, by have h : c.val < 38 := c.isLt; omega⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The point that follows each point on the circles of the `0`-smoothings. -/
def knightMoveTable : List (ℕ × ℕ) :=
  [
    (0, 8), (1, 13), (2, 16), (3, 11), (4, 28), (5, 7), (6, 2), (7, 1), (8, 4), (9, 33), (10, 6),
    (11, 15), (12, 10), (13, 39), (14, 12), (15, 47), (16, 18), (17, 5), (18, 22), (19, 3),
    (20, 26), (21, 19), (22, 20), (23, 25), (24, 70), (25, 17), (26, 51), (27, 23), (28, 24),
    (29, 31), (30, 72), (31, 9), (32, 30), (33, 35), (34, 0), (35, 37), (36, 32), (37, 41),
    (38, 34), (39, 45), (40, 38), (41, 43), (42, 36), (43, 57), (44, 14), (45, 53), (46, 44),
    (47, 48), (48, 21), (49, 50), (50, 49), (51, 54), (52, 40), (53, 55), (54, 46), (55, 61),
    (56, 52), (57, 59), (58, 42), (59, 63), (60, 56), (61, 65), (62, 60), (63, 69), (64, 67),
    (65, 27), (66, 62), (67, 64), (68, 58), (69, 71), (70, 66), (71, 74), (72, 68), (73, 75),
    (74, 29), (75, 73)]

set_option maxRecDepth 100000 in
/-- The table follows the `0`-smoothing at every crossing. -/
theorem edge_smooth_knightMovePointDart : ∀ x : Fin 76,
    knightMoveDiagram.edge (knightMoveDiagram.smooth (fun _ => false) (knightMovePointDart x)) =
      knightMovePointDart (ColourCycle.point 76 (ColourCycle.follow knightMoveTable x.val)) := by
  decide +kernel

/-- **The circles at a `0`-smoothed crossing are those of the table.** -/
theorem statePerm_knightMovePoints_point (s : ℕ → Bool) (x : ℕ) (hx : x < 2 * 38)
    (hs : s (x / 2) = false) :
    ColourCycle.statePerm knightMovePoints s (ColourCycle.point 76 x) =
      ColourCycle.point 76 (ColourCycle.follow knightMoveTable x) := by
  have hpt : ColourCycle.point 76 x = (⟨x, hx⟩ : Fin 76) :=
    Fin.ext (Nat.mod_eq_of_lt hx)
  refine knightMovePoints.ι_injective ?_
  rw [ColourCycle.statePerm, knightMovePoints.ι_perm, hpt]
  show knightMoveDiagram.edge (knightMoveDiagram.smooth (fun c => s c.val)
    (knightMovePointDart ⟨x, hx⟩)) = _
  rw [show knightMoveDiagram.smooth (fun c => s c.val) (knightMovePointDart ⟨x, hx⟩) =
      knightMoveDiagram.smooth (fun _ => false) (knightMovePointDart ⟨x, hx⟩) by
    unfold Diagram.PD.smooth
    simp only [show s (knightMovePointDart ⟨x, hx⟩).1.val = false from hs]]
  exact edge_smooth_knightMovePointDart ⟨x, hx⟩

/-- **A saddle multiplies by the transposition of the two points of its crossing.** -/
theorem statePerm_knightMovePoints_update (s : ℕ → Bool) (c : ℕ) (hc : c < 38)
    (hs : s c = false) :
    ColourCycle.statePerm knightMovePoints (Function.update s c true) =
      ColourCycle.statePerm knightMovePoints s *
        Equiv.swap (ColourCycle.point 76 (2 * c)) (ColourCycle.point 76 (2 * c + 1)) := by
  have e : (fun d : knightMoveDiagram.Crossing => Function.update s c true d.val) =
      Function.update (fun d : knightMoveDiagram.Crossing => s d.val) ⟨c, hc⟩ true := by
    funext d
    simp only [Function.update_apply, Fin.ext_iff]
  rw [ColourCycle.statePerm, e, knightMovePoints.perm_update (c := ⟨c, hc⟩) hs,
    ← ColourCycle.statePerm]
  congr 2 <;> exact Fin.ext (Nat.mod_eq_of_lt (by omega)).symm

end Knot
