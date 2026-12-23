/-
A polygon that draws the knot of Hayden and Sundberg, with a window for each of the two bands.
-/
import Canon.Knot.BallSurface.HaydenSundberg
import Canon.Lemmas.Kirby.ExoticTrace.BoundaryMoves.Chain.Regular

/-!
# A polygon drawing the knot of Hayden and Sundberg

The diagram of 17 crossings is drawn by a polygon of 86 edges with integer vertices, whose edges
are parallel to the axes and cross in midpoints.  Each of the two bands lies in a rectangle which
the polygon meets in two antiparallel edges only.

## Main definitions and results

* `FurtherNotions.HaydenSundberg.knotPoint`: the polygon.
* `FurtherNotions.HaydenSundberg.draws_knotPoint`: it draws the diagram of the knot.
* `FurtherNotions.HaydenSundberg.bandEdge`: the two edges at a band.
-/

open Diagram Diagram.IntPolygons Knot.HaydenSundberg

namespace FurtherNotions.HaydenSundberg

/-- The number of edges, less one. -/
abbrev knotSize : Fin 1 → ℕ := fun _ => 85

/-- The vertices, in their order. -/
def knotVertices : List (ℤ × ℤ × ℤ) := [
  (24, 15, 1), (24, 17, 1), (24, 27, 1), (24, 29, 1), (24, 31, 1), (24, 33, 1), (24, 39, 0),
  (24, 41, 0), (24, 44, 0), (36, 44, 0), (36, 37, 0), (36, 35, 0), (36, 33, 0), (36, 31, 0),
  (36, 28, 0), (33, 28, 1), (31, 28, 1), (29, 28, 1), (27, 28, 1), (25, 28, 0), (23, 28, 0),
  (13, 28, 0), (11, 28, 0), (9, 28, 1), (7, 28, 1), (4, 28, 0), (4, 4, 0), (40, 4, 0), (40, 15, 1),
  (40, 17, 1), (40, 32, 0), (37, 32, 1), (35, 32, 1), (33, 32, 0), (31, 32, 0), (29, 32, 0),
  (27, 32, 0), (25, 32, 0), (23, 32, 0), (12, 32, 0), (12, 29, 1), (12, 27, 1), (12, 17, 1),
  (12, 15, 1), (12, 8, 0), (32, 8, 0), (32, 15, 0), (32, 17, 0), (32, 27, 0), (32, 29, 0),
  (32, 31, 1), (32, 33, 1), (32, 35, 1), (32, 37, 1), (32, 40, 0), (25, 40, 1), (23, 40, 1),
  (8, 40, 0), (8, 29, 0), (8, 27, 0), (8, 16, 0), (11, 16, 0), (13, 16, 0), (23, 16, 0),
  (25, 16, 0), (27, 16, 1), (29, 16, 1), (31, 16, 1), (33, 16, 1), (39, 16, 0), (41, 16, 0),
  (44, 16, 0), (44, 36, 0), (37, 36, 1), (35, 36, 1), (33, 36, 0), (31, 36, 0), (28, 36, 0),
  (28, 33, 1), (28, 31, 1), (28, 29, 0), (28, 27, 0), (28, 17, 0), (28, 15, 0), (28, 12, 0),
  (24, 12, 0)]

/-- The polygon. -/
def knotPoint (j : Fin 1) (i : Fin (knotSize j + 1)) : ℤ × ℤ × ℤ :=
  knotVertices.getD i (0, 0, 0)

/-- The edge that passes under at a crossing. -/
def knotUnder (c : Fin knotPD.numCrossings) : Σ j : Fin 1, Fin (knotSize j + 1) :=
  ⟨0, (![69, 75, 80, 63, 37, 10, 48, 19, 58, 12, 35, 21, 46, 33, 6, 61, 82] : Fin 17 → Fin 86) c⟩

/-- The edge that passes over at a crossing. -/
def knotOver (c : Fin knotPD.numCrossings) : Σ j : Fin 1, Fin (knotSize j + 1) :=
  ⟨0, (![28, 52, 17, 0, 4, 73, 15, 2, 23, 31, 78, 40, 67, 50, 55, 42, 65] : Fin 17 → Fin 86) c⟩

/-- Every dart `0` leaves in the direction of the polygon. -/
abbrev knotSign : Fin knotPD.numCrossings → ℤˣ := fun _ => 1

/-- The diagram of the knot is directed along the polygon. -/
theorem knotOut_iff : ∀ d : Fin 17 × ZMod 4, knotOut d.1 d.2 = true ↔
    direction (n := 17) knotPoint knotUnder knotOver knotSign d = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- **The polygon draws the diagram of the knot.** -/
theorem draws_knotPoint : Draws knotPD knotPoint knotUnder knotOver knotSign where
  horizontal := by decide +kernel
  apart := apart_of_apartPairsB (by decide +kernel)
  crossing := by decide +kernel
  injective := by
    unfold Function.Injective
    decide +kernel
  next := by decide +kernel
  covered := by decide +kernel
  loops := rfl

/-- The two edges at the band number `i`. -/
def bandEdge : Fin 2 → Fin 2 → Fin 86 := ![![1, 41], ![20, 62]]

/-- The coordinate across the band number `i`, from its centre. -/
def bandAcross (i : Fin 2) (p : ℤ × ℤ × ℤ) : ℤ := ![p.1 - 18, p.2.1 - 22] i

/-- The coordinate along the two edges at the band number `i`, from its centre. -/
def bandAlong (i : Fin 2) (p : ℤ × ℤ × ℤ) : ℤ := ![p.2.1 - 22, 18 - p.1] i

/-- The height of the band number `i`. -/
def bandHeight : Fin 2 → ℤ := ![1, 0]

/-- The two edges at a band run in opposite directions at its height. -/
theorem bandEdge_spec : ∀ i, ∀ k : Fin 2,
    (bandAcross i (knotPoint 0 (bandEdge i k)) = ![6, -6] k ∧
      bandAlong i (knotPoint 0 (bandEdge i k)) = ![-5, 5] k ∧
      (knotPoint 0 (bandEdge i k)).2.2 = bandHeight i) ∧
    bandAcross i (knotPoint 0 (bandEdge i k + 1)) = ![6, -6] k ∧
      bandAlong i (knotPoint 0 (bandEdge i k + 1)) = ![5, -5] k ∧
      (knotPoint 0 (bandEdge i k + 1)).2.2 = bandHeight i := by
  decide +kernel

/-- No other edge meets a band. -/
theorem bandEdge_apart : ∀ i, ∀ j : Fin 86, j = bandEdge i 0 ∨ j = bandEdge i 1 ∨
    (bandAcross i (knotPoint 0 j) ≤ -8 ∧ bandAcross i (knotPoint 0 (j + 1)) ≤ -8) ∨
    (8 ≤ bandAcross i (knotPoint 0 j) ∧ 8 ≤ bandAcross i (knotPoint 0 (j + 1))) ∨
    (bandAlong i (knotPoint 0 j) ≤ -4 ∧ bandAlong i (knotPoint 0 (j + 1)) ≤ -4) ∨
    (4 ≤ bandAlong i (knotPoint 0 j) ∧ 4 ≤ bandAlong i (knotPoint 0 (j + 1))) := by
  decide +kernel

/-- The place of a dart after the first edge at the band number `i`, in edges. -/
def bandPlace (i : Fin 2) (d : Fin 17 × ZMod 4) : ℕ :=
  (passage knotUnder knotOver d).2 +
    if ((passage knotUnder knotOver d).2 : ℕ) < bandEdge i 0 then 86 else 0

/-- No dart is on an edge at a band. -/
theorem bandPlace_spec : ∀ i d, (bandEdge i 0 : ℕ) < bandPlace i d ∧
    bandPlace i d ≠ bandEdge i 1 ∧ bandPlace i d < bandEdge i 0 + 86 := by
  decide +kernel

/-- Opposite darts are at one place. -/
theorem bandPlace_add_two : ∀ i (d : Fin 17 × ZMod 4),
    bandPlace i (d.1, d.2 + 2) = bandPlace i d := by
  decide +kernel

/-- Darts lie on both sides of the band. -/
theorem exists_bandPlace : ∀ i, (∃ d, bandPlace i d < bandEdge i 1) ∧
    ∃ d, (bandEdge i 1 : ℕ) < bandPlace i d := by
  decide +kernel

/-- After the band an arc leads to the next dart on its side, or from the last one to the first. -/
theorem bandPlace_bandArcs : ∀ i d, knotOut d.1 d.2 = true →
    (bandPlace i d < bandEdge i 1 ↔ bandPlace i (bandArcs i d) < bandEdge i 1) ∧
      ((bandPlace i d < bandPlace i (bandArcs i d) ∧ ∀ d', ¬ (bandPlace i d < bandPlace i d' ∧
          bandPlace i d' < bandPlace i (bandArcs i d))) ∨
        (bandPlace i (bandArcs i d) ≤ bandPlace i d ∧ ∀ d',
          (bandPlace i d' < bandEdge i 1 ↔ bandPlace i d < bandEdge i 1) →
            bandPlace i d' ≤ bandPlace i d ∧ bandPlace i (bandArcs i d) ≤ bandPlace i d')) := by
  decide +kernel

end FurtherNotions.HaydenSundberg
