/-
An integer polygon that draws the diagram of the knot of Hayden and Sundberg.
-/
import Canon.Knot.BallSurface.HaydenSundberg
import Canon.Knot.BallSurface.Proofs.Khovanov.ApartBlocks
import Canon.Knot.BallSurface.Proofs.Khovanov.PolygonWindow

/-!
# The polygon of the knot `J`

An integer polygon with 86 edges, parallel to the axes, draws the diagram of `J`.  The face that
the two band moves cut is a square; two of its sides run through a window of width 6, the other
two through the window with the coordinates exchanged.  All of it is checked by comparisons of
integers.

## Main definitions

* `FurtherProofs.DiscPair.knotPoint`: the vertices.

## Main results

* `FurtherProofs.DiscPair.draws_knotPD`.
-/

noncomputable section

open Diagram Diagram.IntPolygons
open FarFloer.HaydenSundberg Knot.HaydenSundberg

namespace FurtherProofs.DiscPair

/-- The number of edges, less one, of the polygon. -/
abbrev knotSize : Fin 1 → ℕ := fun _ => 85

/-- The vertices of the polygon, in order. -/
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

/-- The vertices of the polygon. -/
def knotPoint (j : Fin 1) (i : Fin (knotSize j + 1)) : ℤ × ℤ × ℤ :=
  knotVertices.getD i (0, 0, 0)

/-- The lower passages. -/
def knotUnder : Fin knotPD.numCrossings → Σ j : Fin 1, Fin (knotSize j + 1) :=
  fun c => ⟨0, (![69, 75, 80, 63, 37, 10, 48, 19, 58, 12, 35, 21, 46, 33, 6, 61, 82] :
    Fin 17 → Fin 86) c⟩

/-- The upper passages. -/
def knotOver : Fin knotPD.numCrossings → Σ j : Fin 1, Fin (knotSize j + 1) :=
  fun c => ⟨0, (![28, 52, 17, 0, 4, 73, 15, 2, 23, 31, 78, 40, 67, 50, 55, 42, 65] :
    Fin 17 → Fin 86) c⟩

/-- The dart `0` of every crossing leaves along the polygon. -/
abbrev knotSign : Fin knotPD.numCrossings → ℤˣ := fun _ => 1

set_option maxRecDepth 100000 in
/-- The polygon draws the diagram of `J`. -/
theorem draws_knotPD : Draws knotPD knotPoint knotUnder knotOver knotSign where
  horizontal := by decide +kernel
  apart := apart_of_drawingBlocksB 30 (by decide +kernel)
  crossing := by decide +kernel
  injective := by unfold Function.Injective; decide +kernel
  next := next_of_nextWalkB (by decide +kernel)
  covered := by decide +kernel
  loops := by decide +kernel

end FurtherProofs.DiscPair

end
