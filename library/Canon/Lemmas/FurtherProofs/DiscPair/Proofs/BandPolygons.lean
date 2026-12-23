/-
Integer polygons that draw the diagrams after the band moves, and their way to triangles.
-/
import Canon.Knot.BallSurface.HaydenSundberg
import Canon.Knot.BallSurface.Proofs.Khovanov.ApartBlocks
import Canon.Lemmas.FurtherProofs.HaydenSundberg.PackedPolygons

/-!
# The polygons after the band moves

The diagram after each band move is drawn by two integer polygons.  Checked moves, each of which
drops one vertex, carry them to two triangles with disjoint shadows.

## Main definitions

* `FurtherProofs.DiscPair.bandPoint`: the vertices.

## Main results

* `FurtherProofs.DiscPair.draws_bandPD`.
* `FurtherProofs.DiscPair.bandMoves_run`.
-/

noncomputable section

open Diagram Diagram.IntPolygons Knot.PolygonChain
open FarFloer.HaydenSundberg Knot.HaydenSundberg

namespace FurtherProofs.DiscPair

/-- The vertices of the two polygons that draw the diagram after a band move. -/
def bandVertices : Fin 2 → List (List Point) := ![
  [
    [(19, 16, 0), (21, 16, 0), (24, 16, 0), (24, 19, 1), (24, 21, 1), (24, 23, 0), (24, 25, 0),
    (24, 28, 0), (21, 28, 1), (19, 28, 1), (12, 28, 0), (12, 21, 0), (12, 19, 0), (12, 17, 0),
    (12, 15, 0), (12, 9, 1), (12, 7, 1), (12, 4, 0), (16, 4, 0), (16, 7, 1), (16, 9, 1),
    (16, 15, 0), (16, 17, 0), (16, 19, 0), (16, 21, 0), (16, 24, 0), (19, 24, 1), (21, 24, 1),
    (23, 24, 1), (25, 24, 1), (27, 24, 1), (29, 24, 1), (31, 24, 0), (33, 24, 0), (36, 24, 0),
    (36, 8, 0), (17, 8, 0), (15, 8, 0), (13, 8, 0), (11, 8, 0), (4, 8, 0), (4, 16, 0), (11, 16, 1),
    (13, 16, 1), (15, 16, 1), (17, 16, 1)],
    [(20, 15, 1), (20, 17, 1), (20, 19, 1), (20, 21, 1), (20, 23, 0), (20, 25, 0), (20, 27, 0),
    (20, 29, 0), (20, 32, 0), (27, 32, 0), (29, 32, 0), (31, 32, 1), (33, 32, 1), (40, 32, 0),
    (40, 36, 0), (33, 36, 1), (31, 36, 1), (28, 36, 0), (28, 33, 1), (28, 31, 1), (28, 25, 0),
    (28, 23, 0), (28, 20, 0), (25, 20, 0), (23, 20, 0), (21, 20, 0), (19, 20, 0), (17, 20, 1),
    (15, 20, 1), (13, 20, 1), (11, 20, 1), (8, 20, 0), (8, 40, 0), (32, 40, 0), (32, 37, 0),
    (32, 35, 0), (32, 33, 0), (32, 31, 0), (32, 25, 1), (32, 23, 1), (32, 12, 0), (20, 12, 0)]],
  [
    [(7, 24, 0), (9, 24, 0), (11, 24, 1), (13, 24, 1), (15, 24, 0), (17, 24, 0), (19, 24, 1),
    (21, 24, 1), (27, 24, 0), (29, 24, 0), (31, 24, 0), (33, 24, 0), (36, 24, 0), (36, 20, 0),
    (33, 20, 1), (31, 20, 1), (29, 20, 1), (27, 20, 1), (21, 20, 1), (19, 20, 1), (17, 20, 0),
    (15, 20, 0), (12, 20, 0), (12, 23, 0), (12, 25, 0), (12, 31, 0), (12, 33, 0), (12, 36, 0),
    (28, 36, 0), (28, 29, 1), (28, 27, 1), (28, 25, 1), (28, 23, 1), (28, 21, 0), (28, 19, 0),
    (28, 8, 0), (32, 8, 0), (32, 19, 0), (32, 21, 0), (32, 23, 1), (32, 25, 1), (32, 27, 1),
    (32, 29, 1), (32, 40, 0), (4, 40, 0), (4, 24, 0)],
    [(8, 23, 1), (8, 25, 1), (8, 32, 0), (11, 32, 1), (13, 32, 1), (20, 32, 0), (20, 29, 0),
    (20, 27, 0), (20, 25, 0), (20, 23, 0), (20, 21, 0), (20, 19, 0), (20, 17, 1), (20, 15, 1),
    (20, 13, 1), (20, 11, 1), (20, 4, 0), (40, 4, 0), (40, 28, 0), (33, 28, 0), (31, 28, 0),
    (29, 28, 0), (27, 28, 0), (21, 28, 1), (19, 28, 1), (16, 28, 0), (16, 25, 1), (16, 23, 1),
    (16, 21, 1), (16, 19, 1), (16, 17, 0), (16, 15, 0), (16, 12, 0), (19, 12, 0), (21, 12, 0),
    (24, 12, 0), (24, 16, 0), (21, 16, 0), (19, 16, 0), (17, 16, 1), (15, 16, 1), (8, 16, 0)]]]

/-- The numbers of edges, less one, of the two polygons. -/
abbrev bandSize : Fin 2 → ℕ := ![45, 41]

/-- The vertices of the polygons. -/
def bandPoint (i : Fin 2) (j : Fin 2) (l : Fin (bandSize j + 1)) : ℤ × ℤ × ℤ :=
  ((bandVertices i).getD j []).getD l (0, 0, 0)

/-- The lower passages. -/
def bandUnder (i : Fin 2) : Fin (bandPD i).numCrossings → Σ j : Fin 2, Fin (bandSize j + 1) :=
  ![![⟨0, 0⟩, ⟨0, 5⟩, ⟨0, 11⟩, ⟨0, 38⟩, ⟨1, 9⟩, ⟨1, 23⟩, ⟨0, 23⟩, ⟨1, 34⟩, ⟨0, 32⟩, ⟨1, 25⟩, ⟨1, 6⟩,
      ⟨1, 36⟩, ⟨0, 21⟩, ⟨1, 4⟩, ⟨1, 20⟩, ⟨0, 36⟩, ⟨0, 13⟩],
    ![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 8⟩, ⟨0, 37⟩, ⟨1, 10⟩, ⟨0, 23⟩, ⟨1, 21⟩, ⟨0, 33⟩, ⟨1, 30⟩, ⟨0, 25⟩, ⟨1, 8⟩,
      ⟨1, 37⟩, ⟨1, 19⟩, ⟨1, 6⟩, ⟨0, 20⟩, ⟨1, 33⟩, ⟨0, 10⟩]] i

/-- The upper passages. -/
def bandOver (i : Fin 2) : Fin (bandPD i).numCrossings → Σ j : Fin 2, Fin (bandSize j + 1) :=
  ![![⟨1, 0⟩, ⟨0, 28⟩, ⟨1, 29⟩, ⟨0, 15⟩, ⟨1, 18⟩, ⟨0, 3⟩, ⟨1, 27⟩, ⟨1, 15⟩, ⟨1, 38⟩, ⟨1, 2⟩, ⟨0, 8⟩,
      ⟨1, 11⟩, ⟨0, 44⟩, ⟨0, 26⟩, ⟨0, 30⟩, ⟨0, 19⟩, ⟨0, 42⟩],
    ![⟨1, 0⟩, ⟨1, 26⟩, ⟨0, 31⟩, ⟨0, 14⟩, ⟨0, 18⟩, ⟨0, 2⟩, ⟨0, 29⟩, ⟨0, 16⟩, ⟨1, 39⟩, ⟨1, 3⟩, ⟨0, 6⟩,
      ⟨1, 12⟩, ⟨0, 41⟩, ⟨1, 23⟩, ⟨1, 28⟩, ⟨1, 14⟩, ⟨0, 39⟩]] i

/-- The checked moves to two triangles. -/
def bandMoves : Fin 2 → List Step := ![
  [.delete 0 8, .delete 1 20, .delete 0 8, .delete 1 35, .delete 1 26, .delete 0 10, .delete 0 14,
    .delete 1 0, .delete 1 30, .delete 0 16, .delete 0 21, .delete 1 27, .delete 0 15, .delete 1 35,
    .delete 1 18, .delete 1 18, .delete 1 17, .delete 0 34, .delete 1 21, .delete 1 9, .delete 0 20,
    .delete 1 24, .delete 1 7, .delete 1 25, .delete 0 20, .delete 0 30, .delete 0 32, .delete 0 32,
    .delete 1 1, .delete 1 22, .delete 0 25, .delete 0 29, .delete 0 0, .delete 0 7, .delete 0 18,
    .delete 0 27, .delete 1 13, .delete 1 20, .delete 1 18, .delete 1 8, .delete 1 0, .delete 0 18,
    .delete 0 23, .delete 1 5, .delete 1 17, .delete 1 13, .delete 0 8, .delete 0 22, .delete 0 9,
    .delete 0 11, .delete 0 9, .delete 0 14, .delete 0 5, .delete 0 9, .delete 0 15, .delete 0 2,
    .delete 1 2, .delete 1 8, .delete 0 2, .delete 1 1, .delete 0 11, .delete 0 3, .delete 1 13,
    .delete 1 6, .delete 1 6, .delete 0 4, .delete 0 3, .delete 0 5, .delete 1 9, .delete 0 0,
    .delete 1 0, .delete 0 3, .delete 1 3, .delete 0 6, .delete 0 5, .delete 1 5, .delete 0 0,
    .delete 1 0, .delete 0 3, .delete 1 3, .delete 1 2, .delete 1 1],
  [.delete 0 0, .delete 0 1, .delete 0 2, .delete 0 3, .delete 0 4, .delete 0 5, .delete 0 6,
    .delete 0 7, .delete 0 8, .delete 0 9, .delete 0 10, .delete 0 11, .delete 0 12, .delete 0 13,
    .delete 0 14, .delete 0 15, .delete 0 16, .delete 0 17, .delete 0 18, .delete 0 20, .delete 1 0,
    .delete 1 1, .delete 1 2, .delete 1 3, .delete 1 4, .delete 1 5, .delete 1 6, .delete 1 7,
    .delete 1 8, .delete 1 9, .delete 1 10, .delete 1 13, .delete 1 14, .delete 1 15, .delete 1 16,
    .delete 1 18, .delete 1 19, .delete 1 20, .delete 1 21, .delete 1 22, .delete 0 2, .delete 0 3,
    .delete 0 5, .delete 0 6, .delete 0 8, .delete 0 9, .delete 0 11, .delete 1 0, .delete 1 2,
    .delete 1 3, .delete 1 4, .delete 1 5, .delete 1 7, .delete 1 8, .delete 1 11, .delete 0 0,
    .delete 0 1, .delete 0 3, .delete 0 4, .delete 0 8, .delete 1 1, .delete 1 2, .delete 1 6,
    .delete 1 10, .delete 0 2, .delete 0 4, .delete 0 8, .delete 1 2, .delete 1 3, .delete 1 6,
    .delete 0 0, .delete 0 5, .delete 0 8, .delete 1 0, .delete 1 3, .delete 1 4, .delete 0 0,
    .delete 0 2, .delete 0 3, .delete 0 4, .delete 1 0, .delete 0 0]]

/-- The two triangles at the end of the moves. -/
def bandTriangles : Fin 2 → List (List Point) := ![
  [[(4, 16, 0), (33, 24, 0), (17, 8, 0)], [(32, 40, 0), (20, 21, 1), (20, 23, 0)]],
  [[(4, 40, 0), (12, 36, 0), (32, 27, 1)], [(13, 32, 1), (16, 25, 1), (8, 23, 1)]]]

set_option maxRecDepth 100000 in
/-- The polygons draw the diagram after the band move. -/
theorem draws_bandPD :
    ∀ i, Draws (bandPD i) (bandPoint i) (bandUnder i) (bandOver i) fun _ => 1 := by
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · exact {
      horizontal := by decide +kernel
      apart := apart_of_drawingBlocksB 30 (by decide +kernel)
      crossing := by decide +kernel
      injective := by unfold Function.Injective; decide +kernel
      next := next_of_nextWalkB (by decide +kernel)
      covered := by decide +kernel
      loops := by decide +kernel }
  · exact {
      horizontal := by decide +kernel
      apart := apart_of_drawingBlocksB 30 (by decide +kernel)
      crossing := by decide +kernel
      injective := by unfold Function.Injective; decide +kernel
      next := next_of_nextWalkB (by decide +kernel)
      covered := by decide +kernel
      loops := by decide +kernel }

/-- The moves to two triangles are checked. -/
theorem bandMoves_run : ∀ i, run (bandMoves i) (bandVertices i) = some (bandTriangles i) :=
  Fin.forall_fin_two.2 ⟨PackedPolygons.eq_some_of_runsB 1000 (by decide +kernel),
    PackedPolygons.eq_some_of_runsB 1000 (by decide +kernel)⟩

end FurtherProofs.DiscPair

end
