/-
The band moves of Hayden and Sundberg lead to trivial links.
-/
import Canon.Knot.BallSurface.HaydenSundberg
import Canon.Lemmas.Kirby.ExoticTrace.BoundaryMoves.Chain.Regular
import Canon.Lemmas.FurtherNotions.HaydenSundberg.FlatPolygons
import Canon.Lemmas.FurtherProofs.HaydenSundberg.PackedPolygons

/-!
# The links after the band moves

The diagram of 17 crossings after each band move is drawn by two integer polygons with 46 and 44
edges in all.  Dropping 31 and 28 of their vertices one after the other, each across a triangle
that the polygons do not meet, leaves polygons without crossings.  So both links are trivial.

## Main results

* `FurtherNotions.HaydenSundberg.isotopicB_unlink_bandCode`: the links after the band moves are trivial
  links of two components.
-/

noncomputable section

open Diagram Diagram.IntPolygons Knot Knot.PolygonChain Knot.HaydenSundberg
open FurtherProofs
open scoped Manifold

namespace FurtherNotions.HaydenSundberg

/-- The polygons that draw the diagram after a band move. -/
def bandPolygons : Fin 2 → List (List Point) := ![
  [[(14, 16, 1), (14, 18, 1), (14, 26, 1), (2, 26, 1), (2, 22, 1), (2, 12, 1), (2, 10, 1),
    (2, 0, 1), (5, 0, 1), (5, 10, 1), (5, 12, 1), (5, 22, 1), (11, 22, 2), (17, 22, 2),
    (21, 22, 1), (29, 22, 1), (29, 5, 1), (6, 5, 1), (4, 5, 0), (0, 5, 1), (0, 11, 1), (4, 11, 2),
    (6, 11, 1), (10, 11, 1)],
   [(8, 29, 0), (18, 29, 1), (20, 29, 1), (30, 29, 2), (30, 31, 1), (20, 31, 1), (19, 31, 1),
    (19, 27, 2), (19, 17, 0), (9, 17, 1), (7, 17, 1), (3, 17, 2), (1, 17, 1), (1, 32, 1),
    (25, 32, 1), (25, 30, 0), (25, 28, 2), (25, 16, 1), (8, 9, 1), (8, 13, 2), (8, 21, 1),
    (8, 23, 1)]],
  [[(26, 15, 2), (26, 9, 2), (20, 9, 2), (12, 9, 2), (10, 9, 2), (8, 9, 0), (7, 9, 2), (7, 21, 0),
    (7, 23, 1), (16, 23, 2), (16, 17, 3), (16, 13, 1), (16, 5, 1), (23, 4, 1), (23, 14, 2),
    (23, 16, 3), (23, 24, 2), (0, 24, 1), (0, 15, 2), (6, 15, 1), (8, 15, 2), (10, 15, 1),
    (12, 15, 1), (20, 15, 2)],
   [(3, 22, 2), (11, 22, 2), (11, 18, 0), (11, 12, 1), (11, 6, 2), (11, 4, 3), (11, 0, 2),
    (27, 0, 1), (27, 20, 1), (19, 20, 1), (13, 20, 1), (9, 20, 2), (9, 10, 2), (9, 8, 1),
    (9, 2, 2), (13, 2, 1), (12, 5, 2), (10, 5, 2), (8, 5, 2), (3, 8, 2)]]]

/-- The numbers of edges of the polygons, less one. -/
abbrev bandSize : Fin 2 → Fin 2 → ℕ := ![![23, 21], ![23, 19]]

/-- The vertices of the polygons. -/
def bandVertex (i j : Fin 2) (l : Fin (bandSize i j + 1)) : ℤ × ℤ × ℤ :=
  ((bandPolygons i).getD j []).getD l (0, 0, 0)

/-- The edges that pass below at the crossings. -/
def lowerEdge : (i : Fin 2) → Fin 17 → Σ j : Fin 2, Fin (bandSize i j + 1)
  | 0 => ![⟨0, 22⟩, ⟨0, 1⟩, ⟨0, 4⟩, ⟨0, 18⟩, ⟨1, 1⟩, ⟨1, 8⟩, ⟨0, 10⟩, ⟨1, 14⟩, ⟨0, 14⟩, ⟨1, 9⟩,
    ⟨1, 21⟩, ⟨1, 15⟩, ⟨0, 9⟩, ⟨1, 20⟩, ⟨1, 7⟩, ⟨0, 17⟩, ⟨0, 5⟩]
  | 1 => ![⟨0, 18⟩, ⟨0, 20⟩, ⟨0, 22⟩, ⟨0, 13⟩, ⟨1, 3⟩, ⟨0, 6⟩, ⟨1, 9⟩, ⟨0, 11⟩, ⟨1, 13⟩, ⟨0, 7⟩,
    ⟨1, 2⟩, ⟨1, 16⟩, ⟨1, 8⟩, ⟨1, 1⟩, ⟨0, 4⟩, ⟨1, 14⟩, ⟨0, 23⟩]

/-- The edges that pass above at the crossings. -/
def upperEdge : (i : Fin 2) → Fin 17 → Σ j : Fin 2, Fin (bandSize i j + 1)
  | 0 => ![⟨1, 18⟩, ⟨0, 12⟩, ⟨1, 11⟩, ⟨0, 6⟩, ⟨1, 6⟩, ⟨0, 0⟩, ⟨1, 10⟩, ⟨1, 4⟩, ⟨1, 16⟩, ⟨1, 19⟩,
    ⟨0, 2⟩, ⟨1, 2⟩, ⟨0, 21⟩, ⟨0, 11⟩, ⟨0, 13⟩, ⟨0, 8⟩, ⟨0, 20⟩]
  | 1 => ![⟨1, 19⟩, ⟨1, 11⟩, ⟨0, 10⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 19⟩, ⟨0, 9⟩, ⟨0, 2⟩, ⟨1, 17⟩, ⟨1, 0⟩,
    ⟨0, 21⟩, ⟨1, 4⟩, ⟨0, 15⟩, ⟨1, 10⟩, ⟨1, 12⟩, ⟨1, 5⟩, ⟨0, 14⟩]

/-- The vertices that are dropped. -/
def bandSteps : Fin 2 → List Step := ![
  [.delete 0 16, .delete 1 13, .delete 1 5, .delete 1 7, .delete 0 1, .delete 1 14, .delete 1 16,
    .delete 1 10, .delete 1 13, .delete 1 6, .delete 0 6, .delete 1 4, .delete 0 2, .delete 1 0,
    .delete 1 10, .delete 0 4, .delete 1 0, .delete 0 18, .delete 0 9, .delete 0 4, .delete 0 2,
    .delete 0 14, .delete 1 0, .delete 1 6, .delete 0 13, .delete 0 0, .delete 0 7, .delete 1 2,
    .delete 0 5, .delete 0 9, .delete 0 8],
  [.delete 0 2, .delete 1 17, .delete 1 12, .delete 1 7, .delete 0 21, .delete 1 8, .delete 1 10,
    .delete 0 20, .delete 0 4, .delete 1 2, .delete 0 17, .delete 0 2, .delete 1 6, .delete 0 12,
    .delete 1 5, .delete 0 1, .delete 0 15, .delete 0 10, .delete 0 11, .delete 0 0, .delete 0 11,
    .delete 1 2, .delete 1 3, .delete 1 5, .delete 0 5, .delete 1 0, .delete 0 1, .delete 0 8]]

/-- The polygons that are left, without crossings. -/
def flatPolygons : Fin 2 → List (List Point) := ![
  [[(14, 18, 1), (21, 22, 1), (29, 22, 1), (29, 5, 1), (4, 5, 0), (0, 11, 1), (10, 11, 1),
    (14, 16, 1)],
   [(8, 29, 0), (7, 17, 1), (3, 17, 2), (1, 32, 1), (25, 30, 0), (25, 28, 2), (8, 13, 2)]],
  [[(6, 15, 1), (7, 23, 1), (16, 23, 2), (16, 17, 3), (23, 14, 2), (23, 24, 2), (0, 24, 1),
    (0, 15, 2)],
   [(11, 18, 0), (13, 20, 1), (9, 10, 2), (9, 8, 1), (12, 5, 2), (10, 5, 2), (3, 8, 2),
    (11, 22, 2)]]]

/-- The polygons draw the diagrams after the band moves. -/
theorem draws_bandPD (i : Fin 2) :
    Draws (bandPD i) (bandVertex i) (lowerEdge i) (upperEdge i) fun _ => 1 where
  horizontal := by revert i; decide +kernel
  apart := apart_of_apartPairsB (by revert i; decide +kernel)
  crossing := by revert i; decide +kernel
  injective := by revert i; unfold Function.Injective; decide +kernel
  next := by revert i; decide +kernel
  covered := by revert i; decide +kernel
  loops := rfl

/-- **The band moves lead to trivial links** of two components: the links of all frames of the
diagrams are isotopic to two round circles side by side. -/
theorem isotopicB_unlink_bandCode (i : Fin 2) (G : Frame (bandCode i)) :
    G.n = 2 ∧ G.link.IsotopicB (unlink G.n) :=
  isotopicB_unlink_of_run (draws_bandPD i) (S := bandPolygons i) (T := flatPolygons i)
    (steps := bandSteps i) (by clear G; revert i; decide +kernel) (by clear G; revert i; decide)
    (PackedPolygons.isValid_of_validB 0 (by clear G; revert i; decide +kernel))
    (by clear G; revert i; decide +kernel)
    (PackedPolygons.eq_some_of_runsB 0 (by clear G; revert i; decide +kernel))
    (by clear G; revert i; decide +kernel) G

/-- The link after a band move is the one of every frame of two loops, up to isotopy and the
numbering of the components. -/
theorem exists_isotopicB_of_loops_eq_two (i : Fin 2) (F : Frame (bandCode i))
    {X : Σ P : PD, P.Orientation} (h : X.1.numCrossings = 0) (h2 : X.1.loops = 2) (G : Frame X) :
    ∃ (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n)
      (e : Fin F.n ≃ Fin G.n), F.link.IsotopicB L ∧ ∀ i θ, G.link (e i) θ = L i θ := by
  obtain ⟨hF, hF'⟩ := isotopicB_unlink_bandCode i F
  obtain ⟨hG, hG'⟩ := isotopicB_unlink_of_numCrossings_eq_zero h G
  obtain ⟨n, L, D, hD, comp, par, hm, loop⟩ := F
  obtain ⟨n', L', D', hD', comp', par', hm', loop'⟩ := G
  obtain rfl : n = n' := hF.trans (hG.trans h2).symm
  exact ⟨L', .refl _, hF'.trans hG'.symm, fun _ _ => rfl⟩

end FurtherNotions.HaydenSundberg

end
