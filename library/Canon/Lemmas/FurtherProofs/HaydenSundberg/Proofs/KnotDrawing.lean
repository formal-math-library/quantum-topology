/-
The knot of the fusion is the knot of Hayden and Sundberg.
-/
import Canon.Knot.BallSurface.HaydenSundberg
import Canon.Knot.BallSurface.Proofs.Khovanov.ApartBlocks
import Canon.Lemmas.Knot.PolygonChain.Isotopy
import Canon.Lemmas.FurtherProofs.HaydenSundberg.FusionPolygons
import Canon.Lemmas.FurtherProofs.HaydenSundberg.HalfTurn
import Canon.Lemmas.FurtherProofs.HaydenSundberg.PackedPolygons

/-!
# The diagram of the knot of the fusion

The knot that is fused with an unknot is the one with the diagram `knotCode`.  Its polygon is put in
general position by checked steps.  Seen from behind it shows that diagram, with the direction of
the code.

## Main definitions and results

* `FurtherProofs.HaydenSundberg.drawnVertices`: the polygon in general position.
* `FurtherProofs.HaydenSundberg.draws_turnedPoint`
* `FurtherProofs.HaydenSundberg.isotopicB_of_isMarking`: every knot with the diagram `knotCode` is
  isotopic to the links near the polygon of the knot.
-/

noncomputable section

open Diagram Diagram.IntPolygons Knot.PolygonChain
open FarFloer.HaydenSundberg Knot.HaydenSundberg Knot
open scoped Manifold

namespace FurtherProofs.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The vertices of the knot in general position: the edges at the corners are slanted, and every
passage of a crossing has an edge of its own. -/
def drawnVertices : List Point :=
  [(-34, 41, 5), (-34, 42, 0), (49, 42, 0), (51, 42, 0), (70, 42, 0), (70, 43, 8), (70, 45, 8),
    (70, 47, 8), (70, 48, 0), (69, 48, 0), (67, 48, 0), (65, 48, 0), (51, 48, 0), (49, 48, 0),
    (-38, 48, 0), (-38, 47, 8), (-38, 41, 8), (-38, 39, 8), (-38, -41, 8), (-38, -42, 0),
    (74, -42, 0), (74, -41, 8), (74, -39, 8), (74, 21, 8), (74, 23, 8), (74, 43, 8), (74, 44, 0),
    (73, 44, 0), (71, 44, 0), (69, 44, 0), (66, 44, 0), (66, 45, 8), (66, 47, 8), (66, 49, 8),
    (66, 51, 8), (66, 52, 0), (67, 52, 0), (69, 52, 0), (78, 52, 0), (78, 51, 8), (78, 23, 8),
    (78, 22, 0), (77, 22, 0), (75, 22, 0), (73, 22, 0), (50, 22, 0), (50, 23, 8), (50, 39, 8),
    (50, 41, 8), (50, 43, 8), (50, 47, 8), (50, 49, 8), (50, 50, 0), (65, 50, 0), (67, 50, 0),
    (69, 50, 0), (72, 50, 0), (72, 49, 8), (72, 47, 8), (72, 45, 8), (72, 43, 8), (72, 41, 8),
    (72, 40, 0), (51, 40, 0), (49, 40, 0), (-33, 40, 0), (-35, 40, 0), (-37, 40, 0), (-39, 40, 0),
    (-40, 40, 0), (-40, 41, 8), (-40, 53, 8), (-40, 54, 0), (68, 54, 0), (68, 53, 8), (68, 51, 8),
    (68, 49, 8), (68, 47, 8), (68, 46, 0), (69, 46, 0), (71, 46, 0), (73, 46, 0), (76, 46, 0),
    (76, 45, 8), (76, 23, 8), (76, 21, 8), (76, -39, 8), (76, -40, 0), (75, -40, 0), (73, -40, 0),
    (-34, -40, 0), (-34, -39, 5), (-34, 39, 5)]

/-- The vertices after the half turn about the first axis. -/
def turnedPoint (_ : Fin 1) (i : Fin 93) : Point :=
  let p := drawnVertices.getD i (0, 0, 0)
  (p.1, -p.2.1, -p.2.2)

/-- The lower passages. -/
def turnedUnder : Fin knotPD.numCrossings → Σ _ : Fin 1, Fin 93 := fun c =>
  ⟨0, (![84, 92, 5, 76, 50, 21, 59, 32, 74, 23, 48, 33, 58, 47, 16, 75, 6] : Fin 17 → Fin 93) c⟩

/-- The upper passages. -/
def turnedOver : Fin knotPD.numCrossings → Σ _ : Fin 1, Fin 93 := fun c =>
  ⟨0, (![42, 65, 28, 9, 12, 88, 27, 10, 36, 43, 2, 53, 80, 63, 67, 54, 79] : Fin 17 → Fin 93) c⟩

set_option maxRecDepth 100000 in
/-- The polygon draws the diagram after the half turn. -/
theorem draws_turnedPoint :
    Draws (m := fun _ => 92) knotPD turnedPoint turnedUnder turnedOver fun _ => 1 where
  horizontal := by decide +kernel
  apart := apart_of_drawingBlocksB 30 (by decide +kernel)
  crossing := by decide +kernel
  injective := by unfold Function.Injective; decide +kernel
  next := next_of_nextWalkB (by decide +kernel)
  covered := by decide +kernel
  loops := by decide +kernel

/-- The steps that put the polygon in general position. -/
def slantSteps : List Step :=
  [.insert 0 3 (69, 48, 0), .insert 0 1 (67, 48, 0), .insert 0 1 (65, 48, 0),
    .insert 0 1 (51, 48, 0), .insert 0 1 (49, 48, 0), .insert 0 3 (-38, 47, 8), .delete 0 49,
    .insert 0 1 (-38, 41, 8), .insert 0 1 (-38, 39, 8), .insert 0 1 (-38, -41, 8),
    .insert 0 5 (74, -41, 8), .delete 0 52, .insert 0 1 (74, -39, 8), .insert 0 1 (74, 21, 8),
    .insert 0 1 (74, 23, 8), .insert 0 1 (74, 43, 8), .insert 0 3 (73, 44, 0),
    .insert 0 1 (71, 44, 0), .insert 0 1 (69, 44, 0), .insert 0 3 (66, 45, 8), .delete 0 59,
    .insert 0 1 (66, 47, 8), .insert 0 1 (66, 49, 8), .insert 0 1 (66, 51, 8),
    .insert 0 3 (67, 52, 0), .insert 0 1 (69, 52, 0), .insert 0 3 (78, 51, 8), .delete 0 64,
    .insert 0 1 (78, 23, 8), .insert 0 3 (77, 22, 0), .insert 0 1 (75, 22, 0),
    .insert 0 1 (73, 22, 0), .insert 0 3 (50, 23, 8), .delete 0 68, .insert 0 1 (50, 39, 8),
    .insert 0 1 (50, 41, 8), .insert 0 1 (50, 43, 8), .insert 0 1 (50, 47, 8),
    .insert 0 1 (50, 49, 8), .insert 0 3 (65, 50, 0), .insert 0 1 (67, 50, 0),
    .insert 0 1 (69, 50, 0), .insert 0 3 (72, 49, 8), .delete 0 76, .insert 0 1 (72, 47, 8),
    .insert 0 1 (72, 45, 8), .insert 0 1 (72, 43, 8), .insert 0 1 (72, 41, 8),
    .insert 0 3 (51, 40, 0), .insert 0 1 (49, 40, 0), .insert 0 1 (-33, 40, 0),
    .insert 0 1 (-35, 40, 0), .insert 0 1 (-37, 40, 0), .insert 0 1 (-39, 40, 0),
    .insert 0 3 (-40, 41, 8), .delete 0 86, .insert 0 1 (-40, 53, 8), .insert 0 5 (68, 53, 8),
    .delete 0 87, .insert 0 1 (68, 51, 8), .insert 0 1 (68, 49, 8), .insert 0 1 (68, 47, 8),
    .insert 0 3 (69, 46, 0), .insert 0 1 (71, 46, 0), .insert 0 1 (73, 46, 0),
    .insert 0 3 (76, 45, 8), .delete 0 93, .insert 0 1 (76, 23, 8), .insert 0 1 (76, 21, 8),
    .insert 0 1 (76, -39, 8), .insert 0 3 (75, -40, 0), .insert 0 1 (73, -40, 0),
    .insert 0 3 (-34, -39, 5), .delete 0 98, .insert 0 1 (-34, 39, 5), .insert 0 1 (-34, 41, 5),
    .insert 0 3 (49, 42, 0), .insert 0 1 (51, 42, 0), .insert 0 3 (70, 43, 8), .delete 0 102,
    .insert 0 1 (70, 45, 8), .insert 0 1 (70, 47, 8), .delete 0 1, .delete 0 11, .delete 0 7,
    .delete 0 9, .delete 0 6, .delete 0 11, .delete 0 10, .delete 0 10, .delete 0 6, .delete 0 9,
    .delete 0 7]

/-- The run ends at the polygon in general position. -/
theorem slantSteps_eq :
    run slantSteps [splitPolygons.getD 0 []] = some [drawnVertices] :=
  PackedPolygons.eq_some_of_runsB 100 (by decide +kernel)

/-- The polygon runs in the direction of the code. -/
theorem eq_orientation {o : knotPD.Orientation} (ho : ∀ d, o.out d =
    decide (direction (m := fun _ => 92) turnedPoint turnedUnder turnedOver (fun _ => 1) d = 1)) :
    o = knotCode.2 := by
  have hd : ∀ d : Fin 17 × ZMod 4, decide (direction (m := fun _ => 92) turnedPoint turnedUnder
      turnedOver (fun _ => 1) d = 1) = knotOut d.1 d.2 := by decide +kernel
  have hout : o.out = knotCode.2.out := funext fun d => (ho d).trans (hd d)
  obtain ⟨out, he, hop, dir⟩ := o
  cases hout
  congr 1
  exact funext fun l => l.elim0

/-- The vertices in space before the half turn. -/
theorem vertices_turnedPoint (i : Fin 93) : vertices (m := fun _ => 92) 1 turnedPoint 0 i =
    axisTurn Real.pi (point 1 (drawnVertices.getD i (0, 0, 0))) := by
  rw [axisTurn_pi]
  simp [vertices, IntPolygon.vertices, turnedPoint]

/-- **The diagram of the knot of the fusion.** -/
theorem isotopicB_of_isMarking {L M : Link 𝓘(ℝ, E3) E3 1}
    (hL : IsRoundedBy (polyLink 1 1 [splitPolygons.getD 0 []]) L) {P : PlaneDiagram 1}
    {comp : knotPD.Dart → Fin 1} {par : knotPD.Dart → ℝ}
    (hm : knotPD.IsMarking knotCode.2 P comp par) (hM : P.IsDiagramOf M) : L.IsotopicB M := by
  obtain ⟨o, L₀, P₀, par₀, ho, hm₀, hP₀, hnear⟩ := draws_turnedPoint.exists_marking one_pos
  obtain rfl := eq_orientation ho
  obtain ⟨σ, -, hσ⟩ := hm₀.exists_isotopicB_reindex hm hP₀ hM
  rw [Subsingleton.elim σ 1, Link.reindex_one] at hσ
  refine .trans ?_ hσ
  have hfn : List.ofFn (fun i : Fin 93 => drawnVertices.getD i (0, 0, 0)) = drawnVertices := by
    decide +kernel
  obtain ⟨-, hE, hclass⟩ := spec_of_run (n := 1) one_pos rfl
    ((PackedPolygons.isValid_of_validB 100 (S := [splitPolygons.getD 0 []])
      (by decide +kernel)).embedded one_pos rfl) slantSteps_eq
  have hlist : polyLink 1 1 [drawnVertices] = fun _ =>
      List.ofFn fun i : Fin 93 => point 1 (drawnVertices.getD i (0, 0, 0)) := by
    funext i
    rw [Subsingleton.elim i 0]
    exact (congrArg (List.map (point 1)) hfn.symm).trans List.map_ofFn
  refine (hclass L hL).isotopic ?_ hE
  rw [hlist] at hE ⊢
  refine isRoundedBy_ofFn (m := fun _ => 92) (fun i => List.nodup_ofFn.1 (hE.nodup i))
    (nearIso_of_halfTurn ?_)
  have e : (fun (j : Fin 1) (t : ℝ) => axisTurn Real.pi (polygonLoop
      (fun i : Fin 93 => point 1 (drawnVertices.getD i (0, 0, 0))) t)) =
      fun j => polygonLoop (vertices (m := fun _ => 92) 1 turnedPoint j) := by
    funext j t
    rw [← polygonLoop_halfTurn, Subsingleton.elim j 0]
    exact congrFun (congrArg polygonLoop (funext fun i => (vertices_turnedPoint i).symm)) t
  exact e ▸ hnear

end FurtherProofs.HaydenSundberg

end
