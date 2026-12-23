/-
One code for the two positions of S_M.
-/
import Canon.Lemmas.Kirby.ExoticTrace.BoundaryMoves.Chain.Basic
import Canon.Lemmas.Kirby.ExoticTrace.Proofs.BoundaryMoves.Chain.TripleMJoinDrawings
import Canon.Lemmas.Kirby.ExoticTrace.Proofs.BoundaryMoves.StateMoves

/-!
# One code for the two positions of `S_M`

## Main definitions and results

* `Kirby.ExoticTrace.Chain.movesRelated_tripleMJoin`: related states.
* `Kirby.ExoticTrace.Chain.sq_linkingNumber_tripleMAtD`:
  linking numbers squared.
* `Kirby.ExoticTrace.Chain.sq_linkingNumber_tripleMAtC`:
  linking numbers squared.
-/

open Kirby.DualHandles Knot Knot.PolygonChain PolyLink
open scoped Manifold

namespace Kirby.ExoticTrace.Chain

set_option maxRecDepth 100000 in
/-- **One code for the two positions of `S_M`**:
framings matched through its passages give related states. -/
theorem movesRelated_tripleMJoin {f f' : Fin 3 → ℤ} (hf : f = ![f' 2, f' 1, f' 0]) :
    MovesRelated tripleMAtD f tripleMAtC f' :=
  MovesRelated.of_runs_draws draws_tripleMJoinLeft draws_tripleMJoinRight
    (Equiv.swap 0 2) ![false, true, false]
    (by decide +kernel) (by decide +kernel) (c := 1000) (by decide) rfl embedded_tripleMAtD
    tripleMJoinLeft_run (fun i => isRotated_ofFn_getD (by revert i; decide +kernel) _)
    (c' := 1000) (by decide) rfl embedded_tripleMAtC tripleMJoinRight_run
    (fun i => isRotated_ofFn_getD (by revert i; decide +kernel) _)
    (fun j => by subst hf; fin_cases j <;> rfl)

set_option maxRecDepth 100000 in
/-- The squares of the linking numbers with the circle in `tripleMAtD`. -/
theorem sq_linkingNumber_tripleMAtD {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 3}
    (hL : IsRoundedBy (realLink (stateLists 3 tripleMAtD)) L) (i : Fin 2) :
    L.linkingNumber i.succ 0 ^ 2 = ![1, 1] i := by
  rw [linkingNumber_eq_sum_of_run_draws (by decide) (n := 3) (S := tripleMAtD) rfl
    embedded_tripleMAtD tripleMJoinLeft_run draws_tripleMJoinLeft
    (fun i => ofFn_getD (by revert i; decide +kernel) _) hL (Fin.succ_ne_zero i)]
  revert i
  decide +kernel

set_option maxRecDepth 100000 in
/-- The squares of the linking numbers with the circle in `tripleMAtC`. -/
theorem sq_linkingNumber_tripleMAtC {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 3}
    (hL : IsRoundedBy (realLink (stateLists 3 tripleMAtC)) L) (i : Fin 2) :
    L.linkingNumber i.succ 0 ^ 2 = ![0, 1] i := by
  rw [linkingNumber_eq_sum_of_run_draws (by decide) (n := 3) (S := tripleMAtC) rfl
    embedded_tripleMAtC tripleMJoinRight_run draws_tripleMJoinRight
    (fun i => ofFn_getD (by revert i; decide +kernel) _) hL (Fin.succ_ne_zero i)]
  revert i
  decide +kernel

end Kirby.ExoticTrace.Chain
