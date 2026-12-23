/-
One code for S_M blown down along D and the position of L_M.
-/
import Canon.Lemmas.Kirby.ExoticTrace.BoundaryMoves.Chain.Basic
import Canon.Lemmas.Kirby.ExoticTrace.Proofs.BoundaryMoves.Chain.PairMJoinDrawings
import Canon.Lemmas.Kirby.ExoticTrace.Proofs.BoundaryMoves.StateMoves

/-!
# One code for `S_M` blown down along `D` and the position of `L_M`

## Main definitions and results

* `Kirby.ExoticTrace.Chain.movesRelated_pairMJoin`: related states.
* `Kirby.ExoticTrace.Chain.sq_linkingNumber_pairMAtK`:
  linking numbers squared.
-/

open Kirby.DualHandles Knot Knot.PolygonChain PolyLink
open scoped Manifold

namespace Kirby.ExoticTrace.Chain

set_option maxRecDepth 100000 in
/-- **One code for `S_M` blown down along `D` and the position of `L_M`**:
framings matched through its passages give related states. -/
theorem movesRelated_pairMJoin {f f' : Fin 2 → ℤ} (hf : f = ![f' 0, f' 1]) :
    MovesRelated tripleMAtDTurned f pairMAtK f' :=
  MovesRelated.of_runs_draws draws_pairMJoinLeft draws_pairMJoinRight
    (Equiv.refl _) ![true, false]
    (by decide +kernel) (by decide +kernel) (c := 1000) (by decide) rfl embedded_tripleMAtD_turned
    pairMJoinLeft_run (fun i => isRotated_ofFn_getD (by revert i; decide +kernel) _)
    (c' := 1000) (by decide) rfl embedded_pairMAtK pairMJoinRight_run
    (fun i => isRotated_ofFn_getD (by revert i; decide +kernel) _)
    (fun j => by subst hf; fin_cases j <;> rfl)

set_option maxRecDepth 100000 in
/-- The squares of the linking numbers with the circle in `pairMAtK`. -/
theorem sq_linkingNumber_pairMAtK {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2}
    (hL : IsRoundedBy (realLink (stateLists 2 pairMAtK)) L) (i : Fin 1) :
    L.linkingNumber i.succ 0 ^ 2 = ![1] i := by
  rw [linkingNumber_eq_sum_of_run_draws (by decide) (n := 2) (S := pairMAtK) rfl
    embedded_pairMAtK pairMJoinRight_run draws_pairMJoinRight
    (fun i => ofFn_getD (by revert i; decide +kernel) _) hL (Fin.succ_ne_zero i)]
  revert i
  decide +kernel

end Kirby.ExoticTrace.Chain
