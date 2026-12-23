/-
The speed of the time for the clock of the last changes of a cube.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.BaseClock
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.Turned

/-!
# The speed of a clock

## Main result

* `FurtherProofs.SingularCube.SaddleCube.IsBaseClock.isSpeed`: there are metrics of the orbifold
  of all changes for which the clock of the last changes has the speed one.
-/

open Metric Set Manifold
open scoped Topology

namespace FurtherProofs.SingularCube

/-- **The clock of the last changes** has the speed one if the time has this speed. -/
theorem SaddleCube.IsBaseClock.isSpeed {N : ℕ} {X : SaddleCube N}
    {β : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ} (h : X.IsBaseClock β) :
    X.IsSpeed 4 fun p => (deriv (fun t => β (t, p.2)) p.1)⁻¹ := by
  have h1 (k : Fin N) (j : Fin 4) :
      eventTime k j.succ + 10 ≤ innerLevel (1 : Fin N → Fin 6) k :=
    eventTime_add_ten_le (Fin.le_def.2 (by simp))
  refine ⟨ContMDiff.inv₀ (FarTopology.InstantonClosed.contMDiff_timeDeriv
      (F := fun t y => β (t, y)) h.contMDiff) fun p => (h.deriv_pos p).ne',
    fun p => inv_pos.2 (h.deriv_pos p), fun {k j p} hp ht => inv_eq_one.2 ?_,
    fun {k j p} hp ht => inv_eq_one.2 (h.deriv_eq_one k (image_mono ball_subset_closedBall hp)
      (by linarith [(abs_lt.1 ht).2, h1 k j]))⟩
  replace hp := image_mono (closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 3 / 2)) hp
  induction j using Fin.cases with
  | zero =>
    have h2 : (fun t => β (t, p.2)) =ᶠ[𝓝 p.1] fun t => t - eventTime k (0 : Fin 5) :=
      (by fun_prop : Continuous fun t : ℝ => (t, p.2)).continuousAt.eventually
        (h.eventually_eq k hp ht)
    rw [h2.deriv_eq]
    simp
  | succ j => exact h.deriv_eq_one k hp (by linarith [ht.2, h1 k j])

end FurtherProofs.SingularCube
