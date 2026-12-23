/-
Spectral curves of genus zero without ramification points.
-/
import Canon.Lemmas.FurtherNotions.TopologicalRecursion.Infinity
import Canon.Lemmas.TopologicalRecursion.Existence
import Canon.FurtherNotions.TopologicalRecursion.GenusZeroCurve

/-!
# Spectral curves without ramification points

## Main results

* `FurtherNotions.TopologicalRecursion.GenusZeroCurve.exists_linear`: the curve `X = c s`, with any
  second function.
-/

noncomputable section

namespace FurtherNotions.TopologicalRecursion

open Filter _root_.TopologicalRecursion
open scoped Topology

/-- The curve `X = c s`, with any second function, has no ramification points. -/
theorem GenusZeroCurve.exists_linear {c : ℂ} (hc : c ≠ 0) {Y : ℂ → ℂ} (hY : IsMeromorphic Y) :
    ∃ S : GenusZeroCurve, S.X = (fun s => c * s) ∧ S.Y = Y ∧ S.ramification = ∅ := by
  have h : logDeriv (fun s : ℂ => c * s) = fun s => s⁻¹ := funext fun s => by
    rw [logDeriv_const_mul s c hc, logDeriv_apply, deriv_id'', one_div]
  refine ⟨⟨_, Y, _, _, ∅, 0, _, meromorphicOn_charts (fun a => by fun_prop) (by fun_prop), hY, rfl,
    rfl, isGenusZeroInvariants_pointInvariant (by simp) (by simp) (by simp) (fun a => ?_) (by simp)
    ?_⟩, rfl, rfl, rfl⟩ <;> rw [h]
  · refine iff_of_false (Finset.notMem_empty a) fun ⟨h1, h2⟩ => ?_
    rw [inv_eq_zero.1 h2] at h1
    exact h1.continuousAt.continuousWithinAt.not_tendsto (Metric.disjoint_nhds_cobounded _)
      tendsto_inv₀_nhdsNE_zero
  · refine not_tendsto_cobounded_zero 1 fun s hs => hs.trans_eq ?_
    rcases eq_or_ne s 0 with rfl | h0
    · simp
    · rw [sq, mul_inv_cancel_right₀ h0]

end FurtherNotions.TopologicalRecursion
