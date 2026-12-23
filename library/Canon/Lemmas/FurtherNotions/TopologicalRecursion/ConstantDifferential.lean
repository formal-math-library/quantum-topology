/-
The topological recursion for a constant differential.
-/
import Canon.Lemmas.FurtherNotions.TopologicalRecursion.Infinity
import Canon.Lemmas.TopologicalRecursion.Existence

/-!
# The topological recursion for a constant differential

## Main results

* `FurtherNotions.TopologicalRecursion.exists_invariants_const`: invariants for a constant `dx`.
-/

noncomputable section

namespace FurtherNotions.TopologicalRecursion

open _root_.TopologicalRecursion

/-- A constant differential `dx` has no ramification points, and there are invariants with any
`dy`. -/
theorem exists_invariants_const {c : ℂ} (hc : c ≠ 0) (dy : ℂ → ℂ) (σ : ℂ → ℂ → ℂ) :
    ∃ ω, IsGenusZeroInvariants (fun _ => c) dy ∅ σ ω := by
  refine ⟨_, isGenusZeroInvariants_pointInvariant (by simp) (by simp) (by simp)
    (fun a => iff_of_false (Finset.notMem_empty a) fun h => hc h.2) (by simp)
    (not_tendsto_cobounded_zero (1 + ‖c‖⁻¹) fun s hs => ?_)⟩
  have h0 := norm_pos_iff.2 hc
  have h1 : ‖c‖⁻¹ * ‖c‖ = 1 := inv_mul_cancel₀ h0.ne'
  have h2 : 0 < ‖c‖⁻¹ := inv_pos.2 h0
  rw [norm_mul, norm_pow]
  nlinarith

end FurtherNotions.TopologicalRecursion
