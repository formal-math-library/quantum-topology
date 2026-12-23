/-
Propagators of a path on the unit interval for all times.
-/
import Canon.Lemmas.LatticeDynamics.Propagator
import Canon.Lemmas.Quantum.Lattice.Propagator

/-!
# Propagators for all times

A continuous path of self-adjoint elements on `[0, 1]` is extended by its end values to a bounded
continuous path on the line, so it has a cocycle of unitary propagators.

* `FurtherTheorems.SpectralFlow.exists_isPropagator_extend`: the propagators.
-/

open Set LatticeDynamics Quantum.Lattice Quantum.SpectralFlow

namespace FurtherTheorems.SpectralFlow

/-- **Propagators for all times.** A continuous self-adjoint path on `[0, 1]`, extended by its end
values, has a cocycle of unitary propagators, which on `[0, 1]` are those of the path. -/
theorem exists_isPropagator_extend {A : Type*} [CStarAlgebra A] {D : ℝ → A}
    (hD : ContinuousOn D (Icc 0 1)) (hsa : ∀ t ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (D t)) :
    ∃ U : ℝ → ℝ → A, (∀ s, U s s = 1) ∧ (∀ s t, U s t ∈ unitary A) ∧
      (∀ s t, HasDerivAt (U s) (generatorField (fun r => D (clamp r)) t (U s t)) t) ∧
      (∀ r s t, U r t * U s r = U s t) ∧ (Continuous fun p : ℝ × ℝ => U p.1 p.2) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, IsPropagator D s (U s)) ∧
      ∀ s U', IsPropagator D s U' → EqOn U' (U s) (Icc 0 1) := by
  have hc : Continuous fun r => D (clamp r) := hD.comp_continuous continuous_clamp clamp_mem
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hD
  obtain ⟨U, hU1, hUu, hU, hUm, hUc⟩ := exists_propagator hc (fun r => hsa _ (clamp_mem r))
    (C := K.toNNReal) fun r => (hK _ (clamp_mem r)).trans (le_max_left _ _)
  have hprop : ∀ s ∈ Icc (0 : ℝ) 1, IsPropagator D s (U s) := fun s hs =>
    ⟨hs, fun t _ => hUu s t, hU1 s, fun t ht => (hU s t).hasDerivWithinAt.congr_deriv (by
      rw [neg_I_smul_mul_eq_generatorField, generatorField, generatorField, clamp_of_mem ht])⟩
  exact ⟨U, hU1, hUu, hU, hUm, hUc, hprop, fun s U' hU' => hU'.eqOn (hprop s hU'.mem_Icc)⟩

end FurtherTheorems.SpectralFlow
