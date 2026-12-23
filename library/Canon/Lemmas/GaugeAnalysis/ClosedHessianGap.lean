/-
A gap beside zero in the spectrum of the Hessian at one connection.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.HessianEnd
import Canon.Lemmas.SpectralFlow.RegularHomotopy

/-!
# The gap beside zero at a connection

On a closed manifold the Hessian at a connection is solvable, so its non-zero eigenvalues on
smooth pairs keep away from zero.

* `GaugeAnalysis.InstantonClosed.exists_pos_lt_abs_eigenvalue`: the gap.
-/

open Filter Topology Set InstantonFloer.Closed FarTopology.InstantonClosed
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace GaugeAnalysis.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- **The non-zero eigenvalues at a connection keep away from zero.** -/
theorem exists_pos_lt_abs_eigenvalue (P : PerturbationFamily e) (π : P.Element) {A : Form M}
    (hA : IsConnection A) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ μ : ℝ, μ ≠ 0 →
      (∃ u, IsSmoothPair u ∧ u ≠ 0 ∧ hessian P π A u = μ • u) → δ < |μ| := by
  obtain ⟨δ, hδ, hpos⟩ := ((solvableOperator_hessianEnd P π hA).toRegularOperator
    |>.eventually_forall_eigenspace_eq_bot.and self_mem_nhdsWithin).exists
  refine ⟨δ, hpos, fun μ hμ ⟨u, hu, hne, heq⟩ => not_le.1 fun hle => hne ?_⟩
  have hv : ofPair e u hu ∈ SpectralFlow.eigenspace ((hessianEnd P π hA).toPMap ⊤) μ := by
    rw [SpectralFlow.mem_eigenspace_toPMap_iff]
    refine toPair_injective ?_
    rw [toPair_hessianEnd, map_smul, toPair_ofPair, heq]
  rw [hδ μ ⟨(abs_le.1 hle).1, (abs_le.1 hle).2⟩ hμ, Submodule.mem_bot] at hv
  rw [← toPair_ofPair u hu, hv, map_zero]

end GaugeAnalysis.InstantonClosed
