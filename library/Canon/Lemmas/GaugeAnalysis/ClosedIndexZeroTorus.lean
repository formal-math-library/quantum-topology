/-
A trajectory which is no solution of index zero of constant interpolating data.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.ConstantData
import Canon.Lemmas.GaugeAnalysis.TorusTrajectory.Trajectory

/-!
# Trajectories of index one are no solutions of index zero

For constant interpolating data the linearised operator is that of the perturbation, so a path of
index one has a decaying kernel and is counted by the differential, not by the continuation map.
On the perturbed flat torus there is such a trajectory between two representatives.

* `GaugeAnalysis.ClosedIndex.not_mem_indexZeroSolutions_of_hasIndexOne`: the general fact.
* `GaugeAnalysis.ClosedIndex.exists_trajectory_not_indexZero`: the trajectory on the torus.
-/

open scoped Manifold ContDiff Quaternion
open Set
open InstantonFloer.Closed FarTopology.InstantonClosed

noncomputable section

namespace GaugeAnalysis.ClosedIndex

/-- A path of index one is no solution of index zero of constant data. -/
theorem not_mem_indexZeroSolutions_of_hasIndexOne {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
    [BorelSpace M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
    {e : OrientedFrame o} {P : PerturbationFamily e} {π : P.Element} {H : Homotopy P π P π}
    (hf : ∀ t, H.frame t = e) (hc : ∀ t, H.coeff t = 0) {A : ℝ → Form M}
    (h : HasIndexOne P π A) (d d' : OrientationData P π)
    (a b : IrreducibleCriticalClass P π) :
    A ∉ Prod.fst '' H.indexZeroSolutions d d' a b := by
  obtain ⟨m, v, z, hli, hv, -⟩ := h
  rintro ⟨⟨A', g⟩, ⟨-, -, hker⟩, rfl⟩
  exact hli.ne_zero 0 (hker _ (hv 0).1
    (by rw [linearizedOperator_constantData hf hc]; exact (hv 0).2))

/-- **On the flat torus a trajectory between two representatives is no solution of index zero**
of any constant data. -/
theorem exists_trajectory_not_indexZero :
    ∃ (P : PerturbationSpace torusModel) (π : P.toPerturbationFamily.Element)
      (d : OrientationData P.toPerturbationFamily π)
      (a b : IrreducibleCriticalClass P.toPerturbationFamily π)
      (A : ℝ → Form (Manifold.FlatTorus 3)),
      IsFlowLine P.toPerturbationFamily π (d.rep a) (d.rep b) A ∧
      ∀ H : Homotopy P.toPerturbationFamily π P.toPerturbationFamily π,
        (∀ t, H.frame t = torusModel) → (∀ t, H.coeff t = 0) →
          A ∉ Prod.fst '' H.indexZeroSolutions d d a b := by
  obtain ⟨P, π, d, -, a, b, A, -, -, -, -, hflow, hind, -⟩ :=
    TorusTrajectory.exists_trajectoryOrbits_moved_end
  exact ⟨P, π, d, a, b, A, hflow, fun H hf hc =>
    not_mem_indexZeroSolutions_of_hasIndexOne hf hc hind d d a b⟩

end GaugeAnalysis.ClosedIndex

end
