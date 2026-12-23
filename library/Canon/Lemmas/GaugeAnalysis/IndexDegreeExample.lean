/-
The differential and the graded homology of the Poincaré sphere.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.ConstantData
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.DegreeLowering
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.IndexOne
import Canon.Lemmas.GaugeAnalysis.DegreeExample
import Canon.Lemmas.FurtherNotions.InstantonFloer.TrajectoryOrbits

/-!
# The differential over the Poincaré sphere

At irreducible non-degenerate ends the index of a trajectory is minus the spectral flow, so a
trajectory of index one joins degrees that differ by one.  None of them runs from a class to
itself, although the constant path does, the differential lowers the degree, and the homology is
the product of its parts in the eight degrees.

## Main results

* `GaugeAnalysis.InstantonClosed.trajectoryOrbits_self_eq_empty`: no point from a class to itself.
* `GaugeAnalysis.InstantonClosed.exists_binaryIcosahedral_graded_complex`: the example.
-/

open scoped Manifold ContDiff Quaternion
open InstantonFloer.Closed FarTopology.InstantonClosed FarTopology.InstantonClosed.Cylinder
open FurtherNotions.InstantonFloer (mem_trajectoryOrbits_iff)

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis.InstantonClosed

open Manifold3 (SphereQuotient)

attribute [local instance]
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} [Finite (IrreducibleCriticalClass P π)]
  (hnd : ∀ A ∈ criticalSet P π, IsIrreducible e A → IsNondegenerate P π A)

include hnd

/-- **The differential lowers the degree by one**, where finitely many generators are all
non-degenerate. -/
theorem map_differential_degreePart_le_of_finite (d : OrientationData P π) (j : ZMod 8) :
    (degreePart d (j + 1)).map (differential d) ≤ degreePart d j := by
  obtain ⟨δ, hδ⟩ := FarTopology.InstantonClosed.exists_isShift P π hnd
  exact map_differential_degreePart_le_of_grades d (exists_hasDegree P π)
    (fun _ hα hαi _ hβ hβi _ hA hone _ _ hi hj =>
      grade_eq_add_one_of_hasIndexOne P π ⟨hα, hαi⟩ ⟨hβ, hβi⟩ hA hone hδ hi hj) j

/-- **No trajectory of index one runs from a class to itself**: one is not zero modulo eight. -/
theorem trajectoryOrbits_self_eq_empty (d : OrientationData P π)
    (a : IrreducibleCriticalClass P π) : trajectoryOrbits d a a = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro O hO
  obtain ⟨⟨A, g⟩, ⟨hg, hA, hone⟩, -⟩ := mem_trajectoryOrbits_iff.1 hO
  obtain ⟨δ, hδ⟩ := FarTopology.InstantonClosed.exists_isShift P π hnd
  obtain ⟨j, hj⟩ := exists_hasDegree P π a
  obtain ⟨B, hB, hBa⟩ := (d.representative a).2
  obtain ⟨B', hB', hB'a⟩ := exists_point_gaugeTransform P π d a hg
  have h := grade_eq_add_one_of_hasIndexOne P π ⟨B.2.1, B.2.2⟩ ⟨B'.2.1, B'.2.2⟩
    (A := A) (by rw [hB, hB']; exact hA) hone hδ
    (isGrade_degree P π hj B hBa) (isGrade_degree P π hj B' hB'a)
  exact absurd (left_eq_add.1 h) (by decide)

/-- So the coefficient of a generator in its own boundary vanishes. -/
theorem count_self_eq_zero (d : OrientationData P π) (a : IrreducibleCriticalClass P π) :
    count d a a = 0 := by
  simp [count, signedSum, trajectoryOrbits_self_eq_empty hnd d a]

/-- **The homology is the product of its parts in the eight degrees.** -/
theorem nonempty_homology_equiv_pi_of_finite (d : OrientationData P π) :
    Nonempty (homology d ≃+ ((j : ZMod 8) → gradedHomology d j)) :=
  nonempty_homology_equiv_pi d (exists_hasDegree P π)
    (map_differential_degreePart_le_of_finite hnd d)

omit hnd

/-- **The graded complex of the Poincaré sphere**: orientation data with a generator exist, the
differential lowers the degree by one, the homology is the product of the eight groups, and no
trajectory of index one runs from a generator to itself, although the constant path does. -/
theorem exists_binaryIcosahedral_graded_complex
    [MeasurableSpace (SphereQuotient Quaternion.binaryIcosahedral)]
    [BorelSpace (SphereQuotient Quaternion.binaryIcosahedral)] :
    ∃ e : OrientedFrame (SphereQuotient.orientation Quaternion.binaryIcosahedral),
      ∀ π : (loopFreeFamily e).Element,
        ∃ d : OrientationData (loopFreeFamily e) π,
          (∀ j, (degreePart d (j + 1)).map (differential d) ≤ degreePart d j) ∧
          Nonempty (homology d ≃+ ((j : ZMod 8) → gradedHomology d j)) ∧
          ∃ a, IsFlowLine (loopFreeFamily e) π (d.rep a) (d.rep a) (fun _ => d.rep a) ∧
            trajectoryOrbits d a a = ∅ ∧ count d a a = 0 := by
  obtain ⟨-, e, he⟩ := GaugeAnalysis.exists_binaryIcosahedral_example
  refine ⟨e, fun π => ?_⟩
  obtain ⟨x₀⟩ : Nonempty (SphereQuotient Quaternion.binaryIcosahedral) := inferInstance
  have := SphereQuotient.finite_fundamentalGroup Quaternion.binaryIcosahedral x₀
  have : Finite (IrreducibleCriticalClass (loopFreeFamily e) π) :=
    finite_irreducibleCriticalClass_of_flat x₀ fun A hA => by
      rw [criticalSet_loopFreeFamily, criticalSet_zero_eq_flat] at hA
      exact hA.2
  have hnd := fun A hA (_ : IsIrreducible e A) => (he π).2.1 A hA
  obtain ⟨d⟩ := nonempty_orientationData_of_nondegenerate (P := loopFreeFamily e) (π := π) hnd
  obtain ⟨a⟩ := (he π).2.2
  obtain ⟨B, hB, -⟩ := (d.representative a).2
  exact ⟨d, map_differential_degreePart_le_of_finite hnd d,
    nonempty_homology_equiv_pi_of_finite hnd d, a,
    FarTopology.InstantonClosed.isFlowLine_const (loopFreeFamily e) π (by
      rw [show d.rep a = B.1 from hB.symm]; exact B.2.1),
    trajectoryOrbits_self_eq_empty hnd d a, count_self_eq_zero hnd d a⟩

end GaugeAnalysis.InstantonClosed

end
