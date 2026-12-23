/-
Grades of flat connections on the quotients of the three-sphere.
-/
import Canon.Lemmas.FurtherNotions.PoincareParity.Ends

/-!
# Grades of flat connections

On a quotient of the three-sphere by a finite group of unit quaternions, with the quaternion frame
and without a perturbation, all flat connections have the grade zero or four.

## Main results

* `FurtherNotions.PoincareParity.eq_zero_or_eq_four_of_isGrade`: the grades.
-/

open Set Module Topology InstantonFloer.Closed FarTopology.InstantonClosed GaugeAnalysis Manifold3
  GaugeAnalysis.SphereGrade FurtherNotions.InstantonFloer FurtherNotions.InstantonFlow
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FurtherNotions.PoincareParity

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

variable {G : Subgroup (Metric.sphere (0 : ℍ[ℝ]) 1)} [Finite G]
  {e : OrientedFrame (SphereQuotient.orientation G)}
  [MeasurableSpace (SphereQuotient G)] [BorelSpace (SphereQuotient G)]

/-- **Grades are zero or four** on a quotient of the three-sphere by a finite group, with the
quaternion frame and without a perturbation. -/
theorem eq_zero_or_eq_four_of_isGrade
    (he : ∀ a x, mfderiv (𝓡 3) (𝓡 3) (sphereCover G) x (sphereModel.toFun a x) =
      e.toFun a (sphereCover G x))
    {π : (loopFreeFamily e).Element} {A : Form (SphereQuotient G)}
    (hA : A ∈ criticalSet (loopFreeFamily e) π) {i : ZMod 8}
    (h : IsGrade (loopFreeFamily e) π A i) : i = 0 ∨ i = 4 := by
  have h0 := zero_mem_criticalSet_zero (loopFreeFamily e)
  rw [criticalSet_loopFreeFamily] at hA
  rw [criticalSet_zero_eq_flat] at hA h0
  have hB := isPath_segment (M := SphereQuotient G) isConnection_trivial hA.1
  obtain ⟨n, hn⟩ := exists_eventually_isSpectralFlow (loopFreeFamily e) π hB
  obtain ⟨δ, hflow, hδ⟩ := (hn.and (Ioo_mem_nhdsGT zero_lt_one)).exists
  obtain ⟨m, rfl⟩ := four_dvd_of_isSpectralFlow_quotient he π hB (fun u hu C hC v hv hv' => by
    rcases hC with rfl | rfl
    · exact eq_zero_of_flat he h0.1 h0.2 hu hδ hv hv'
    · exact eq_zero_of_flat he hA.1 hA.2 hu hδ hv hv') hflow
  rw [(isGrade_iff_eq_of_eventually (loopFreeFamily e) π hB hn i).1 h]
  push_cast
  generalize (m : ZMod 8) = k
  revert k
  decide

end FurtherNotions.PoincareParity
