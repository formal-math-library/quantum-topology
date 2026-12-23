/-
Gauge equivalent connections have the same grade.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.FlowGauge
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.Grade
import Canon.Lemmas.InstantonFloer.Closed.DegreeInteger

/-!
# The grade of a gauge class

The flow along a path between gauge equivalent connections is eight times a degree, so these
connections have the same grade.  So every class of irreducible critical points has a degree, the
grade of its points.

## Main results

* `FarTopology.InstantonClosed.isGrade_gaugeTransform_iff`: gauge equivalent connections.
* `FarTopology.InstantonClosed.hasDegree_mk_iff`: the degree of a class is the grade of its points.
* `FarTopology.InstantonClosed.exists_hasDegree`: every class has a degree.
-/

open Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} (P : PerturbationFamily e)
  (π : P.Element)

/-- **Gauge equivalent connections have the same grade.** -/
theorem isGrade_gaugeTransform_iff {α : Form M} (hα : IsConnection α) {g : M → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup M) (i : ZMod 8) :
    IsGrade P π (gaugeTransform e g α) i ↔ IsGrade P π α i := by
  obtain ⟨k, hk⟩ := exists_int_gaugeDegree_eq e hg
  have key : ∀ j, IsGrade P π α j → IsGrade P π (gaugeTransform e g α) j := fun j hj => by
    have hL := isPath_segment hα (isConnection_gaugeTransform e hg hα)
    have h8 : (8 : ZMod 8) = 0 := rfl
    have h := isGrade_add hj hL (n := 8 * k) (Frequently.of_forall fun δ => by
      obtain ⟨s, hs, hs8⟩ := exists_isSpectralFlow_eq_gaugeDegree e P π δ hg hL
      rwa [show 8 * k = s by exact_mod_cast (hk ▸ hs8).symm])
    rwa [Int.cast_mul, Int.cast_ofNat, h8, zero_mul, add_zero] at h
  refine ⟨fun h => ?_, key i⟩
  obtain ⟨j, hj, -⟩ := existsUnique_isGrade P π hα
  rwa [(existsUnique_isGrade P π (isConnection_gaugeTransform e hg hα)).unique h (key j hj)]

/-- **The degree of a class is the grade of its points.** -/
theorem hasDegree_mk_iff (B : IrreducibleCriticalPoint P π) {i : ZMod 8} :
    HasDegree (IrreducibleCriticalClass.mk B) i ↔ IsGrade P π B.1 i := by
  have key : ∀ B' : IrreducibleCriticalPoint P π,
      IrreducibleCriticalClass.mk B' = IrreducibleCriticalClass.mk B → ∀ j,
        IsGrade P π B'.1 j ↔ IsGrade P π B.1 j := fun B' hB' j => by
    obtain ⟨g, hg, hg'⟩ := exists_gauge_of_mk_eq P π hB'.symm
    rw [hg']
    exact isGrade_gaugeTransform_iff P π B.2.1.1 hg j
  refine ⟨fun ⟨⟨B', hB', hi⟩, _⟩ => (key B' hB' i).1 hi, fun hi => ⟨⟨B, rfl, hi⟩,
    fun B' hB' j hj => (existsUnique_isGrade P π B.2.1.1).unique ((key B' hB' j).1 hj) hi⟩⟩

/-- **Every class has a degree.** -/
theorem exists_hasDegree (a : IrreducibleCriticalClass P π) : ∃ i, HasDegree a i := by
  obtain ⟨_, B, hB⟩ := a
  obtain ⟨i, hi, -⟩ := existsUnique_isGrade P π B.2.1.1
  obtain rfl := hB
  exact ⟨i, (hasDegree_mk_iff P π B).2 hi⟩

end FarTopology.InstantonClosed

end
