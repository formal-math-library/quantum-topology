/-
A bundle on the circle times the sphere that has no lift to SU(2).
-/
import Canon.Lemmas.GaugeAnalysis.Marking.CurveComplement
import Canon.Lemmas.GaugeAnalysis.SphereMarking
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.SmallerLift

/-!
# A bundle without lift

The second Stiefel-Whitney class is the obstruction to a lift of a bundle to `SU(2)`.  The bundle of
odd degree on the circle times the sphere has a lift off a circle over a pole, with monodromy `-1`
around it.  A lift over the whole would agree with this one near the circle, where the complement of
the circle lies in a simply connected set.  So there is none.

## Main results

* `GaugeAnalysis.SphereMarking.isEmpty_spinLift_lineBundle`: the bundle of odd degree has no lift.
-/

open scoped Manifold ContDiff Topology
open Set InstantonWeb FarTopology.Excision GaugeAnalysis.Marking FurtherProofs.InstantonKnot

noncomputable section

namespace GaugeAnalysis.SphereMarking

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ finrank_real_complex_fact'

/-- **A bundle without lift.**  The bundle of odd degree on the circle times the sphere has no lift
to `SU(2)`. -/
theorem isEmpty_spinLift_lineBundle :
    IsEmpty (SpinLift lineBundle (univ : Set SphereCircle.Y)) := by
  refine ⟨fun L => ?_⟩
  let N : Set SphereCircle.Y := {y | ((SphereCircle.parts y).1 : ℂ) ≠ -1}
  have hN : IsOpen N := isOpen_ne_fun
    (continuous_subtype_val.comp (continuous_fst.comp SphereCircle.continuous_parts))
    continuous_const
  let φ := SphereCircle.stdChart SphereCircle.upper
  have hφ : φ.source = N \ SphereCircle.curve := by
    ext y
    rw [SphereCircle.mem_stdChart_source, SphereCircle.upper, SphereCircle.parts_point]
    rfl
  obtain ⟨h1, h2⟩ := simplyConnected_chart_preimage φ (starConvex_univ 0) univ_nonempty
    isOpen_univ (SphereCircle.stdChart_target _).superset
  have e : φ.symm '' univ = N \ SphereCircle.curve := by
    rw [← hφ, ← SphereCircle.stdChart_target SphereCircle.upper]
    exact φ.symm_image_target_eq_source
  rw [e] at h1 h2
  obtain ⟨u, hu⟩ := exists_isComparison_of_simplyConnected rootLift
    (restrictLift L hN (subset_univ N)) (hφ ▸ φ.open_source)
    (fun y hy => ⟨mem_univ y, fun h => h.elim False.elim hy.2⟩) sdiff_subset
  have hl : SphereCircle.parts SphereCircle.lower = (1, -SphereCircle.north) :=
    SphereCircle.parts_point _
  exact (isMarking_rootLift.2 SphereCircle.lower ⟨⟨congrArg Prod.snd hl, mem_univ _⟩, id⟩).2 N hN
    (by norm_num [N, hl]) (fun y _ => ⟨mem_univ y, id⟩) _ (isCompatible_one_iff.2 ⟨u, hu⟩)

end GaugeAnalysis.SphereMarking

end
