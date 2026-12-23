/-
The monopole on the circle times the sphere has automorphisms other than the identity.
-/
import Canon.Lemmas.GaugeAnalysis.WebProductSphere.Monopole

/-!
# A marking that is not strong

The monopole of `GaugeAnalysis.WebProductSphere` is reducible: the turns about its axis are
automorphisms, and they lift to determinant one.  So the marking of the circle times the sphere by
a circle is not strong.

## Main results

* `GaugeAnalysis.StrongMarking.isIso_monopole`: the half turn is an automorphism of the monopole.
-/

noncomputable section

namespace GaugeAnalysis.StrongMarking

open scoped Manifold ContDiff
open Set InstantonWeb InstantonWeb.FlatModel GaugeAnalysis.WebProductSphere
open GaugeAnalysis.WebsProbes (turnLift liftsRotation_rotation)

attribute [local instance] fact_plane fact_space

/-- The half turn about the axis of the monopole is an automorphism of it. -/
theorem isIso_monopole : monopole.IsIso monopole fun _ _ => rotation Real.pi := by
  refine ⟨⟨fun i => contDiffOn_const, fun i x _ => isRotation_rotation _,
    fun i j x y _ _ _ => ?_⟩, fun i x _ μ => ?_, fun _ _ _ _ => turnLift Real.pi,
    fun p hp q hq x _ y _ _ _ => ?_, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_,
    fun _ _ _ _ _ _ _ => continuousOn_const⟩
  · show rotation _ * rotation _ = rotation _ * rotation _
    rw [← rotation_add, ← rotation_add, add_comm]
  · have h := generator_rotation Real.pi
    simp [monopole, monopoleForm, pderiv, smul_mul_end3, mul_smul_end3, h]
  · have hp' : p.1.2 = true := hp.1
    have hq' : q.1.2 = true := hq.1
    show LiftsRotation _ (rotation ((winding q.1.2 - winding p.1.2) * _) * rotation _)
    rw [hp', hq', sub_self, zero_mul, ← rotation_add, zero_add]
    exact liftsRotation_rotation _
  · show turnLift Real.pi * 1 = 1 * turnLift Real.pi
    rw [one_mul, mul_one]

/-- It is not the identity. -/
theorem rotation_pi_ne_one : rotation Real.pi ≠ 1 := fun h => by
  have := congrArg (fun T : End3 => T (EuclideanSpace.single 1 1) 1) h
  simp [rotation_eq, ofMatrix_apply] at this
  norm_num at this

end GaugeAnalysis.StrongMarking

end
