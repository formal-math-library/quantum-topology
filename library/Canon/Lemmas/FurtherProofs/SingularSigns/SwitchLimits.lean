/-
The operators which orient a connection have limits early and late.
-/
import Canon.Lemmas.FurtherProofs.SingularSigns.SwitchedLines

/-!
# The limits of the switched operators

## Main results

* `FurtherProofs.Orbifold.SliceDatum.tendsto_switch`: the operator which orients a connection is
  complex linear early, and the Hessian late.
-/

open scoped Manifold ContDiff NNReal Quaternion RealInnerProductSpace BoundedContinuousFunction
  Topology
open Set SingularInstanton MeasureTheory UniformSpace Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

set_option maxSynthPendingDepth 3

variable {N : SliceDatum (𝓡 3)} {v : N.UnitForm}

/-- The limits of a path from one vector to another. -/
private theorem tendsto_smoothTransition {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (x y : M) :
    Tendsto (fun t : ℝ => (1 - Real.smoothTransition (-t)) • x + Real.smoothTransition (-t) • y)
        atBot (𝓝 y) ∧
      Tendsto (fun t : ℝ => (1 - Real.smoothTransition (-t)) • x + Real.smoothTransition (-t) • y)
        atTop (𝓝 x) := by
  refine ⟨tendsto_const_nhds.congr' ?_, tendsto_const_nhds.congr' ?_⟩
  · filter_upwards [eventually_le_atBot (-1)] with t ht
    simp [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ -t)]
  · filter_upwards [eventually_ge_atTop 0] with t ht
    simp [Real.smoothTransition.zero_of_nonpos (by linarith : -t ≤ 0)]

namespace SliceDatum

/-- The operator which orients a connection is complex linear early, and the Hessian late. -/
theorem tendsto_switch (v : N.UnitForm) (β : N.ZeroTerm) :
    Tendsto (v.switch β) atBot (𝓝 (v.complexPart β)) ∧ Tendsto (v.switch β) atTop (𝓝 β) :=
  tendsto_smoothTransition β (v.complexPart β)

end SliceDatum

end FurtherProofs.Orbifold
