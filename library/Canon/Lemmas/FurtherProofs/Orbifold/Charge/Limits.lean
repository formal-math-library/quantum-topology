/-
Transforms of connections over an orbifold by gauge transformations which agree near a point.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Transform

/-!
# Transforms of connections near a point

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.gaugeTransform_congr`: the transform of a connection at
  a point depends on the gauge transformation near the point.
-/

open scoped Quaternion Topology
open Filter

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
  {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {v w : M → ℍ[ℝ]} {x : M}

/-- The transform of a connection at a point depends on the gauge transformation near the point. -/
theorem gaugeTransform_congr (h : v =ᶠ[𝓝 x] w) :
    F.gaugeTransform v A x = F.gaugeTransform w A x := by
  ext i : 1
  rw [gaugeTransform_apply, gaugeTransform_apply, h.self_of_nhds,
    MetricBundle.deriv_congr_of_eventuallyEq h]

end FurtherProofs.Orbifold.QuaternionBundle
