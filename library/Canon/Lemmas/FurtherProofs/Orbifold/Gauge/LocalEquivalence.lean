/-
Gauge transforms at a point of an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Transform

/-!
# Gauge transforms at a point

The transform of a connection at a point depends on the connection at this point only.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.gaugeTransform_apply_congr`
-/

open scoped Quaternion

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {F : QuaternionBundle T}
  {A B : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- The transform of a connection at a point depends on the connection at this point only. -/
theorem gaugeTransform_apply_congr {x : X} (u : X → ℍ[ℝ]) (h : A x = B x) :
    F.gaugeTransform u A x = F.gaugeTransform u B x := by
  simp only [gaugeTransform, h]

end FurtherProofs.Orbifold.QuaternionBundle
