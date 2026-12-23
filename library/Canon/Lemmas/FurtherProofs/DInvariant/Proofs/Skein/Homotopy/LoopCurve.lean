import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# The periodic curve of a loop

A loop `κ : C(Circle, M)` traces the closed curve `s ↦ κ (exp (2πis))` of period one. Core systems
(`FurtherProofs.DInvariant.Skein.Fibred.IsCoreSystem`) are systems of such curves, and the core
curves of a framed link (`FurtherProofs.DInvariant.Skein.FramedLink.HasCores`) are loops; this
file passes between the two.

* `Skein.Homotopy.loopCurve κ`: the curve `s ↦ κ (exp (2πis))`.
-/

open scoped Manifold

noncomputable section

namespace FurtherProofs.DInvariant.Skein.Homotopy

variable {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The closed curve of period one traced by the loop `κ`: the curve `s ↦ κ (exp (2πis))`. -/
def loopCurve (κ : C(Circle, M)) (s : ℝ) : M :=
  κ (Circle.exp (2 * Real.pi * s))

omit [ChartedSpace H M] in
/-- The curve of a loop has period one. -/
theorem loopCurve_add_one (κ : C(Circle, M)) (s : ℝ) : loopCurve κ (s + 1) = loopCurve κ s := by
  unfold loopCurve
  rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]

end FurtherProofs.DInvariant.Skein.Homotopy
