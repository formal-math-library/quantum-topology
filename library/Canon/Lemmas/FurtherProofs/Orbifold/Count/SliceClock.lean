/-
Connections of a three-orbifold near critical classes.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Breaks

/-!
# Connections near critical classes over orbifolds

## Main result

* `FurtherProofs.Orbifold.SliceDatum.IsNear.exists_gaugeTransform`: a connection near a critical
  class has a transform near each connection of the class.
-/

open scoped Manifold Quaternion

namespace FurtherProofs.Orbifold

/-- A connection near a critical class has a transform near each connection of the class. -/
theorem SliceDatum.IsNear.exists_gaugeTransform {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless] {N : SliceDatum J} {δ : ℝ}
    {A : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {s : N.CriticalClass} (h : N.IsNear δ A s) {B}
    (hB : (⟦B⟧ : N.CriticalClass) = s) :
    ∃ u ∈ N.bundle.gaugeGroup, ∀ y, ‖N.bundle.gaugeTransform u A y - B.1 y‖ ≤ δ := by
  obtain ⟨B', hB', u, hu, h⟩ := h
  obtain ⟨v, hv, hvB⟩ := Quotient.exact (hB'.trans hB.symm)
  refine ⟨u * v, N.bundle.gaugeGroup.mul_mem hu hv, fun y => le_of_eq_of_le ?_ (h y)⟩
  rw [← hvB, QuaternionBundle.gaugeTransform_mul hu hv,
    QuaternionBundle.norm_gaugeTransform_sub_gaugeTransform (hv.2 y)]

end FurtherProofs.Orbifold
