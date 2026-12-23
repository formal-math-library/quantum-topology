/-
Values of the deformation operator on cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderValues
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationValues

/-!
# Values on cylindrical ends are one-forms

On a part of a four-orbifold which is a piece of a cylinder the values of the deformation operator
and the one-forms have the same smooth sections with the same sizes.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsIdentification.isSmoothAt_values_iff`
* `FurtherProofs.Orbifold.MetricBundle.IsIdentification.orderSize_values`
-/

open scoped Manifold ContDiff

namespace FurtherProofs.Orbifold.MetricBundle.IsIdentification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [J.Boundaryless] {Y : Type*} [TopologicalSpace Y] [OrbifoldSpace J Y] {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {T : MetricFrame I X 4}
  {S : MetricFrame J Y 3} {F : MetricBundle T V} {G : MetricBundle S V}
  {j : OpenPartialHomeomorph (ℝ × Y) X} {f : X → PiLp 2 fun _ : Fin 4 => V} {p : ℝ × Y}

/-- Smooth values are smooth one-forms. -/
theorem isSmoothAt_values_iff (h : G.cylinder.IsIdentification F j) (hp : p ∈ j.source) :
    F.values.IsSmoothAt f (j p) ↔ F.forms.IsSmoothAt f (j p) := by
  rw [← h.values.isSmoothAt_comp_iff hp, ← h.forms.isSmoothAt_comp_iff hp, G.cylinder_values]

/-- The sizes of values are those of one-forms. -/
theorem orderSize_values (h : G.cylinder.IsIdentification F j) (hp : p ∈ j.source)
    (hf : F.values.IsSmoothAt f (j p)) (k : ℕ) :
    F.values.orderSize k f (j p) = F.forms.orderSize k f (j p) := by
  rw [← h.values.orderSize_comp k hp hf, G.cylinder_values,
    h.forms.orderSize_comp k hp ((h.isSmoothAt_values_iff hp).1 hf)]

end FurtherProofs.Orbifold.MetricBundle.IsIdentification
