/-
The defect of a section under identifications of orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.Defect
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Identification

/-!
# The defect of a section under identifications of orbifolds

The defect of a section with respect to two connections is compatible with identifications of
orbifolds.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.defect_comp`
-/

open scoped Quaternion

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph X' X} {A B : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {f : X → ℍ[ℝ]}

/-- The defect under identifications. -/
theorem defect_comp [I.Boundaryless] [I'.Boundaryless]
    (h : F'.toMetricBundle.IsIdentification F.toMetricBundle j) {x : X'} (hx : x ∈ j.source)
    (hf : F.IsDiffAt f (j x)) :
    F'.defect (A ∘ j) (B ∘ j) (f ∘ j) x = F.defect A B f (j x) :=
  PiLp.ext fun i => by
    rw [defect_apply, defect_apply, h.deriv_comp hx hf]
    rfl

end FurtherProofs.Orbifold.QuaternionBundle
