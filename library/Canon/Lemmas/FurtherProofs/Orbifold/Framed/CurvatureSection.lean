/-
The self-dual curvature of a connection over an orbifold as a section.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.CurvatureSection
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Curvature
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Values

/-!
# The self-dual curvature as a section over an orbifold

The self-dual curvature of a smooth connection over an orbifold of dimension four is a smooth
section of the bundle of the values of the deformation operator.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.isSmooth_selfDualCurvature`.
-/

open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 4} {F : QuaternionBundle T}
  {A : X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}

/-- **The self-dual curvature of a smooth connection is smooth.** -/
theorem isSmooth_selfDualCurvature (hA : F.forms.IsSmooth A) :
    F.values.IsSmooth (PropertyP.selfDualForm (F.selfDualCurvature A)) := by
  have h : PropertyP.selfDualForm (F.selfDualCurvature A) ∘ proj =
      PropertyP.selfDualForm (F.onCover.selfDualCurvature (A ∘ proj)) := by
    funext y
    simp only [Function.comp_apply, PropertyP.selfDualForm,
      selfDualCurvature_proj (hA.isDiffAt (proj y))]
  exact (congrArg F.values.cover.IsSmooth h).mpr
    (InstantonKnot.QuaternionBundle.isSmooth_selfDualCurvature (F := F.onCover) hA)

end FurtherProofs.Orbifold.QuaternionBundle
