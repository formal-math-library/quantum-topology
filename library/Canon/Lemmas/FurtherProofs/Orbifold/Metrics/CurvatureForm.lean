/-
The curvature of a connection over an orbifold as a smooth two-form.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Curvature

/-!
# The curvature as a two-form over an orbifold

The curvature of a connection is a one-form with values in the one-forms.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.curvatureForm`: the curvature as a two-form.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.isSmooth_curvatureForm`: it is smooth.
-/

open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}

/-- The curvature as a one-form with values in the one-forms. -/
def curvatureForm (F : QuaternionBundle T) (A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (x : X) :
    PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℍ[ℝ] :=
  WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => F.curvature A i j x

variable [I.Boundaryless] {F : QuaternionBundle T} {A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- The two-form on the manifold over the orbifold. -/
theorem curvatureForm_comp_proj (hA : ∀ x, F.forms.IsDiffAt A x) :
    F.onCover.curvatureForm (A ∘ proj) = F.curvatureForm A ∘ proj :=
  funext fun y => PiLp.ext fun i => PiLp.ext fun j => curvature_proj (hA (proj y)) i j

/-- **The curvature of a smooth connection is smooth.** -/
theorem isSmooth_curvatureForm (hA : F.forms.IsSmooth A) :
    F.forms.forms.IsSmooth (F.curvatureForm A) := by
  have h := InstantonKnot.QuaternionBundle.isSmooth_curvatureForm (F := F.onCover) hA
  rwa [curvatureForm_comp_proj hA.isDiffAt] at h

end FurtherProofs.Orbifold.QuaternionBundle
