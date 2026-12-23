/-
The identity of Bianchi over an orbifold of dimension three.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Bianchi
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Connection
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Curvature

/-!
# The identity of Bianchi over orbifolds

Over an oriented orbifold of dimension three the curvature of a connection is a one-form with values
in the bundle.  By the identity of Bianchi its covariant divergence is zero.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.starCurvature`: the curvature as a one-form.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.isConnection_starCurvature`: it is smooth.
* `FurtherProofs.Orbifold.QuaternionBundle.divergence_starCurvature`: the identity of Bianchi.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X 3} {F : QuaternionBundle T}
  {A : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

variable (F A) in
/-- The curvature of the connection `A` as a one-form. -/
def starCurvature (x : X) : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] :=
  WithLp.toLp 2 fun i => F.curvature A (i + 1) (i + 2) x

variable [I.Boundaryless]

/-- The curvature as a one-form on the manifold over the orbifold. -/
theorem starCurvature_comp_proj (hA : F.forms.IsSmooth A) :
    F.starCurvature A ∘ proj = F.onCover.starCurvature (A ∘ proj) :=
  funext fun y => PiLp.ext fun _ => (curvature_proj (hA.isDiffAt (proj y)) _ _).symm

/-- The curvature of a smooth connection is a smooth form with imaginary values. -/
theorem isConnection_starCurvature (hA : F.IsConnection A) :
    F.IsConnection (F.starCurvature A) := by
  rw [← isConnection_comp_proj_iff, starCurvature_comp_proj hA.1]
  exact InstantonKnot.QuaternionBundle.isConnection_starCurvature (isConnection_comp_proj_iff.2 hA)

/-- **The identity of Bianchi**: the covariant divergence of the curvature is zero. -/
theorem divergence_starCurvature (hA : F.IsConnection A) (x : X) :
    F.divergence (F.starCurvature A) x + ∑ i, ⁅A x i, F.starCurvature A x i⁆ = 0 := by
  have h := InstantonKnot.QuaternionBundle.divergence_starCurvature
    (isConnection_comp_proj_iff.2 hA) (lift x)
  rw [← starCurvature_comp_proj hA.1] at h
  simp only [Function.comp_apply, proj_lift] at h
  exact h

end FurtherProofs.Orbifold.QuaternionBundle
