/-
The curvature of a smooth family of connections over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.CurvatureFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CovariantForm
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Family
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.CurvatureForm

/-!
# The curvature of families of connections over orbifolds

The curvature of a connection is a form with two indices.  It depends smoothly on the parameters of
a smooth family of connections, and its derivative is the covariant exterior derivative of the
derivative of the connection.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.isSmoothFamily_curvatureForm`: smoothness.
* `FurtherProofs.Orbifold.QuaternionBundle.fderiv_curvature`: the derivative.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {F : QuaternionBundle T}
  {A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

@[simp]
theorem curvatureForm_apply (x : X) (i j : Fin n) : F.curvatureForm A x i j = F.curvature A i j x :=
  rfl

variable [I.Boundaryless]

/-- The covariant derivative of a smooth section is smooth. -/
theorem isSmooth_covForm {f : X → ℍ[ℝ]} (hA : F.forms.IsSmooth A) (hf : F.IsSmooth f) :
    F.forms.IsSmooth (F.covForm A f) :=
  (congrArg F.onCover.forms.IsSmooth (funext fun y =>
    covForm_proj A (hf.isDiffAt (proj y)))).mpr
      (InstantonKnot.QuaternionBundle.isSmooth_covForm (F := F.onCover) hA hf)

/-- The covariant exterior derivative of a smooth form is smooth. -/
theorem isSmooth_covExtDeriv {a : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : F.forms.IsSmooth A)
    (ha : F.forms.IsSmooth a) : F.forms.forms.IsSmooth fun x =>
      WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => F.covExtDeriv A a i j x :=
  (congrArg F.onCover.forms.forms.IsSmooth (funext fun y => PiLp.ext fun i => PiLp.ext fun j =>
    covExtDeriv_proj A (ha.isDiffAt (proj y)) i j)).mpr
      (InstantonKnot.QuaternionBundle.isSmooth_covExtDeriv (F := F.onCover) hA ha)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {U : Set P} {p : P} {B : P → X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- **The curvature of a smooth family of connections** is a smooth family. -/
theorem isSmoothFamily_curvatureForm (hU : IsOpen U) (hB : F.forms.IsSmoothFamily U B) :
    F.forms.forms.IsSmoothFamily U fun p => F.curvatureForm (B p) :=
  (InstantonKnot.QuaternionBundle.isSmoothFamily_curvatureForm (F := F.onCover) hU hB).congr
    fun _ hp => congrFun (curvatureForm_comp_proj (hB.isSmooth hp).isDiffAt).symm

/-- **The derivative of the curvature** is the covariant exterior derivative of the derivative of
the connection. -/
theorem fderiv_curvature (hU : IsOpen U) (hB : F.forms.IsSmoothFamily U B) (hp : p ∈ U) (v : P)
    (i j : Fin n) (x : X) : fderiv ℝ (fun q => F.curvature (B q) i j x) p v =
      F.covExtDeriv (B p) (fun y => fderiv ℝ (fun q => B q y) p v) i j x := by
  rw [covExtDeriv_eq]
  exact InstantonKnot.QuaternionBundle.fderiv_curvature (F := F.onCover) hU hB hp v i j (lift x)

theorem fderiv_curvatureForm (hU : IsOpen U) (hB : F.forms.IsSmoothFamily U B) (hp : p ∈ U) (v : P)
    (i j : Fin n) (x : X) : fderiv ℝ (fun q => F.curvatureForm (B q) x) p v i j =
      F.covExtDeriv (B p) (fun y => fderiv ℝ (fun q => B q y) p v) i j x := by
  rw [covExtDeriv_eq]
  exact InstantonKnot.QuaternionBundle.fderiv_curvatureForm (F := F.onCover) hU hB hp v i j (lift x)

end FurtherProofs.Orbifold.QuaternionBundle
