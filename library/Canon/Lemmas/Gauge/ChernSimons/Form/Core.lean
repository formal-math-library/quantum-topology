/-
Definitions and first lemmas: the Chern–Simons three-form.
-/
import Canon.Gauge.Connection
import Canon.Lemmas.Manifold.DifferentialForm.Linear
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The Chern–Simons three-form: definitions and first lemmas

## Main results

* `Gauge.Connection.csFormOf_apply`, `Gauge.Connection.csForm_apply`: the value of the form on
  three tangent vectors.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator

noncomputable section

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### Wedge products of matrix-valued forms -/

/-- A family of three vectors is the family of its three members. -/
theorem eq_vecCons_three {V : Type*} (v : Fin 3 → V) : v = ![v 0, v 1, v 2] := by
  funext i
  fin_cases i <;> rfl

/-! ### The form of a trace functional -/

/-- The three-form `τ (A ∧ dA + κ A ∧ A ∧ A)` of a connection `A`, where the wedge products
are combined with matrix multiplication.  For the trace and `κ = 2 / 3` it is the Chern–Simons
form. -/
def Connection.csFormOf (τ : Matrix (Fin n) (Fin n) ℂ →L[ℝ] F) (κ : ℝ) (A : Connection I M G) :
    (x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] F := fun x =>
  τ.compContinuousAlternatingMap
    ((Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)) A.toFun
        (Manifold.extDeriv I A.toFun) +
      κ • Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ))
        A.toFun
        (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)) A.toFun
          A.toFun)) x)

/-- The three-form `τ (A ∧ A ∧ A)` of a connection `A`. -/
def Connection.cubicFormOf (τ : Matrix (Fin n) (Fin n) ℂ →L[ℝ] F) (A : Connection I M G) :
    (x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] F := fun x =>
  τ.compContinuousAlternatingMap
    (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)) A.toFun
      (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)) A.toFun
        A.toFun) x)

/-- The value of the form `τ (A ∧ A ∧ A)` on three tangent vectors:
`3 τ (A u (A v A w - A w A v))`. -/
theorem Connection.cubicFormOf_apply {τ : Matrix (Fin n) (Fin n) ℂ →L[ℝ] F}
    (hτ : ∀ X Y, τ (X * Y) = τ (Y * X)) (A : Connection I M G) (x : M)
    (u v w : TangentSpace I x) :
    A.cubicFormOf τ x ![u, v, w] =
      (3 : ℝ) • τ (A x ![u] * (A x ![v] * A x ![w] - A x ![w] * A x ![v])) := by
  have cyc : ∀ X Y Z : Matrix (Fin n) (Fin n) ℂ, τ (X * (Y * Z)) = τ (Y * (Z * X)) := by
    intro X Y Z
    rw [hτ, mul_assoc]
  unfold Connection.cubicFormOf
  rw [ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
    Manifold.wedgeOne_apply_two, Manifold.wedgeOne_apply_one, Manifold.wedgeOne_apply_one,
    Manifold.wedgeOne_apply_one]
  simp only [ContinuousLinearMap.mul_apply', map_add, map_sub, mul_sub]
  have h1 : τ (A x ![v] * (A x ![w] * A x ![u])) = τ (A x ![u] * (A x ![v] * A x ![w])) :=
    (cyc _ _ _).symm
  have h2 : τ (A x ![w] * (A x ![u] * A x ![v])) = τ (A x ![u] * (A x ![v] * A x ![w])) :=
    (cyc _ _ _).symm.trans (cyc _ _ _).symm
  have h3 : τ (A x ![w] * (A x ![v] * A x ![u])) = τ (A x ![u] * (A x ![w] * A x ![v])) :=
    (cyc _ _ _).symm
  have h4 : τ (A x ![v] * (A x ![u] * A x ![w])) = τ (A x ![u] * (A x ![w] * A x ![v])) :=
    (cyc _ _ _).symm.trans (cyc _ _ _).symm
  rw [h1, h2, h3, h4]
  module

/-- The value of the form `τ (A ∧ dA + κ A ∧ A ∧ A)` on three tangent vectors. -/
theorem Connection.csFormOf_apply {τ : Matrix (Fin n) (Fin n) ℂ →L[ℝ] F}
    (hτ : ∀ X Y, τ (X * Y) = τ (Y * X)) (κ : ℝ) (A : Connection I M G) (x : M)
    (u v w : TangentSpace I x) :
    A.csFormOf τ κ x ![u, v, w] =
      τ (A x ![u] * Manifold.extDeriv I A.toFun x ![v, w] -
          A x ![v] * Manifold.extDeriv I A.toFun x ![u, w] +
          A x ![w] * Manifold.extDeriv I A.toFun x ![u, v]) +
        (3 * κ) • τ (A x ![u] * (A x ![v] * A x ![w] - A x ![w] * A x ![v])) := by
  have h := A.cubicFormOf_apply hτ x u v w
  unfold Connection.cubicFormOf at h
  rw [ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply] at h
  unfold Connection.csFormOf
  rw [ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply]
  simp only [Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, map_add, map_smul]
  rw [h, Manifold.wedgeOne_apply_two]
  simp only [ContinuousLinearMap.mul_apply', map_add, map_sub]
  module

/-! ### The real form -/

/-- The real part of the trace of a complex `n × n` matrix, as a continuous real-linear form on
the space of matrices. -/
def reTrace (n : ℕ) : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℝ :=
  Complex.reCLM ∘L LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin n) ℝ ℂ)

theorem reTrace_apply (X : Matrix (Fin n) (Fin n) ℂ) : reTrace n X = X.trace.re := rfl

/-- The real part of the trace of a product does not depend on the order of the factors. -/
theorem reTrace_mul_comm (X Y : Matrix (Fin n) (Fin n) ℂ) :
    reTrace n (X * Y) = reTrace n (Y * X) := by
  rw [reTrace_apply, reTrace_apply, Matrix.trace_mul_comm]

/-- The three-form `Re trace (A ∧ dA + κ A ∧ A ∧ A)` of a connection `A`, where the wedge
products are combined with matrix multiplication. -/
def Connection.csForm (κ : ℝ) (A : Connection I M G) :
    (x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] ℝ :=
  A.csFormOf (reTrace n) κ

/-- The value of the form `Re trace (A ∧ dA + κ A ∧ A ∧ A)` on three tangent vectors. -/
theorem Connection.csForm_apply (κ : ℝ) (A : Connection I M G) (x : M)
    (u v w : TangentSpace I x) :
    A.csForm κ x ![u, v, w] =
      reTrace n (A x ![u] * Manifold.extDeriv I A.toFun x ![v, w] -
          A x ![v] * Manifold.extDeriv I A.toFun x ![u, w] +
          A x ![w] * Manifold.extDeriv I A.toFun x ![u, v]) +
        3 * κ * reTrace n (A x ![u] * (A x ![v] * A x ![w] - A x ![w] * A x ![v])) :=
  A.csFormOf_apply reTrace_mul_comm κ x u v w

end Gauge
