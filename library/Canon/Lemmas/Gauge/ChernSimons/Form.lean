/-
The Chern–Simons three-form of a connection, for a general trace functional and a general
coefficient of its cubic term.
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Canon.Gauge.Connection
import Canon.Lemmas.Manifold.DifferentialForm.Linear
import Canon.Lemmas.Manifold.DifferentialForm.CompLinear
import Canon.Lemmas.Gauge.ChernSimons.Form.Core

/-!
# The Chern–Simons three-form

Let `τ` be a continuous real-linear map on complex `n × n` matrices with `τ (X Y) = τ (Y X)`,
such as the trace or its real part.  For a connection `A` on the trivial bundle and a real
number `κ`, this file studies the three-form

`τ (A ∧ dA + κ A ∧ A ∧ A)`

(`Gauge.Connection.csFormOf`), which for `τ = trace` and `κ = 2 / 3` is the Chern–Simons form.
Keeping `κ` general separates the contributions of the two terms.  The real form
`Re trace (A ∧ dA + κ A ∧ A ∧ A)` is `Gauge.Connection.csForm`, the case `τ = Re trace`.

## Main results

* `Gauge.Connection.csFormOf_apply`, `Gauge.Connection.csForm_apply`: the value of the form on
  three tangent vectors.
* `Gauge.Connection.IsFlat.csFormOf_eq`, `Gauge.Connection.IsFlat.csForm_eq`: for a flat
  connection the form is `(κ - 1) τ (A ∧ A ∧ A)`.
* `Gauge.Connection.IsFlat.csFormOf_eq_zero_of_commute`: for a flat connection with commuting
  values the form vanishes.
* `Gauge.Connection.csFormOf_eq_of_comp`: the form does not change when the connection is
  conjugated by a constant invertible matrix.
* `Gauge.Connection.csForm_eq`: the real form is the sum of `Re trace (A ∧ dA)` and
  `κ Re trace (A ∧ A ∧ A)`.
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

omit [IsManifold I ∞ M] in
/-- The wedge product with a one-form vanishes at the points where the one-form vanishes. -/
theorem wedgeOne_eq_zero_of_left {V₁ V₂ V₃ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [NormedAddCommGroup V₃] [NormedSpace ℝ V₃]
    {k : ℕ} (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃) (α : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V₁)
    (β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V₂) {x : M} (hx : α x = 0) :
    Manifold.wedgeOne I B α β x = 0 := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [Manifold.wedgeOne_apply, hx]
  simp

omit [IsManifold I ∞ M] in
/-- The wedge product of a one-form with a form vanishes at the points where the form
vanishes. -/
theorem wedgeOne_eq_zero_of_right {V₁ V₂ V₃ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [NormedAddCommGroup V₃] [NormedSpace ℝ V₃]
    {k : ℕ} (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃) (α : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V₁)
    (β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V₂) {x : M} (hx : β x = 0) :
    Manifold.wedgeOne I B α β x = 0 := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [Manifold.wedgeOne_apply, hx]
  simp

omit [IsManifold I ∞ M] in
/-- A continuous linear map `L` of an algebra that preserves products commutes with the wedge
product of forms: `(L ∘ α) ∧ (L ∘ β) = L ∘ (α ∧ β)`. -/
theorem wedgeOne_mul_compContinuousAlternatingMap {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    (L : 𝔸 →L[ℝ] 𝔸) (hL : ∀ X Y, L (X * Y) = L X * L Y) {k : ℕ}
    (α : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] 𝔸)
    (β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸) :
    Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ 𝔸)
        (fun y => L.compContinuousAlternatingMap (α y))
        (fun y => L.compContinuousAlternatingMap (β y)) =
      fun y => L.compContinuousAlternatingMap
        (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ 𝔸) α β y) := by
  funext y
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [Manifold.wedgeOne_apply]
  show _ = L (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ 𝔸) α β y v)
  rw [Manifold.wedgeOne_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  simp only [ContinuousLinearMap.mul_apply']
  rw [hL]
  rfl

/-! ### The form of a trace functional -/

/-- The form `τ (A ∧ dA + κ A ∧ A ∧ A)` vanishes where `A` vanishes. -/
theorem Connection.csFormOf_eq_zero (τ : Matrix (Fin n) (Fin n) ℂ →L[ℝ] F) (κ : ℝ)
    (A : Connection I M G) {x : M} (hx : A.toFun x = 0) : A.csFormOf τ κ x = 0 := by
  unfold Connection.csFormOf
  rw [Pi.add_apply, Pi.smul_apply, wedgeOne_eq_zero_of_left _ _ _ hx,
    wedgeOne_eq_zero_of_left _ _ _ hx, smul_zero, add_zero]
  exact ContinuousAlternatingMap.ext fun v => map_zero τ

/-- The form `τ (A ∧ dA + κ A ∧ A ∧ A)` of the trivial connection is zero. -/
theorem Connection.csFormOf_trivial (τ : Matrix (Fin n) (Fin n) ℂ →L[ℝ] F) (κ : ℝ) (x : M) :
    (Connection.trivial I M G).csFormOf τ κ x = 0 :=
  Connection.csFormOf_eq_zero τ κ _ rfl

/-- **Flat connections.**  For a flat connection `dA = -A ∧ A`, and the form
`τ (A ∧ dA + κ A ∧ A ∧ A)` is `(κ - 1) τ (A ∧ A ∧ A)`. -/
theorem Connection.IsFlat.csFormOf_eq (τ : Matrix (Fin n) (Fin n) ℂ →L[ℝ] F)
    {A : Connection I M G} (hA : A.IsFlat) (κ : ℝ) (x : M) :
    A.csFormOf τ κ x = (κ - 1) • A.cubicFormOf τ x := by
  have h : Manifold.extDeriv I A.toFun x =
      -Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)) A.toFun
        A.toFun x := by
    have h0 := hA x
    unfold Connection.curvature at h0
    exact eq_neg_of_add_eq_zero_left h0
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [eq_vecCons_three v]
  unfold Connection.csFormOf Connection.cubicFormOf
  rw [ContinuousAlternatingMap.smul_apply, ContinuousLinearMap.compContinuousAlternatingMap_coe,
    Function.comp_apply, ContinuousLinearMap.compContinuousAlternatingMap_coe,
    Function.comp_apply]
  simp only [Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, map_add, map_smul]
  rw [Manifold.wedgeOne_apply_two, Manifold.wedgeOne_apply_two, h]
  simp only [ContinuousAlternatingMap.neg_apply, ContinuousLinearMap.mul_apply', map_add,
    map_sub, map_neg]
  module

/-- **The form written with the curvature.**  With the curvature `F = dA + A ∧ A`, the form
`τ (A ∧ F + κ A ∧ A ∧ A)` is `τ (A ∧ dA + (κ + 1) A ∧ A ∧ A)`. -/
theorem Connection.comp_wedgeOne_curvature (τ : Matrix (Fin n) (Fin n) ℂ →L[ℝ] F) (κ : ℝ)
    (A : Connection I M G) (x : M) :
    τ.compContinuousAlternatingMap
      ((Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)) A.toFun
          A.curvature +
        κ • Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ))
          A.toFun
          (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)) A.toFun
            A.toFun)) x) =
      A.csFormOf τ (κ + 1) x := by
  unfold Connection.curvature Connection.csFormOf
  rw [Manifold.wedgeOne_add_right, add_smul, one_smul]
  refine congrArg (fun ζ => τ.compContinuousAlternatingMap ζ) ?_
  simp only [Pi.add_apply, Pi.smul_apply]
  abel

/-- For a connection whose values commute, the form `τ (A ∧ A ∧ A)` vanishes. -/
theorem Connection.cubicFormOf_eq_zero_of_commute {τ : Matrix (Fin n) (Fin n) ℂ →L[ℝ] F}
    (hτ : ∀ X Y, τ (X * Y) = τ (Y * X)) (A : Connection I M G)
    (hcomm : ∀ (x : M) (u v : TangentSpace I x), A x ![u] * A x ![v] = A x ![v] * A x ![u])
    (x : M) : A.cubicFormOf τ x = 0 := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [eq_vecCons_three v, A.cubicFormOf_apply hτ, hcomm x (v 1) (v 2), sub_self, mul_zero,
    map_zero, smul_zero]
  rfl

/-- For a flat connection whose values commute, the form `τ (A ∧ dA + κ A ∧ A ∧ A)`
vanishes. -/
theorem Connection.IsFlat.csFormOf_eq_zero_of_commute {τ : Matrix (Fin n) (Fin n) ℂ →L[ℝ] F}
    (hτ : ∀ X Y, τ (X * Y) = τ (Y * X)) {A : Connection I M G} (hA : A.IsFlat)
    (hcomm : ∀ (x : M) (u v : TangentSpace I x), A x ![u] * A x ![v] = A x ![v] * A x ![u])
    (κ : ℝ) (x : M) : A.csFormOf τ κ x = 0 := by
  rw [hA.csFormOf_eq, A.cubicFormOf_eq_zero_of_commute hτ hcomm, smul_zero]

/-- **Conjugation.**  Let `L` be a continuous linear map of the matrices which preserves
products and the functional `τ`, such as `X ↦ a⁻¹ X a`.  A connection and its image under `L`
have the same form `τ (A ∧ dA + κ A ∧ A ∧ A)`. -/
theorem Connection.csFormOf_eq_of_comp {τ : Matrix (Fin n) (Fin n) ℂ →L[ℝ] F}
    {L : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ}
    (hL : ∀ X Y, L (X * Y) = L X * L Y) (hτL : ∀ X, τ (L X) = τ X) (κ : ℝ)
    {A A' : Connection I M G}
    (h : A'.toFun = fun y => L.compContinuousAlternatingMap (A.toFun y)) :
    A'.csFormOf τ κ = A.csFormOf τ κ := by
  have hd : Manifold.extDeriv I (fun y => L.compContinuousAlternatingMap (A.toFun y)) =
      fun y => L.compContinuousAlternatingMap (Manifold.extDeriv I A.toFun y) :=
    funext fun y => Manifold.extDeriv_comp_continuousLinearMap L A.smooth' y
  funext x
  unfold Connection.csFormOf
  rw [h, hd, wedgeOne_mul_compContinuousAlternatingMap L hL,
    wedgeOne_mul_compContinuousAlternatingMap L hL,
    wedgeOne_mul_compContinuousAlternatingMap L hL]
  refine ContinuousAlternatingMap.ext fun v => ?_
  show τ (L _ + κ • L _) = τ (_ + κ • _)
  rw [map_add, map_add, map_smul, map_smul, hτL, hτL]

/-! ### The real form -/

/-- The real part of the trace of a product of three matrices is invariant under cyclic
permutations. -/
theorem reTrace_mul_cycle (X Y Z : Matrix (Fin n) (Fin n) ℂ) :
    reTrace n (X * Y * Z) = reTrace n (Y * Z * X) := by
  exact congrArg Complex.re (Matrix.trace_mul_cycle Y Z X).symm

/-- The three-form `Re trace (A ∧ A ∧ A)` of a connection `A`. -/
def Connection.cubicForm (A : Connection I M G) :
    (x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] ℝ :=
  A.cubicFormOf (reTrace n)

/-- The three-form `Re trace (A ∧ dA)` of a connection `A`. -/
def Connection.quadForm (A : Connection I M G) :
    (x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] ℝ := fun x =>
  (reTrace n).compContinuousAlternatingMap
    (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)) A.toFun
      (Manifold.extDeriv I A.toFun) x)

/-- The value of the form `Re trace (A ∧ A ∧ A)` on three tangent vectors:
`3 Re trace (A u (A v A w - A w A v))`. -/
theorem Connection.cubicForm_apply (A : Connection I M G) (x : M) (u v w : TangentSpace I x) :
    A.cubicForm x ![u, v, w] =
      3 * reTrace n (A x ![u] * (A x ![v] * A x ![w] - A x ![w] * A x ![v])) :=
  A.cubicFormOf_apply reTrace_mul_comm x u v w

/-- The value of the form `Re trace (A ∧ dA)` on three tangent vectors. -/
theorem Connection.quadForm_apply (A : Connection I M G) (x : M) (u v w : TangentSpace I x) :
    A.quadForm x ![u, v, w] =
      reTrace n (A x ![u] * Manifold.extDeriv I A.toFun x ![v, w] -
        A x ![v] * Manifold.extDeriv I A.toFun x ![u, w] +
        A x ![w] * Manifold.extDeriv I A.toFun x ![u, v]) := by
  unfold Connection.quadForm
  rw [ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
    Manifold.wedgeOne_apply_two]
  rfl

/-- The form `Re trace (A ∧ dA + κ A ∧ A ∧ A)` is the sum of its two terms. -/
theorem Connection.csForm_eq (κ : ℝ) (A : Connection I M G) (x : M) :
    A.csForm κ x = A.quadForm x + κ • A.cubicForm x := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  unfold Connection.csForm Connection.csFormOf Connection.quadForm Connection.cubicForm
    Connection.cubicFormOf
  simp only [ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
    Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, map_add, map_smul]

/-- The form `Re trace (A ∧ dA + κ A ∧ A ∧ A)` vanishes where `A` vanishes. -/
theorem Connection.csForm_eq_zero (κ : ℝ) (A : Connection I M G) {x : M}
    (hx : A.toFun x = 0) : A.csForm κ x = 0 :=
  A.csFormOf_eq_zero (reTrace n) κ hx

/-- **Flat connections.**  For a flat connection the form `Re trace (A ∧ dA + κ A ∧ A ∧ A)` is
`(κ - 1) Re trace (A ∧ A ∧ A)`. -/
theorem Connection.IsFlat.csForm_eq {A : Connection I M G} (hA : A.IsFlat) (κ : ℝ) (x : M) :
    A.csForm κ x = (κ - 1) • A.cubicForm x :=
  hA.csFormOf_eq (reTrace n) κ x

end Gauge
