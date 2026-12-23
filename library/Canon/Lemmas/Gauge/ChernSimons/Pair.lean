/-
Chern–Simons forms of real multiples of one connection.
-/
import Canon.Lemmas.Gauge.ChernSimons.SpecialLinear
import Canon.Lemmas.Manifold.DifferentialForm.Linear
import Canon.Lemmas.Manifold.Integral.Properties
import Canon.Lemmas.Manifold.WedgeOneSMul
import Canon.Lemmas.Manifold.DifferentialForm.WedgeSmul

/-!
# Forms of two multiples of one connection

For a connection `A` with values in complex matrices and real numbers `a`, `b`, the forms
`(a A) ∧ d(a A)` and `(a A) ∧ (b A) ∧ (b A)` are multiples of `A ∧ dA` and `A ∧ A ∧ A`.  This
gives the integrals of the forms built from a pair `w = a A`, `e = b A`.

* `Manifold.integral_const_smul`: the wedge product is homogeneous in the one-form, and the integral
  is homogeneous in the form.
* `Gauge.Connection.comp_pair`: `τ (c₁ w ∧ dw + c₂ e ∧ de + c₃ w ∧ w ∧ w + c₄ w ∧ e ∧ e)`, for
  `w = a A` and `e = b A`, is `(c₁ a² + c₂ b²) τ (A ∧ dA) + (c₃ a³ + c₄ a b²) τ (A ∧ A ∧ A)`.
* `Gauge.Connection.flatTorusSU2`, `Gauge.integral_comp_pair_flatTorusSU2`: for the connection
  `I dx₀ + J dx₁ + K dx₂` on the flat torus the integral of the real part of the trace of this
  form is `-12 (c₃ a³ + c₄ a b²)`.
* `Gauge.Connection.abelianSU2`, `Gauge.integral_comp_pair_abelianSU2`: for the connection
  `χ (dx₀ + x₂ dx₁) I` over `ℝ³` it is `2 (c₁ a² + c₂ b²) ∫ χ²`.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator
open MeasureTheory

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
  {V₂ : Type*} [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
  {V₃ : Type*} [NormedAddCommGroup V₃] [NormedSpace ℝ V₃]
  {k : ℕ}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M]
  [SigmaCompactSpace M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The integral of a real multiple of a form is the multiple of the integral.  No hypothesis
on the form is needed. -/
theorem integral_const_smul (o : Orientation I M) (r : ℝ)
    (α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F) :
    integral I o (fun x => r • α x) = r • integral I o α := by
  by_cases h : k = Module.finrank ℝ E
  · unfold integral
    rw [dif_pos h, dif_pos h]
    exact chartSum_smul I o r α h _ _ _ _
  · unfold integral
    rw [dif_neg h, dif_neg h, smul_zero]

end Manifold

namespace Gauge

open Manifold

section Pair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- For a real multiple `a A` of a connection, `(a A) ∧ d(a A) = a² A ∧ dA`. -/
theorem Connection.wedgeOne_smul_extDeriv_smul (a : ℝ) (A : Connection I M G) :
    Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ))
        (Connection.smul a A).toFun (Manifold.extDeriv I (Connection.smul a A).toFun) =
      (a ^ 2) • Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ))
        A.toFun (Manifold.extDeriv I A.toFun) := by
  show Manifold.wedgeOne I _ (a • A.toFun) (Manifold.extDeriv I (a • A.toFun)) = _
  rw [Manifold.extDeriv_smul, Manifold.wedgeOne_smul_left, Manifold.wedgeOne_smul_right,
    smul_smul, sq]

/-- For real multiples `a A` and `b A` of a connection,
`(a A) ∧ (b A) ∧ (b A) = a b² A ∧ A ∧ A`. -/
theorem Connection.wedgeOne_smul_wedgeOne_smul (a b : ℝ) (A : Connection I M G) :
    Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ))
        (Connection.smul a A).toFun
        (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ))
          (Connection.smul b A).toFun (Connection.smul b A).toFun) =
      (a * b ^ 2) • Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ))
        A.toFun
        (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)) A.toFun
          A.toFun) := by
  show Manifold.wedgeOne I _ (a • A.toFun) (Manifold.wedgeOne I _ (b • A.toFun) (b • A.toFun)) = _
  rw [Manifold.wedgeOne_smul_left _ b, Manifold.wedgeOne_smul_right _ _ b,
    Manifold.wedgeOne_smul_left _ a, Manifold.wedgeOne_smul_right, Manifold.wedgeOne_smul_right,
    smul_smul, smul_smul]
  congr 1
  ring

/-- **Forms of a pair of multiples.**  For `w = a A` and `e = b A`, the form
`τ (c₁ w ∧ dw + c₂ e ∧ de + c₃ w ∧ w ∧ w + c₄ w ∧ e ∧ e)` is
`(c₁ a² + c₂ b²) τ (A ∧ dA) + (c₃ a³ + c₄ a b²) τ (A ∧ A ∧ A)`. -/
theorem Connection.comp_pair (τ : Matrix (Fin n) (Fin n) ℂ →L[ℝ] F) (A : Connection I M G)
    (a b c₁ c₂ c₃ c₄ : ℝ) (x : M) :
    τ.compContinuousAlternatingMap
        ((c₁ • Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ))
            (Connection.smul a A).toFun (Manifold.extDeriv I (Connection.smul a A).toFun) +
          c₂ • Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ))
            (Connection.smul b A).toFun (Manifold.extDeriv I (Connection.smul b A).toFun) +
          c₃ • Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ))
            (Connection.smul a A).toFun
            (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ))
              (Connection.smul a A).toFun (Connection.smul a A).toFun) +
          c₄ • Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ))
            (Connection.smul a A).toFun
            (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ))
              (Connection.smul b A).toFun (Connection.smul b A).toFun)) x) =
      (c₁ * a ^ 2 + c₂ * b ^ 2) • A.csFormOf τ 0 x +
        (c₃ * a ^ 3 + c₄ * (a * b ^ 2)) • A.cubicFormOf τ x := by
  rw [Connection.wedgeOne_smul_extDeriv_smul, Connection.wedgeOne_smul_extDeriv_smul,
    Connection.wedgeOne_smul_wedgeOne_smul, Connection.wedgeOne_smul_wedgeOne_smul]
  refine ContinuousAlternatingMap.ext fun v => ?_
  unfold Connection.csFormOf Connection.cubicFormOf
  simp only [Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousLinearMap.compContinuousAlternatingMap_coe,
    Function.comp_apply, map_add, map_smul, zero_smul]
  have h0 : τ (((0 : (x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] Matrix (Fin n) (Fin n) ℂ) x) v) =
      0 := map_zero τ
  rw [h0, add_zero]
  module

/-- The form `τ (A ∧ dA + κ A ∧ A ∧ A)` is `τ (A ∧ dA) + κ τ (A ∧ A ∧ A)`. -/
theorem Connection.csFormOf_eq_add (τ : Matrix (Fin n) (Fin n) ℂ →L[ℝ] F) (κ : ℝ)
    (A : Connection I M G) (x : M) :
    A.csFormOf τ κ x = A.csFormOf τ 0 x + κ • A.cubicFormOf τ x := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  unfold Connection.csFormOf Connection.cubicFormOf
  simp only [Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousLinearMap.compContinuousAlternatingMap_coe,
    Function.comp_apply, map_add, map_smul, zero_smul]
  have h0 : τ (((0 : (x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] Matrix (Fin n) (Fin n) ℂ) x) v) =
      0 := map_zero τ
  rw [h0, add_zero]

/-- The shape of a combination of four forms in which two are subtracted. -/
theorem sub_add_smul_sub_smul_eq {V : Type*} [AddCommGroup V] [Module ℝ V] (W W' C C' : V)
    (β γ : ℝ) :
    W - W' + β • C - γ • C' = (1 : ℝ) • W + (-1 : ℝ) • W' + β • C + (-γ) • C' := by
  module

end Pair

section Torus

variable {n : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (Λ : EuclideanSpace ℝ (Fin 3) →L[ℝ] Matrix (Fin n) (Fin n) ℂ) (hΛ : ∀ v, Λ v ∈ lieAlgebra G)

/-- The exterior derivative of the form of a connection with constant coefficients on the
torus vanishes. -/
theorem Connection.extDeriv_flatTorusLinear (q : FlatTorus 3) :
    Manifold.extDeriv (𝓡 3) (Connection.flatTorusLinear Λ hΛ).toFun q = 0 := by
  obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective q
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hv : v = ![v 0, v 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hv]
  refine ((Connection.flatTorusLinear Λ hΛ).extDeriv_pullbackFlatTorus z (v 0) (v 1)).trans ?_
  rw [Connection.pullbackFlatTorus_flatTorusLinear]
  refine (Connection.extDeriv_ofContDiff_apply (G := G) (fun _ => Λ) contDiff_const
    (fun _ v => hΛ v) z (v 0) (v 1)).trans ?_
  rw [fderiv_fun_const]
  exact sub_self _

/-- For a connection with constant coefficients on the torus the form `τ (A ∧ dA)` vanishes. -/
theorem Connection.csFormOf_zero_flatTorusLinear (τ : Matrix (Fin n) (Fin n) ℂ →L[ℝ] F)
    (q : FlatTorus 3) : (Connection.flatTorusLinear Λ hΛ).csFormOf τ 0 q = 0 := by
  unfold Connection.csFormOf
  rw [zero_smul, add_zero,
    wedgeOne_eq_zero_of_right _ _ _ (Connection.extDeriv_flatTorusLinear Λ hΛ q)]
  refine ContinuousAlternatingMap.ext fun v => ?_
  exact map_zero τ

/-- For the connection `A = X₀ dx₀ + X₁ dx₁ + X₂ dx₂` with constant coefficients on the flat
torus the integral of `τ (A ∧ A ∧ A)` is `3 τ (X₀ (X₁ X₂ - X₂ X₁))`. -/
theorem integral_cubicFormOf_flatTorusLinear [CompleteSpace F]
    {τ : Matrix (Fin n) (Fin n) ℂ →L[ℝ] F} (hτ : ∀ X Y, τ (X * Y) = τ (Y * X)) :
    Manifold.integral (𝓡 3) (FlatTorus.orientation 3)
        ((Connection.flatTorusLinear Λ hΛ).cubicFormOf τ) =
      (3 : ℝ) • τ (Λ (EuclideanSpace.single 0 1) *
        (Λ (EuclideanSpace.single 1 1) * Λ (EuclideanSpace.single 2 1) -
          Λ (EuclideanSpace.single 2 1) * Λ (EuclideanSpace.single 1 1))) := by
  have h : (Connection.flatTorusLinear Λ hΛ).cubicFormOf τ =
      (Connection.flatTorusLinear Λ hΛ).csFormOf τ 1 := by
    funext q
    rw [Connection.csFormOf_eq_add, Connection.csFormOf_zero_flatTorusLinear, zero_add, one_smul]
  rw [h, integral_csFormOf_flatTorusLinear Λ hΛ hτ 1, mul_one]

end Torus

section Examples

/-- The `SU(2)`-connection `I dx₀ + J dx₁ + K dx₂` on the flat torus `ℝ³ / ℤ³`. -/
def Connection.flatTorusSU2 :
    Connection (𝓡 3) (FlatTorus 3) (Matrix.specialUnitaryGroup (Fin 2) ℂ) :=
  Connection.flatTorusLinear su2Linear su2Linear_mem_lieAlgebra

/-- The value of a multiple of the connection `I dx₀ + J dx₁ + K dx₂` on a tangent vector. -/
theorem Connection.smul_flatTorusSU2_apply (a : ℝ) (q : FlatTorus 3)
    (v : EuclideanSpace ℝ (Fin 3)) :
    Connection.smul a Connection.flatTorusSU2 q ![v] = a •
      !![(v 0 : ℂ) * Complex.I, (v 1 : ℂ) + (v 2 : ℂ) * Complex.I;
        -(v 1 : ℂ) + (v 2 : ℂ) * Complex.I, -((v 0 : ℂ) * Complex.I)] :=
  rfl

/-- **The torus.**  For `w = a A` and `e = b A`, where `A = I dx₀ + J dx₁ + K dx₂` on the flat
torus, the integral of `Re trace (c₁ w ∧ dw + c₂ e ∧ de + c₃ w ∧ w ∧ w + c₄ w ∧ e ∧ e)` is
`-12 (c₃ a³ + c₄ a b²)`. -/
theorem integral_comp_pair_flatTorusSU2 (a b c₁ c₂ c₃ c₄ : ℝ) :
    Manifold.integral (𝓡 3) (FlatTorus.orientation 3) (fun q =>
      (reTrace 2).compContinuousAlternatingMap
        ((c₁ • Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ))
            (Connection.smul a Connection.flatTorusSU2).toFun
            (Manifold.extDeriv (𝓡 3) (Connection.smul a Connection.flatTorusSU2).toFun) +
          c₂ • Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ))
            (Connection.smul b Connection.flatTorusSU2).toFun
            (Manifold.extDeriv (𝓡 3) (Connection.smul b Connection.flatTorusSU2).toFun) +
          c₃ • Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ))
            (Connection.smul a Connection.flatTorusSU2).toFun
            (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ))
              (Connection.smul a Connection.flatTorusSU2).toFun
              (Connection.smul a Connection.flatTorusSU2).toFun) +
          c₄ • Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ))
            (Connection.smul a Connection.flatTorusSU2).toFun
            (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ))
              (Connection.smul b Connection.flatTorusSU2).toFun
              (Connection.smul b Connection.flatTorusSU2).toFun)) q)) =
      -12 * (c₃ * a ^ 3 + c₄ * (a * b ^ 2)) := by
  have h : ∀ q : FlatTorus 3, _ = (c₃ * a ^ 3 + c₄ * (a * b ^ 2)) •
      Connection.flatTorusSU2.cubicFormOf (reTrace 2) q := fun q =>
    (Connection.comp_pair (reTrace 2) Connection.flatTorusSU2 a b c₁ c₂ c₃ c₄ q).trans (by
      unfold Connection.flatTorusSU2
      rw [Connection.csFormOf_zero_flatTorusLinear, smul_zero, zero_add])
  rw [funext h, Manifold.integral_const_smul]
  unfold Connection.flatTorusSU2
  rw [integral_cubicFormOf_flatTorusLinear su2Linear su2Linear_mem_lieAlgebra reTrace_mul_comm,
    reTrace_su2Linear_single]
  simp only [smul_eq_mul]
  ring

variable (χ : EuclideanSpace ℝ (Fin 3) → ℝ) (hχ : ContDiff ℝ ∞ χ)

/-- The `SU(2)`-connection `χ (dx₀ + x₂ dx₁) I` over `ℝ³`, where `I` is the diagonal matrix with
entries `i`, `-i` and `χ` is a smooth function. -/
def Connection.abelianSU2 :
    Connection (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (Matrix.specialUnitaryGroup (Fin 2) ℂ) :=
  Connection.smulAbelian diagonal_I_mem_lieAlgebra_specialUnitaryGroup χ hχ

/-- The value of a multiple of the connection `χ (dx₀ + x₂ dx₁) I` on a tangent vector. -/
theorem Connection.smul_abelianSU2_apply (a : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) :
    Connection.smul a (Connection.abelianSU2 χ hχ) x ![v] =
      a • (χ x • ((v 0 + x 2 * v 1) • !![Complex.I, 0; 0, -Complex.I])) :=
  congrArg (a • ·)
    (Connection.smulAbelian_apply diagonal_I_mem_lieAlgebra_specialUnitaryGroup χ hχ x v)

/-- **Commuting values.**  For `w = a A` and `e = b A`, where `A = χ (dx₀ + x₂ dx₁) I` over `ℝ³`
and `χ` has compact support, the integral of
`Re trace (c₁ w ∧ dw + c₂ e ∧ de + c₃ w ∧ w ∧ w + c₄ w ∧ e ∧ e)` is
`2 (c₁ a² + c₂ b²) ∫ χ²`. -/
theorem integral_comp_pair_abelianSU2 (hc : HasCompactSupport χ) (a b c₁ c₂ c₃ c₄ : ℝ) :
    Manifold.integral (𝓡 3) (Manifold.Orientation.euclidean 3) (fun x =>
      (reTrace 2).compContinuousAlternatingMap
        ((c₁ • Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ))
            (Connection.smul a (Connection.abelianSU2 χ hχ)).toFun
            (Manifold.extDeriv (𝓡 3) (Connection.smul a (Connection.abelianSU2 χ hχ)).toFun) +
          c₂ • Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ))
            (Connection.smul b (Connection.abelianSU2 χ hχ)).toFun
            (Manifold.extDeriv (𝓡 3) (Connection.smul b (Connection.abelianSU2 χ hχ)).toFun) +
          c₃ • Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ))
            (Connection.smul a (Connection.abelianSU2 χ hχ)).toFun
            (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ))
              (Connection.smul a (Connection.abelianSU2 χ hχ)).toFun
              (Connection.smul a (Connection.abelianSU2 χ hχ)).toFun) +
          c₄ • Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ))
            (Connection.smul a (Connection.abelianSU2 χ hχ)).toFun
            (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ))
              (Connection.smul b (Connection.abelianSU2 χ hχ)).toFun
              (Connection.smul b (Connection.abelianSU2 χ hχ)).toFun)) x)) =
      (c₁ * a ^ 2 + c₂ * b ^ 2) * (2 * ∫ x, χ x ^ 2) := by
  have hcub : ∀ x, (Connection.abelianSU2 χ hχ).cubicFormOf (reTrace 2) x = 0 := fun x =>
    (Connection.abelianSU2 χ hχ).cubicFormOf_eq_zero_of_commute reTrace_mul_comm (fun y u v =>
      (congrArg₂ (· * ·)
        (Connection.smulAbelian_apply diagonal_I_mem_lieAlgebra_specialUnitaryGroup χ hχ y u)
        (Connection.smulAbelian_apply diagonal_I_mem_lieAlgebra_specialUnitaryGroup χ hχ y
          v)).trans
      ((by
        simp only [smul_mul_smul_comm]
        congr 2
        ring : _ = _).trans
      (congrArg₂ (· * ·)
        (Connection.smulAbelian_apply diagonal_I_mem_lieAlgebra_specialUnitaryGroup χ hχ y v)
        (Connection.smulAbelian_apply diagonal_I_mem_lieAlgebra_specialUnitaryGroup χ hχ y
          u)).symm)) x
  have h : ∀ x : EuclideanSpace ℝ (Fin 3), _ = (c₁ * a ^ 2 + c₂ * b ^ 2) •
      (Connection.abelianSU2 χ hχ).csForm 0 x := fun x =>
    (Connection.comp_pair (reTrace 2) (Connection.abelianSU2 χ hχ) a b c₁ c₂ c₃ c₄ x).trans (by
      rw [hcub, smul_zero, add_zero]
      rfl)
  rw [funext h, Manifold.integral_const_smul]
  unfold Connection.abelianSU2
  rw [integral_csForm_smulAbelian diagonal_I_mem_lieAlgebra_specialUnitaryGroup χ hχ hc 0]
  have htr : reTrace 2 ((!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) *
      !![Complex.I, 0; 0, -Complex.I]) = -2 := by
    rw [reTrace_apply]
    simp [Matrix.trace_fin_two]
    norm_num
  rw [htr, neg_neg, smul_eq_mul]

end Examples

end Gauge
