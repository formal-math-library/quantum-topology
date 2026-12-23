/-
Connections written in components with respect to generators: the generators of the Lie algebra
of `SU(2)` orthonormal up to sign, and connections with constant components on the three-torus.
-/
import Canon.Lemmas.Gauge.ChernSimons.SpecialLinear
import Canon.Lemmas.Gauge.VectorSpace

/-!
# Connections in components

A connection with values in a Lie algebra of matrices is written `A = ∑ A^a T_a` for generators
`T_a` of the Lie algebra and one-forms `A^a`.

* `ContinuousAlternatingMap.ext_vecCons_one`: a continuous alternating map of one variable is
  determined by its values on vectors.
* `Gauge.componentSum T A`: the alternating map `∑ A^a T_a`.
* `Gauge.su2Generator`: the generators `T₀ = I / √2`, `T₁ = J / √2`, `T₂ = K / √2` of the Lie
  algebra of `SU(2)`.  They are skew-Hermitian (`Gauge.conjTranspose_su2Generator`), they are
  orthonormal up to sign for the trace, `trace (T_a T_b) = -δ_ab`
  (`Gauge.trace_su2Generator_mul`), they are linearly independent over the complex numbers
  (`Gauge.linearIndependent_su2Generator`) and every complex matrix `X` of trace zero is
  `∑ -trace (T_a X) T_a` (`Gauge.eq_sum_su2Generator`); `trace (T₀ (T₁ T₂ - T₂ T₁)) = -√2`
  (`Gauge.trace_su2Generator_cubic`).
* `Gauge.torusCoordForm c a`: the complex one-form `c dx_a` on the flat torus `ℝ³ / ℤ³`.
* `Gauge.Connection.torusDiagonal T c`: the connection `∑ c_a T_a dx_a` on the flat torus, and
  `Gauge.integral_csFormOf_torusDiagonal`: the integral of `τ (A ∧ dA + κ A ∧ A ∧ A)` for it is
  `3 κ τ (c₀ c₁ c₂ T₀ (T₁ T₂ - T₂ T₁))`.
* `Gauge.abelianComponent χ`: the one-form `χ (dx₀ + x₂ dx₁)` over `ℝ³`, the component of the
  connection `Gauge.Connection.abelianSL2` with respect to the matrix `I`
  (`Gauge.Connection.abelianSL2_toFun`).
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator
open MeasureTheory Matrix

noncomputable section

/-- A continuous alternating map of one variable is determined by its values on vectors. -/
theorem ContinuousAlternatingMap.ext_vecCons_one {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E [⋀^Fin 1]→L[ℝ] F}
    (h : ∀ v : E, f ![v] = g ![v]) : f = g := by
  refine ContinuousAlternatingMap.ext fun w => ?_
  have hw : w = ![w 0] := by
    funext i
    fin_cases i
    rfl
  rw [hw]
  exact h _

namespace Gauge

open Manifold

/-! ### Linear combinations of one-forms -/

section ComponentSum

variable {ι : Type*} [Fintype ι] {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The alternating map `∑ A^a T_a` with values in a complex normed space `V`, for complex
alternating maps `A^a` of one variable and vectors `T_a` of `V`. -/
def componentSum (T : ι → V) (A : ι → E [⋀^Fin 1]→L[ℝ] ℂ) : E [⋀^Fin 1]→L[ℝ] V :=
  ∑ a, ((ContinuousLinearMap.id ℝ ℂ).smulRight (T a)).compContinuousAlternatingMap (A a)

/-- The value of `componentSum T A` at a vector `v` is `∑ a, A a v • T a`. -/
theorem componentSum_apply (T : ι → V) (A : ι → E [⋀^Fin 1]→L[ℝ] ℂ) (v : Fin 1 → E) :
    componentSum T A v = ∑ a, A a v • T a := by
  unfold componentSum
  rw [ContinuousAlternatingMap.sum_apply]
  rfl

end ComponentSum

/-! ### Generators of the Lie algebra of `SU(2)` -/

/-- The generators `T₀ = I / √2`, `T₁ = J / √2`, `T₂ = K / √2` of the Lie algebra of `SU(2)`,
where `I`, `J`, `K` are the matrices with rows `(i, 0), (0, -i)`, `(0, 1), (-1, 0)` and
`(0, i), (i, 0)`. -/
def su2Generator (a : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2)⁻¹ : ℝ) • su2Linear (EuclideanSpace.single a 1)

/-- The generator `T₀` is `1 / √2` times the matrix with rows `(i, 0)` and `(0, -i)`. -/
theorem su2Generator_zero :
    su2Generator 0 = ((Real.sqrt 2)⁻¹ : ℝ) • !![Complex.I, 0; 0, -Complex.I] := by
  unfold su2Generator
  rw [su2Linear_apply]
  congr 1
  simp [SU2Rep.su2Mat]

/-- The generator `T₁` is `1 / √2` times the matrix with rows `(0, 1)` and `(-1, 0)`. -/
theorem su2Generator_one :
    su2Generator 1 = ((Real.sqrt 2)⁻¹ : ℝ) • !![0, 1; -1, 0] := by
  unfold su2Generator
  rw [su2Linear_apply]
  congr 1
  simp [SU2Rep.su2Mat]

/-- The generator `T₂` is `1 / √2` times the matrix with rows `(0, i)` and `(i, 0)`. -/
theorem su2Generator_two :
    su2Generator 2 = ((Real.sqrt 2)⁻¹ : ℝ) • !![0, Complex.I; Complex.I, 0] := by
  unfold su2Generator
  rw [su2Linear_apply]
  congr 1
  simp [SU2Rep.su2Mat]

/-- The generators lie in the Lie algebra of `SU(2)`. -/
theorem su2Generator_mem_lieAlgebra (a : Fin 3) :
    su2Generator a ∈ lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ) := by
  rw [lieAlgebra_specialUnitaryGroup_two]
  exact SU2Rep.su2.smul_mem _ (by rw [su2Linear_apply]; exact SU2Rep.su2Mat_mem _ _ _)

/-- The generators are skew-Hermitian. -/
theorem conjTranspose_su2Generator (a : Fin 3) : (su2Generator a)ᴴ = -su2Generator a :=
  ((mem_lieAlgebra_specialUnitaryGroup_iff _).1 (su2Generator_mem_lieAlgebra a)).1

/-- The generator `su2Generator a` is `1 / √2` times the matrix `SU2Rep.su2Mat` of the `a`-th
coordinate vector of `ℝ³`. -/
theorem su2Generator_apply (a : Fin 3) :
    su2Generator a = ((Real.sqrt 2)⁻¹ : ℂ) •
      SU2Rep.su2Mat (if a = 0 then 1 else 0) (if a = 1 then 1 else 0) (if a = 2 then 1 else 0) := by
  unfold su2Generator
  rw [su2Linear_apply, ← Complex.coe_smul]
  push_cast
  congr 2 <;> fin_cases a <;> simp

/-- The square of `1 / √2` is `1 / 2`. -/
theorem sqrt_two_inv_mul_self : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- The generators of the Lie algebra of `SU(2)` are orthonormal up to sign for the trace:
`trace (T_a T_b) = -δ_ab`. -/
theorem trace_su2Generator_mul (a b : Fin 3) :
    (su2Generator a * su2Generator b).trace = if a = b then -1 else 0 := by
  rw [su2Generator_apply, su2Generator_apply, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.trace_smul, sqrt_two_inv_mul_self, SU2Rep.su2Mat_mul]
  fin_cases a <;> fin_cases b <;> simp [SU2Rep.su2Mat, Matrix.trace_fin_two]

/-- The trace of `T₀ (T₁ T₂ - T₂ T₁)` for the generators of the Lie algebra of `SU(2)` is
`-√2`. -/
theorem trace_su2Generator_cubic :
    (su2Generator 0 * (su2Generator 1 * su2Generator 2 -
      su2Generator 2 * su2Generator 1)).trace = -(Real.sqrt 2 : ℂ) := by
  have h := trace_cubic_smul ((Real.sqrt 2 : ℂ)⁻¹) (su2Linear (EuclideanSpace.single 0 1))
    (su2Linear (EuclideanSpace.single 1 1)) (su2Linear (EuclideanSpace.single 2 1))
  rw [trace_su2Linear_single] at h
  have h2 : ∀ a : Fin 3, su2Generator a =
      ((Real.sqrt 2 : ℂ)⁻¹) • su2Linear (EuclideanSpace.single a 1) := fun a => by
    unfold su2Generator
    rw [← Complex.coe_smul]
    push_cast
    rfl
  rw [h2 0, h2 1, h2 2, h]
  have h3 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have h4 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have h5 : (Real.sqrt 2 : ℂ)⁻¹ = (Real.sqrt 2 : ℂ) / 2 :=
    eq_div_of_mul_eq two_ne_zero (by rw [← h4, ← mul_assoc, inv_mul_cancel₀ h3, one_mul])
  rw [h5]
  linear_combination (-(Real.sqrt 2 : ℂ) / 2) * h4

/-- Every complex matrix of trace zero is the combination of the generators of the Lie algebra
of `SU(2)` with the coefficients `-trace (T_a X)`. -/
theorem eq_sum_su2Generator {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.trace = 0) :
    X = ∑ a, (-(su2Generator a * X).trace) • su2Generator a := by
  have h11 : X 1 1 = -X 0 0 := by
    rw [Matrix.trace_fin_two] at hX
    linear_combination hX
  obtain ⟨x, y, z, rfl⟩ : ∃ x y z : ℂ, X = !![x, y; z, -x] :=
    ⟨X 0 0, X 0 1, X 1 0, by rw [← h11]; exact Matrix.eta_fin_two X⟩
  rw [Fin.sum_univ_three]
  simp only [su2Generator_apply]
  have hs := sqrt_two_inv_mul_self
  have hI := Complex.I_mul_I
  ext i j
  fin_cases i <;> fin_cases j <;> simp [SU2Rep.su2Mat, Matrix.trace_fin_two]
  · linear_combination (2 * (Complex.I * Complex.I) * x) * hs + x * hI
  · linear_combination (-(y - z) + Complex.I * Complex.I * (y + z)) * hs + ((y + z) / 2) * hI
  · linear_combination ((y - z) + Complex.I * Complex.I * (y + z)) * hs + ((y + z) / 2) * hI
  · linear_combination (2 * (Complex.I * Complex.I) * x) * hs + x * hI

/-- The generators of the Lie algebra of `SU(2)` are linearly independent over the complex
numbers. -/
theorem linearIndependent_su2Generator : LinearIndependent ℂ su2Generator := by
  rw [Fintype.linearIndependent_iff]
  intro g hg a
  have h := congrArg (fun X => (su2Generator a * X).trace) hg
  simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    trace_su2Generator_mul, mul_zero, Matrix.trace_zero] at h
  simpa using h

/-- A complex multiple of `√2 / π` determines the multiplier. -/
theorem eq_of_mul_sqrt_two_div_pi {u w : ℂ}
    (h : u * ((Real.sqrt 2 : ℂ) / Real.pi) = w * ((Real.sqrt 2 : ℂ) / Real.pi)) : u = w :=
  mul_right_cancel₀ (div_ne_zero (Complex.ofReal_ne_zero.2 (by positivity))
    (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) h

/-! ### Constant components on the three-torus -/

variable {n : ℕ}

/-- The complex one-form `c dx_a` on the flat torus `ℝ³ / ℤ³`. -/
def torusCoordForm (c : ℂ) (a : Fin 3) (q : FlatTorus 3) :
    TangentSpace (𝓡 3) q [⋀^Fin 1]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) ℂ (0 : Fin 1)
    (c • (Complex.ofRealCLM ∘L (EuclideanSpace.proj a : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)))

/-- The one-form `c dx_a` on the flat torus takes the value `c * v a` at a vector `v`. -/
theorem torusCoordForm_apply (c : ℂ) (a : Fin 3) (q : FlatTorus 3)
    (v : EuclideanSpace ℝ (Fin 3)) : torusCoordForm c a q ![v] = c * (v a : ℂ) :=
  rfl

/-- The linear map `v ↦ ∑ v_a X_a` from `ℝ³` to the matrices. -/
def diagLinear (X : Fin 3 → Matrix (Fin n) (Fin n) ℂ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  ∑ a, (EuclideanSpace.proj a : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight (X a)

/-- The map `diagLinear X` sends a vector `v` to `∑ a, v a • X a`. -/
theorem diagLinear_apply (X : Fin 3 → Matrix (Fin n) (Fin n) ℂ) (v : EuclideanSpace ℝ (Fin 3)) :
    diagLinear X v = ∑ a, v a • X a := by
  simp [diagLinear]

/-- The map `diagLinear X` sends the `a`-th coordinate vector to `X a`. -/
theorem diagLinear_single (X : Fin 3 → Matrix (Fin n) (Fin n) ℂ) (a : Fin 3) :
    diagLinear X (EuclideanSpace.single a 1) = X a := by
  rw [diagLinear_apply]
  simp [Finset.sum_ite_eq', ite_smul]

/-- The connection `∑ c_a T_a dx_a` on the flat torus `ℝ³ / ℤ³`, with constant complex
coefficients, for the group of all matrices. -/
def Connection.torusDiagonal (T : Fin 3 → Matrix (Fin n) (Fin n) ℂ) (c : Fin 3 → ℂ) :
    Connection (𝓡 3) (FlatTorus 3) (⊤ : Submonoid (Matrix (Fin n) (Fin n) ℂ)) :=
  Connection.flatTorusLinear (diagLinear fun a => c a • T a) fun _ => mem_lieAlgebra_top _

/-- The connection `Connection.torusDiagonal T c` takes the value `∑ a, (c a * v a) • T a` at a
vector `v`. -/
theorem Connection.torusDiagonal_apply (T : Fin 3 → Matrix (Fin n) (Fin n) ℂ) (c : Fin 3 → ℂ)
    (q : FlatTorus 3) (v : EuclideanSpace ℝ (Fin 3)) :
    Connection.torusDiagonal T c q ![v] = ∑ a, (c a * (v a : ℂ)) • T a := by
  refine (diagLinear_apply _ v).trans (Finset.sum_congr rfl fun a _ => ?_)
  rw [← Complex.coe_smul, smul_smul, mul_comm]

/-- The conjugate of the one-form `c dx_a` is `c̄ dx_a`. -/
theorem conj_torusCoordForm (c : ℂ) (a : Fin 3) (q : FlatTorus 3) :
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).compContinuousAlternatingMap (torusCoordForm c a q) =
      torusCoordForm ((starRingEnd ℂ) c) a q :=
  ContinuousAlternatingMap.ext_vecCons_one (E := EuclideanSpace ℝ (Fin 3)) fun v => by
    refine Eq.trans (congrArg (starRingEnd ℂ) (torusCoordForm_apply c a q v)) ?_
    rw [map_mul, Complex.conj_ofReal]
    rfl

/-- The form of the connection `∑ c_a T_a dx_a` is the sum of the forms `c_a dx_a` with the
coefficients `T_a`. -/
theorem Connection.torusDiagonal_toFun (T : Fin 3 → Matrix (Fin n) (Fin n) ℂ) (c : Fin 3 → ℂ) :
    (Connection.torusDiagonal T c).toFun = fun q =>
      componentSum T fun a => torusCoordForm (c a) a q := by
  funext q
  refine ContinuousAlternatingMap.ext_vecCons_one (E := EuclideanSpace ℝ (Fin 3)) fun v => ?_
  exact (Connection.torusDiagonal_apply T c q v).trans
    (componentSum_apply T (fun a => torusCoordForm (c a) a q) ![v]).symm

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- For the connection `A = ∑ c_a T_a dx_a` on the flat torus the integral of
`τ (A ∧ dA + κ A ∧ A ∧ A)` is `3 κ τ (c₀ c₁ c₂ T₀ (T₁ T₂ - T₂ T₁))`. -/
theorem integral_csFormOf_torusDiagonal [CompleteSpace F]
    {τ : Matrix (Fin n) (Fin n) ℂ →L[ℝ] F} (hτ : ∀ X Y, τ (X * Y) = τ (Y * X)) (κ : ℝ)
    (T : Fin 3 → Matrix (Fin n) (Fin n) ℂ) (c : Fin 3 → ℂ) :
    Manifold.integral (𝓡 3) (FlatTorus.orientation 3)
        ((Connection.torusDiagonal T c).csFormOf τ κ) =
      (3 * κ) • τ ((c 0 * c 1 * c 2) • (T 0 * (T 1 * T 2 - T 2 * T 1))) := by
  refine (integral_csFormOf_flatTorusLinear _ _ hτ κ).trans ?_
  rw [diagLinear_single, diagLinear_single, diagLinear_single]
  congr 2
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sub, smul_sub]
  module

/-! ### A component with commuting values over `ℝ³` -/

/-- The complex one-form `χ (dx₀ + x₂ dx₁)` over `ℝ³`, with real values. -/
def abelianComponent (χ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) ℂ (0 : Fin 1)
    (Complex.ofRealCLM ∘L (χ x •
      ((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
        x 2 • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))))

/-- The one-form `abelianComponent χ` takes the value `χ x * (v 0 + x 2 * v 1)` at a vector `v` at
the point `x`. -/
theorem abelianComponent_apply (χ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) :
    abelianComponent χ x ![v] = ((χ x * (v 0 + x 2 * v 1) : ℝ) : ℂ) :=
  rfl

/-- The one-form `χ (dx₀ + x₂ dx₁)` is its own conjugate. -/
theorem conj_abelianComponent (χ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).compContinuousAlternatingMap (abelianComponent χ x) =
      abelianComponent χ x :=
  ContinuousAlternatingMap.ext_vecCons_one (E := EuclideanSpace ℝ (Fin 3)) fun v =>
    (congrArg (starRingEnd ℂ) (abelianComponent_apply χ x v)).trans (Complex.conj_ofReal _)

/-- The form of the connection `χ (dx₀ + x₂ dx₁) I` has the single component
`χ (dx₀ + x₂ dx₁)` with respect to the matrix `I` with rows `(i, 0)`, `(0, -i)`. -/
theorem Connection.abelianSL2_toFun (χ : EuclideanSpace ℝ (Fin 3) → ℝ) (hχ : ContDiff ℝ ∞ χ) :
    (Connection.abelianSL2 χ hχ).toFun = fun x =>
      componentSum (fun _ : Fin 1 => (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        fun _ => abelianComponent χ x := by
  funext x
  refine ContinuousAlternatingMap.ext_vecCons_one (E := EuclideanSpace ℝ (Fin 3)) fun v => ?_
  refine (Connection.abelianSL2_apply χ hχ x v).trans (Eq.trans ?_
    (componentSum_apply _ (fun _ : Fin 1 => abelianComponent χ x) ![v]).symm)
  rw [Fin.sum_univ_one, smul_smul, ← Complex.coe_smul]
  rfl

end Gauge
