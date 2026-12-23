import Canon.Lemmas.FurtherTheory.ChernSimons.SimplexVolume
import Canon.Lemmas.Geometry.Manifold.LowDimensionalCycles
import Canon.Published2.GaugeTheory.PureGauge
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The cube of a pure gauge form

The trace of the cube `A ∧ A ∧ A` of a one-form with values in matrices has the value
`3 Tr (A u (A v A w - A w A v))` on three vectors. For the product `g` of three unipotent matrices,
whose parameters are affine functions on `ℝ³`, the form `A = g⁻¹ dg` is computed, and the integral
of the trace of its cube over the standard simplex is a complex parameter.

## Main results

* `Published2.CartanForm.trace_wedgeOne_wedgeOne`: the value on three vectors.
* `Published2.CartanForm.pureGauge_unipotentProduct`: the form `g⁻¹ dg` of the example.
* `Published2.CartanForm.trace_unipotentProduct`: the trace for the example.
* `Published2.CartanForm.integral_standard`: integrals over the standard simplex of affine space.
* `Published2.CartanForm.chainIntegral_standard`: the case of a multiple of a barycentric
  coordinate.
-/

namespace Published2.CartanForm

open GaugeTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator

noncomputable section

/-- The trace of `A ∧ (A ∧ A)` on three vectors, when the inner product is combined with a bilinear
map whose commutators are multiples of those of matrices. -/
theorem trace_wedgeOne_wedgeOne_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M]
    {n : ℕ} (A : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ)
    {B : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ}
    {r : ℂ}
    (hB : ∀ a b, B a b - B b a = r • (a * b - b * a)) (x : M) (u v w : TangentSpace I x) :
    (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)) A
      (Manifold.wedgeOne I B A A) x ![u, v, w]).trace =
        3 * r * (A x ![u] * (A x ![v] * A x ![w] - A x ![w] * A x ![v])).trace := by
  rw [Manifold.wedgeOne_apply_two, Manifold.wedgeOne_apply_one, Manifold.wedgeOne_apply_one,
    Manifold.wedgeOne_apply_one, hB, hB, hB]
  generalize A x ![u] = a
  generalize A x ![v] = b
  generalize A x ![w] = c
  simp only [ContinuousLinearMap.mul_apply']
  have r₁ : (b * (a * c)).trace = (a * (c * b)).trace := by rw [Matrix.trace_mul_comm, mul_assoc]
  have r₂ : (b * (c * a)).trace = (a * (b * c)).trace := by rw [← mul_assoc, Matrix.trace_mul_comm]
  have r₃ : (c * (a * b)).trace = (a * (b * c)).trace := by rw [Matrix.trace_mul_comm, mul_assoc]
  have r₄ : (c * (b * a)).trace = (a * (c * b)).trace := by rw [← mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_smul, mul_sub, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, r₁,
    r₂, r₃, r₄, smul_eq_mul]
  ring

/-- The trace of the cube of a one-form with values in matrices, on three vectors. -/
theorem trace_wedgeOne_wedgeOne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M]
    {n : ℕ} (A : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ) (x : M)
    (u v w : TangentSpace I x) :
    (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)) A
      (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)) A A) x
        ![u, v, w]).trace = 3 * (A x ![u] * (A x ![v] * A x ![w] - A x ![w] * A x ![v])).trace :=
  (trace_wedgeOne_wedgeOne_smul A (r := 1) (fun _ _ => (one_smul ℂ _).symm) x u v w).trans
    (congrArg (· * _) (mul_one 3))

section Unipotent

variable {E 𝔸 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- A unipotent matrix `1 + r N` with `N N = 0` as an invertible element. -/
def unipotentUnit {N : 𝔸} (hN : N * N = 0) (r : ℝ) : 𝔸ˣ :=
  ⟨1 + r • N, 1 - r • N, by
    rw [add_mul, one_mul, mul_sub, mul_one, smul_mul_smul_comm, hN, smul_zero, sub_zero,
      sub_add_cancel], by
    rw [sub_mul, one_mul, mul_add, mul_one, smul_mul_smul_comm, hN, smul_zero, add_zero,
      add_sub_cancel_right]⟩

/-- On a vector space `g⁻¹ dg` is the inverse of `g` times the derivative of `g`. -/
theorem pureGauge_of_hasFDerivAt {g : E → 𝔸} {g' : E →L[ℝ] 𝔸} {x : E}
    (hg : HasFDerivAt g g' x) (u : 𝔸ˣ)
    (hu : g x = u) (v : E) : pureGauge 𝓘(ℝ, E) g x ![v] = ↑u⁻¹ * g' v := by
  have h : mvfderiv 𝓘(ℝ, E) g x v = g' v :=
    congrArg (fun T : E →L[ℝ] 𝔸 => T v) (mfderiv_eq_fderiv.trans hg.fderiv)
  rw [← Ring.inverse_unit, ← hu, ← h]
  rfl

end Unipotent

/-- The product of three unipotent matrices with the parameters `c x₀`, `1 - x₀ - x₁ - x₂` and
`x₂`. -/
def unipotentProduct (c : ℂ) (x : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 + x 0 • !![0, 0; c, 0]) * (1 + (1 - ∑ j, x j) • !![0, 1; 0, 0]) * (1 + x 2 • !![0, 0; 1, 0])

/-- The form `g⁻¹ dg` of the product of three unipotent matrices. -/
theorem pureGauge_unipotentProduct (c : ℂ) (x v : Fin 3 → ℝ) :
    pureGauge 𝓘(ℝ, Fin 3 → ℝ) (unipotentProduct c) x ![v] =
      (1 - x 2 • !![0, 0; 1, 0]) * ((1 - (1 - ∑ j, x j) • !![0, 1; 0, 0]) * (v 0 • !![0, 0; c, 0]) *
        (1 + (1 - ∑ j, x j) • !![0, 1; 0, 0]) + (-∑ j, v j) • !![0, 1; 0, 0]) *
          (1 + x 2 • !![0, 0; 1, 0]) + v 2 • !![0, 0; 1, 0] := by
  have hP : !![0, 0; c, 0] * !![0, 0; c, 0] = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp
  have hQ : !![(0 : ℂ), 1; 0, 0] * !![0, 1; 0, 0] = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hR : !![(0 : ℂ), 0; 1, 0] * !![0, 0; 1, 0] = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have h₀ : HasFDerivAt (fun y : Fin 3 → ℝ => y 0)
      (ContinuousLinearMap.proj 0 : (Fin 3 → ℝ) →L[ℝ] ℝ) x := hasFDerivAt_apply 0 x
  have h₁ : HasFDerivAt (fun y : Fin 3 → ℝ => 1 - ∑ j, y j)
      (-∑ j, (ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ)) x :=
    (HasFDerivAt.fun_sum fun j _ => hasFDerivAt_apply j x).const_sub 1
  have h₂ : HasFDerivAt (fun y : Fin 3 → ℝ => y 2)
      (ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ) x := hasFDerivAt_apply 2 x
  have h := (((h₀.smul_const !![0, 0; c, 0]).const_add 1).mul'
    ((h₁.smul_const !![0, 1; 0, 0]).const_add 1)).mul' ((h₂.smul_const !![0, 0; 1, 0]).const_add 1)
  refine (pureGauge_of_hasFDerivAt h
    (unipotentUnit hP (x 0) * unipotentUnit hQ (1 - ∑ j, x j) * unipotentUnit hR (x 2))
      rfl v).trans ?_
  have e : (-∑ j, (ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ)) v = -∑ j, v j := by simp
  change _ * ((1 + x 0 • !![0, 0; c, 0]) * (1 + (1 - ∑ j, x j) • !![0, 1; 0, 0]) *
    (v 2 • !![0, 0; 1, 0]) +
    ((1 + x 0 • !![0, 0; c, 0]) * ((-∑ j, (ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ)) v •
      !![0, 1; 0, 0]) + (v 0 • !![0, 0; c, 0]) * (1 + (1 - ∑ j, x j) • !![0, 1; 0, 0])) *
        (1 + x 2 • !![0, 0; 1, 0])) = _
  rw [e, mul_inv_rev, mul_inv_rev, Units.val_mul, Units.val_mul]
  change (1 - x 2 • !![0, 0; 1, 0]) *
    ((1 - (1 - ∑ j, x j) • !![0, 1; 0, 0]) * (1 - x 0 • !![0, 0; c, 0])) * _ = _
  generalize 1 - ∑ j, x j = s
  generalize -∑ j, v j = r
  simp only [Matrix.smul_of, Matrix.one_fin_two, Matrix.smul_cons, Matrix.smul_empty]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The trace of the cube for the product of three unipotent matrices, on the basis of `ℝ³`. -/
theorem trace_unipotentProduct (c : ℂ) (x : Fin 3 → ℝ)
    (A : (Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ)
    (hA : ∀ v, A v = pureGauge 𝓘(ℝ, Fin 3 → ℝ) (unipotentProduct c) x ![v]) :
    (A (Pi.single 0 1) * (A (Pi.single 1 1) * A (Pi.single 2 1) -
      A (Pi.single 2 1) * A (Pi.single 1 1))).trace = 2 * c * (1 - ∑ j, x j : ℝ) := by
  rw [hA, hA, hA, pureGauge_unipotentProduct, pureGauge_unipotentProduct,
    pureGauge_unipotentProduct]
  generalize 1 - ∑ j, x j = s
  generalize x 2 = t
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- The integral of a form over the standard simplex of affine space. -/
theorem integral_standard (Ω : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 3]→L[ℝ] ℝ) :
    (Manifold.SmoothSimplex.standard 3).integral 𝓘(ℝ, Fin 3 → ℝ) Ω =
      ∫ x in Manifold.affineSimplex 3, Ω x fun j => Pi.single j (1 : ℝ) := by
  refine MeasureTheory.setIntegral_congr_fun (AffineSimplex.isClosed 3).measurableSet fun x hx => ?_
  refine ((Manifold.SmoothSimplex.standard 3).integrand_eq Ω isOpen_univ (Set.subset_univ _)
    (f := id) contMDiff_id.contMDiffOn (fun y hy => ?_) hx).trans ?_
  · rw [Manifold.SmoothSimplex.affine_of_mem _ hy]
    rfl
  · refine congrArg (fun v : Fin 3 → Fin 3 → ℝ => (show (Fin 3 → ℝ) [⋀^Fin 3]→L[ℝ] ℝ from Ω x) v)
      (funext fun j => ?_)
    exact congrArg (fun T : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ => T (Pi.single j 1)) (mfderiv_id (x := x))

/-- The integral of a form over the standard simplex of affine space, when its value on the basis is
a multiple of a barycentric coordinate. -/
theorem chainIntegral_standard
    {Ω : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 3]→L[ℝ] ℝ}
    {r : ℝ} (h : ∀ x : Fin 3 → ℝ, Ω x (fun j => Pi.single j (1 : ℝ)) = r * (1 - ∑ j, x j)) :
    Manifold.chainIntegral 𝓘(ℝ, Fin 3 → ℝ) Ω
      (Finsupp.single (Manifold.SmoothSimplex.standard 3) 1) = r / 24 := by
  have e : ∫ x in Manifold.affineSimplex 3, (1 - ∑ j, x j) = 1 / 24 := by
    refine Eq.trans ?_
      ((FurtherTheory.setIntegral_simplex_pow 3 1).trans (by norm_num [Nat.factorial]))
    simp only [pow_one]
    rfl
  refine (Manifold.chainIntegral_single _ _ 1).trans ?_
  rw [Int.cast_one, one_mul, integral_standard]
  simp only [h]
  rw [MeasureTheory.integral_const_mul, e, mul_one_div]

end

end Published2.CartanForm
