/-
The sesquilinear contravariant form of an integrable highest weight module on Lusztig's integral
form.
-/
import Canon.Lemmas.QuantumGroup.BarOperator
import Canon.Lemmas.QuantumGroup.IntegrableFormStable
import Canon.Lemmas.QuantumGroup.IntegralFormOperator

/-!
# The sesquilinear contravariant form restricts to Lusztig's integral form

Let `V(λ)` be an integrable highest weight module of the quantum group over `ℚ(q)` and
`V_A(λ) = U_A⁻ v_λ` its integral form over `A = ℤ[q, q⁻¹]`.  The form `(x, y) ↦ (bar x, y)` built
from the polarization of `V(λ)` takes values in `A` on `V_A(λ)`: the adjoint of the divided power
`F_i^(m)` is `q_i ^ (-m²) K_i ^ m E_i^(m)`, which maps `V_A(λ)` to itself.

## Main results

* `FurtherTheory.barPolarization_mem_laurentSubalgebra`: the form takes values in `ℤ[q, q⁻¹]` on
  the integral form.
-/

namespace FurtherTheory

open QuantumGroup QuantumGroup.IntegrableModule QuantumGroup.IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-- `(q_i⁻¹ K_i E_i) ^ m = q_i ^ (-m²) K_i ^ m E_i ^ m` as operators of `V(λ)`. -/
private theorem adjoint_pow (i : I) (m : ℕ) :
    (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ • (opK C n i * opE C n i)) ^ m =
      (((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (m ^ 2))⁻¹ • (opK C n i ^ m * opE C n i ^ m) := by
  have hQ : ((RatFunc.X : RatFunc ℚ) ^ C.d i) ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  have h1 : opE C n i * opK C n i =
      (((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ • (opK C n i * opE C n i) := by
    have h := opK_mul_opE C n i
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, zpow_ofNat] at h
    rw [h, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hQ), one_smul]
  have h2 : ∀ m : ℕ, opE C n i * opK C n i ^ m =
      (((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (2 * m))⁻¹ • (opK C n i ^ m * opE C n i) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, h1, mul_smul_comm, smul_smul,
        ← mul_assoc, ← mul_inv, ← pow_add, Nat.mul_succ]
  induction m with
  | zero => simp
  | succ m ih =>
    have h3 : opK C n i * (opK C n i ^ m * opE C n i * opE C n i ^ m) =
        opK C n i ^ (m + 1) * opE C n i ^ (m + 1) := by
      simp only [pow_succ', mul_assoc]
    rw [pow_succ', ih, smul_mul_smul_comm, mul_assoc, ← mul_assoc (opE C n i), h2, smul_mul_assoc,
      mul_smul_comm, smul_smul, h3, ← mul_inv, ← mul_inv, ← pow_succ', ← pow_add]
    congr 3
    ring

/-- `(F_i ^ m x, y) = (x, (q_i⁻¹ K_i E_i) ^ m y)` for the form built from the polarization. -/
private theorem barPolarization_opF_pow (i : I) (m : ℕ) (x y : RootForm C n) :
    barPolarization C n ((opF C n i ^ m) x) y =
      barPolarization C n x
        (((((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ • (opK C n i * opE C n i)) ^ m) y) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Module.End.mul_apply, ih, barPolarization_opF, pow_succ', Module.End.mul_apply,
      LinearMap.smul_apply, Module.End.mul_apply]

/-- The adjoint `q_i ^ (-m²) K_i ^ m E_i^(m)` of the divided power `F_i^(m)` maps Lusztig's
integral form to itself. -/
private theorem adjoint_dividedPower_mem (i : I) (m : ℕ) {y : RootForm C n}
    (hy : y ∈ integralForm C n) :
    ((qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) m :
        RatFunc ℚ))⁻¹ •
      ((((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ • (opK C n i * opE C n i)) ^ m) y ∈
        integralForm C n := by
  have hK : ∀ (k : ℕ) {z : RootForm C n}, z ∈ integralForm C n →
      (opK C n i ^ k) z ∈ integralForm C n := by
    intro k
    induction k with
    | zero => intro z hz; simpa using hz
    | succ k ih =>
      intro z hz
      rw [pow_succ, Module.End.mul_apply]
      exact ih (opK_mem_integralForm C n i hz)
  have h := hK m (dividedPower_opE_mem_integralForm C n i m hy)
  rw [dividedPower_eq_inv_smul, LinearMap.smul_apply, map_smul] at h
  have hs : ((((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (m ^ 2))⁻¹ : RatFunc ℚ) ∈
      laurentSubalgebra ℤ ℚ := by
    have h1 := X_zpow_mem_laurentSubalgebra (-((C.d i * m ^ 2 : ℕ) : ℤ))
    rwa [zpow_neg, zpow_natCast, pow_mul] at h1
  have h2 := (integralForm C n).smul_mem (⟨_, hs⟩ : laurentSubalgebra ℤ ℚ) h
  rw [adjoint_pow, LinearMap.smul_apply, Module.End.mul_apply, smul_comm]
  exact h2

/-- **The sesquilinear contravariant form restricts to Lusztig's integral form:** the form
`(x, y) ↦ (bar x, y)` built from the polarization of `V(λ)` takes values in `ℤ[q, q⁻¹]` on
`U_A⁻ v_λ`. -/
theorem barPolarization_mem_laurentSubalgebra {x y : RootForm C n}
    (hx : x ∈ integralForm C n) (hy : y ∈ integralForm C n) :
    barPolarization C n x y ∈ laurentSubalgebra ℤ ℚ := by
  obtain ⟨P, hP, rfl⟩ := exists_smul_vector_of_mem_dividedPowerSpan C n _ hx
  clear hx
  have key : ∀ z : RootForm C n,
      (∀ y ∈ integralForm C n, barPolarization C n z y ∈ laurentSubalgebra ℤ ℚ) →
      ∀ y ∈ integralForm C n, barPolarization C n (P • z) y ∈ laurentSubalgebra ℤ ℚ := by
    induction hP using Algebra.adjoin_induction with
    | mem P hP =>
      obtain ⟨i, m, rfl⟩ := hP
      intro z hz y hy
      rw [dividedPower_eq_inv_smul, smul_assoc, ← opF_pow_apply, LinearMap.map_smulₛₗ,
        LinearMap.smul_apply, barPolarization_opF_pow, map_inv₀,
        LusztigAlgebraB.ratFuncBar_qFactorial, ← map_smul]
      exact hz _ (adjoint_dividedPower_mem C n i m hy)
    | algebraMap r =>
      intro z hz y hy
      have h : (algebraMap (laurentSubalgebra ℤ ℚ) (LusztigAlgebraB C) r • z : RootForm C n) =
          (r : RatFunc ℚ) • z := algebraMap_smul _ r z
      rw [h, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
      exact mul_mem (ratFuncBar_mem_laurentSubalgebra_int r.2) (hz y hy)
    | add P Q _ _ hP hQ =>
      intro z hz y hy
      rw [add_smul, map_add, LinearMap.add_apply]
      exact add_mem (hP z hz y hy) (hQ z hz y hy)
    | mul P Q _ _ hP hQ =>
      intro z hz y hy
      rw [mul_smul]
      exact hP _ (hQ z hz) y hy
  refine key _ (fun z hz => ?_) y hy
  rw [barPolarization_apply, bar_vector, polarization_vector_left]
  exact counit_mem_of_mem_dividedPowerSpan C n _ hz

end FurtherTheory
