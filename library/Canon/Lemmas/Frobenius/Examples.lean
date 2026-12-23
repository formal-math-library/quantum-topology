import Canon.Lemmas.Frobenius.DualBases
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Linear forms with copairings on concrete algebras

For each of the algebras below we give a linear form `ε` and a finite family of pairs
`(x i, y i)` with `∑ ε (a * x i) • y i = a = ∑ ε (y i * a) • x i`, and the resulting coalgebra
structure (`Frobenius.coalgebraOfCopairing`), which satisfies the Frobenius laws:

* the group algebra `R[G]` of a finite group, with the coefficient of the identity;
* the matrix algebra `Matrix n n R`, with the trace;
* the matrix algebra with the trace twisted by an invertible matrix `u`, `a ↦ tr (a * u)`;
* the dual numbers `R[ε]`, with the coefficient of `ε`;
* the algebra `ι → R` of functions on a finite set, with a weighted sum `a ↦ ∑ i, θ i * a i` of
  the values, the weights `θ i` being units.

The file depends on Mathlib alone.
-/

open scoped TensorProduct

namespace Frobenius

section GroupAlgebra

variable (R : Type*) (G : Type*) [CommSemiring R] [Group G]

/-- The linear form on the group algebra `R[G]` that reads off the coefficient of the identity. -/
noncomputable def groupForm : MonoidAlgebra R G →ₗ[R] R :=
  Finsupp.lapply 1 ∘ₗ (MonoidAlgebra.coeffLinearEquiv R).toLinearMap

/-- `groupForm` is the coefficient of the identity element. -/
theorem groupForm_apply (a : MonoidAlgebra R G) : groupForm R G a = a.coeff 1 := rfl

variable [Fintype G]

/-- First copairing identity for the group algebra, with pairs `(g, g⁻¹)`. -/
theorem groupForm_left (a : MonoidAlgebra R G) :
    ∑ g : G, groupForm R G (a * MonoidAlgebra.single g 1) • MonoidAlgebra.single g⁻¹ (1 : R) =
      a := by
  simp only [groupForm_apply, MonoidAlgebra.coeff_mul_single_apply, mul_one,
    MonoidAlgebra.smul_single, smul_eq_mul]
  rw [← Equiv.sum_comp (Equiv.inv G)]
  simp only [Equiv.inv_apply, inv_inv]
  ext g
  simp [MonoidAlgebra.coeff_sum]

/-- Second copairing identity for the group algebra, with pairs `(g, g⁻¹)`. -/
theorem groupForm_right (a : MonoidAlgebra R G) :
    ∑ g : G, groupForm R G (MonoidAlgebra.single g⁻¹ 1 * a) • MonoidAlgebra.single g (1 : R) =
      a := by
  simp only [groupForm_apply, MonoidAlgebra.coeff_single_mul_apply, one_mul, mul_one,
    MonoidAlgebra.smul_single, smul_eq_mul, inv_inv]
  ext g
  simp [MonoidAlgebra.coeff_sum]

/-- The coalgebra structure on the group algebra of a finite group whose counit is the coefficient
of the identity and whose coproduct is `a ↦ ∑ g, (a * g) ⊗ g⁻¹`. -/
@[reducible]
noncomputable def groupCoalgebra : Coalgebra R (MonoidAlgebra R G) :=
  coalgebraOfCopairing (groupForm R G) Finset.univ (fun g => MonoidAlgebra.single g 1)
    (fun g => MonoidAlgebra.single g⁻¹ 1) (groupForm_left R G) (groupForm_right R G)

end GroupAlgebra

section Matrix

variable (R : Type*) (n : Type*) [CommSemiring R] [Fintype n] [DecidableEq n]

/-- First copairing identity for the matrix algebra with its trace, with pairs
`(E i j, E j i)` of matrix units. -/
theorem matrixTrace_left (a : Matrix n n R) :
    ∑ p : n × n, Matrix.traceLinearMap n R R (a * Matrix.single p.1 p.2 1) •
      Matrix.single p.2 p.1 (1 : R) = a := by
  simp only [Matrix.traceLinearMap_apply, Matrix.trace_mul_single, MulOpposite.op_one, one_smul,
    Matrix.smul_single, smul_eq_mul, mul_one]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  exact (Matrix.matrix_eq_sum_single a).symm

/-- Second copairing identity for the matrix algebra with its trace. -/
theorem matrixTrace_right (a : Matrix n n R) :
    ∑ p : n × n, Matrix.traceLinearMap n R R (Matrix.single p.2 p.1 1 * a) •
      Matrix.single p.1 p.2 (1 : R) = a := by
  simp only [Matrix.traceLinearMap_apply, Matrix.trace_single_mul, Matrix.smul_single,
    smul_eq_mul, mul_one, one_mul]
  rw [Fintype.sum_prod_type]
  exact (Matrix.matrix_eq_sum_single a).symm

/-- The coalgebra structure on the matrix algebra whose counit is the trace and whose coproduct
is `a ↦ ∑ i j, (a * E i j) ⊗ E j i`. -/
@[reducible]
noncomputable def matrixCoalgebra : Coalgebra R (Matrix n n R) :=
  coalgebraOfCopairing (Matrix.traceLinearMap n R R) Finset.univ
    (fun p : n × n => Matrix.single p.1 p.2 1) (fun p : n × n => Matrix.single p.2 p.1 1)
    (matrixTrace_left R n) (matrixTrace_right R n)

/-- The coalgebra structure on the matrix algebra whose counit is the twisted trace
`a ↦ tr (a * u)`, for an invertible matrix `u`; its coproduct is
`a ↦ ∑ i j, (a * E i j * u⁻¹) ⊗ E j i`. -/
@[reducible]
noncomputable def twistedMatrixCoalgebra (u : (Matrix n n R)ˣ) : Coalgebra R (Matrix n n R) :=
  coalgebraOfCopairing (Matrix.traceLinearMap n R R ∘ₗ LinearMap.mulRight R (u : Matrix n n R))
    Finset.univ (fun p : n × n => Matrix.single p.1 p.2 1 * (↑u⁻¹ : Matrix n n R))
    (fun p : n × n => Matrix.single p.2 p.1 1)
    (twist_left _ _ _ _ (matrixTrace_left R n) u) (twist_right _ _ _ _ (matrixTrace_right R n) u)

end Matrix

section DualNumber

variable (R : Type*) [CommSemiring R]

/-- The linear form on the dual numbers `R[ε]` that reads off the coefficient of `ε`. -/
def dualNumberForm : DualNumber R →ₗ[R] R := TrivSqZeroExt.sndHom R R

/-- `dualNumberForm` is the coefficient of `ε`. -/
theorem dualNumberForm_apply (a : DualNumber R) : dualNumberForm R a = a.snd := rfl

/-- The family `1, ε` of dual numbers. -/
def dualNumberLeft : Fin 2 → DualNumber R := ![1, DualNumber.eps]

/-- The family `ε, 1` of dual numbers. -/
def dualNumberRight : Fin 2 → DualNumber R := ![DualNumber.eps, 1]

/-- First copairing identity for the dual numbers, with pairs `(1, ε)`, `(ε, 1)`. -/
theorem dualNumber_left (a : DualNumber R) :
    ∑ i : Fin 2, dualNumberForm R (a * dualNumberLeft R i) • dualNumberRight R i = a := by
  ext <;> simp [Fin.sum_univ_two, dualNumberForm_apply, dualNumberLeft, dualNumberRight]

/-- Second copairing identity for the dual numbers. -/
theorem dualNumber_right (a : DualNumber R) :
    ∑ i : Fin 2, dualNumberForm R (dualNumberRight R i * a) • dualNumberLeft R i = a := by
  ext <;> simp [Fin.sum_univ_two, dualNumberForm_apply, dualNumberLeft, dualNumberRight]

/-- The coalgebra structure on the dual numbers whose counit is the coefficient of `ε` and whose
coproduct sends `1` to `1 ⊗ ε + ε ⊗ 1` and `ε` to `ε ⊗ ε`. -/
@[reducible]
noncomputable def dualNumberCoalgebra : Coalgebra R (DualNumber R) :=
  coalgebraOfCopairing (dualNumberForm R) Finset.univ (dualNumberLeft R) (dualNumberRight R)
    (dualNumber_left R) (dualNumber_right R)

end DualNumber

section Weighted

variable (R : Type*) [CommSemiring R] {ι : Type*} [Fintype ι] (θ : ι → Rˣ)

/-- The linear form `a ↦ ∑ i, θ i * a i` on the algebra `ι → R` of functions on a finite set,
for a family `θ` of units: the weighted sum of the values. -/
def weightedForm : (ι → R) →ₗ[R] R := ∑ i, (θ i : R) • LinearMap.proj i

/-- `weightedForm` is the weighted sum of the values. -/
theorem weightedForm_apply (a : ι → R) : weightedForm R θ a = ∑ i, (θ i : R) * a i := by
  simp [weightedForm]

variable [DecidableEq ι]

/-- First copairing identity for the functions on a finite set with the weighted sum, with pairs
`(θ i⁻¹ • e i, e i)` of multiples of the indicator functions. -/
theorem weighted_left (a : ι → R) :
    ∑ i, weightedForm R θ (a * Pi.single i (↑(θ i)⁻¹ : R)) • (Pi.single i 1 : ι → R) = a := by
  funext j
  simp only [weightedForm_apply, Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, Pi.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  rw [mul_comm (a j), Units.mul_inv_cancel_left]

/-- Second copairing identity for the functions on a finite set with the weighted sum. -/
theorem weighted_right (a : ι → R) :
    ∑ i, weightedForm R θ (Pi.single i 1 * a) • (Pi.single i (↑(θ i)⁻¹ : R) : ι → R) = a := by
  funext j
  simp only [weightedForm_apply, Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, Pi.single_apply,
    smul_eq_mul, mul_ite, ite_mul, one_mul, zero_mul, mul_zero, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [mul_comm (θ j : R), mul_assoc, Units.mul_inv, mul_one]

/-- The coalgebra structure on the functions on a finite set whose counit is the weighted sum
`a ↦ ∑ i, θ i * a i` and whose coproduct sends the indicator function `e i` to
`θ i⁻¹ • (e i ⊗ e i)`. -/
@[reducible]
noncomputable def weightedCoalgebra : Coalgebra R (ι → R) :=
  coalgebraOfCopairing (weightedForm R θ) Finset.univ (fun i => Pi.single i (↑(θ i)⁻¹ : R))
    (fun i => Pi.single i 1) (weighted_left R θ) (weighted_right R θ)

/-- The weighted coproduct of the indicator function `e i` is `θ i⁻¹ • (e i ⊗ e i)`. -/
theorem weightedCoalgebra_comul_single (i : ι) :
    (weightedCoalgebra R θ).comul (Pi.single i 1) =
      (↑(θ i)⁻¹ : R) • ((Pi.single i 1 : ι → R) ⊗ₜ[R] (Pi.single i 1 : ι → R)) := by
  refine (copairingComul_apply _ _ _ _).trans ?_
  rw [Finset.sum_eq_single i]
  · rw [← Pi.single_mul, one_mul, TensorProduct.smul_tmul', ← Pi.single_smul, smul_eq_mul,
      mul_one]
  · intro j _ hj
    have h0 : (Pi.single i 1 : ι → R) * Pi.single j (↑(θ j)⁻¹ : R) = 0 := by
      funext l
      by_cases hl : l = i
      · rw [Pi.mul_apply, hl, Pi.single_eq_of_ne (Ne.symm hj), mul_zero, Pi.zero_apply]
      · rw [Pi.mul_apply, Pi.single_eq_of_ne hl, zero_mul, Pi.zero_apply]
    rw [h0, TensorProduct.zero_tmul]
  · intro h
    exact absurd (Finset.mem_univ i) h

end Weighted

end Frobenius
