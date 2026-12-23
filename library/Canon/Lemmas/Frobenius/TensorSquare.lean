/-
Elements of the tensor square of an algebra: centrality, products, transport, averaging, examples.
-/
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.GroupWithZero.Pi
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Elements of the tensor square of an algebra

Let `A` be an algebra over a commutative ring `k`.  This file collects computations with elements
`e` of `A ⊗[k] A`, mostly around the identity `(w ⊗ 1) * e = e * (1 ⊗ w)` for all `w` and the
product `∑ xᵢ yᵢ` of `e = ∑ xᵢ ⊗ yᵢ`.  Everything is stated as plain equations over Mathlib.

* Matrix algebras: the tensors `∑ᵢⱼ Eᵢⱼ ⊗ Eⱼᵢ` and `∑ᵢ Eᵢₐ ⊗ Eₐᵢ`, and contractions against the
  trace and against twisted traces.
* The product algebra `k × k`: the tensor `1 ⊗ 1`.
* Finite products of algebras: `Frobenius.piTensor`.
* Change of algebra and of base ring: `Frobenius.tensorTower`; descent along a base ring
  extension with a linear retraction: `Frobenius.descend`.
* Averaging a linear retraction against a tensor: `Frobenius.exists_linear_retraction`.
* The dual numbers: the tensor `1 ⊗ ε + ε ⊗ 1`, and a product obstruction.
* Algebras with surjective structure map; `ZMod n` is not a projective `ℤ`-module.
-/

open scoped TensorProduct

namespace Frobenius

/-!
## Elementary matrices in `Matrix n n k ⊗[k] Matrix n n k`

Computations with the tensors `∑ᵢⱼ Eᵢⱼ ⊗ Eⱼᵢ` and `∑ᵢ Eᵢₐ ⊗ Eₐᵢ` of the tensor square of a matrix
algebra over a commutative ring `k`, where `Eᵢⱼ` is the matrix with a single entry `1` in position
`(i, j)`: how they multiply with `w ⊗ 1` and `1 ⊗ w`, and their contractions against the trace
and against the twisted trace `x ↦ tr (d * x)`.

These are the computations behind the statement that a matrix algebra is a separable symmetric
Frobenius algebra; they are stated here as plain equations.
-/

namespace MatrixWitness

variable (k : Type*) [CommRing k] (n : Type*) [Fintype n] [DecidableEq n]

/-- The element `∑ᵢⱼ Eᵢⱼ ⊗ Eⱼᵢ` of `Matrix n n k ⊗[k] Matrix n n k`, where `Eᵢⱼ` is the matrix
with a single entry `1` in position `(i, j)`. -/
noncomputable def copairing : Matrix n n k ⊗[k] Matrix n n k :=
  ∑ i : n, ∑ j : n, Matrix.single i j (1 : k) ⊗ₜ[k] Matrix.single j i (1 : k)

/-- The element `∑ᵢ Eᵢₐ ⊗ Eₐᵢ` of `Matrix n n k ⊗[k] Matrix n n k`. -/
noncomputable def sepElement (a : n) : Matrix n n k ⊗[k] Matrix n n k :=
  ∑ i : n, Matrix.single i a (1 : k) ⊗ₜ[k] Matrix.single a i (1 : k)

variable {k n}

/-- Left multiplication of `∑ᵢⱼ Eᵢⱼ ⊗ Eⱼᵢ` by `E_ab(x) ⊗ 1`. -/
theorem single_tmul_one_mul_copairing (a b : n) (x : k) :
    (Matrix.single a b x ⊗ₜ[k] (1 : Matrix n n k)) * copairing k n =
      ∑ j : n, Matrix.single a j x ⊗ₜ[k] Matrix.single j b (1 : k) := by
  classical
  unfold copairing
  rw [Finset.mul_sum, Finset.sum_eq_single b]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul, Matrix.single_mul_single_same, mul_one, one_mul]
  · intro i _ hi
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul, Matrix.single_mul_single_of_ne (h := Ne.symm hi),
      TensorProduct.zero_tmul]
  · intro h
    exact absurd (Finset.mem_univ b) h

/-- Right multiplication of `∑ᵢⱼ Eᵢⱼ ⊗ Eⱼᵢ` by `1 ⊗ E_ab(x)`. -/
theorem copairing_mul_one_tmul_single (a b : n) (x : k) :
    copairing k n * ((1 : Matrix n n k) ⊗ₜ[k] Matrix.single a b x) =
      ∑ j : n, Matrix.single a j (1 : k) ⊗ₜ[k] Matrix.single j b x := by
  classical
  unfold copairing
  rw [Finset.sum_mul, Finset.sum_eq_single a]
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul, Matrix.single_mul_single_same, mul_one, one_mul]
  · intro i _ hi
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul, Matrix.single_mul_single_of_ne (h := hi),
      TensorProduct.tmul_zero]
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- Right multiplication of `∑ᵢⱼ Eᵢⱼ ⊗ Eⱼᵢ` by `E_ab(x) ⊗ 1`. -/
theorem copairing_mul_single_tmul_one (a b : n) (x : k) :
    copairing k n * (Matrix.single a b x ⊗ₜ[k] (1 : Matrix n n k)) =
      ∑ i : n, Matrix.single i b x ⊗ₜ[k] Matrix.single a i (1 : k) := by
  classical
  unfold copairing
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, Finset.sum_eq_single a]
  · rw [Algebra.TensorProduct.tmul_mul_tmul, Matrix.single_mul_single_same, mul_one, one_mul]
  · intro j _ hj
    rw [Algebra.TensorProduct.tmul_mul_tmul, Matrix.single_mul_single_of_ne (h := hj),
      TensorProduct.zero_tmul]
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- Left multiplication of `∑ᵢⱼ Eᵢⱼ ⊗ Eⱼᵢ` by `1 ⊗ E_ab(x)`. -/
theorem one_tmul_single_mul_copairing (a b : n) (x : k) :
    ((1 : Matrix n n k) ⊗ₜ[k] Matrix.single a b x) * copairing k n =
      ∑ i : n, Matrix.single i b (1 : k) ⊗ₜ[k] Matrix.single a i x := by
  classical
  unfold copairing
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single b]
  · rw [Algebra.TensorProduct.tmul_mul_tmul, Matrix.single_mul_single_same, mul_one, one_mul]
  · intro j _ hj
    rw [Algebra.TensorProduct.tmul_mul_tmul, Matrix.single_mul_single_of_ne (h := Ne.symm hj),
      TensorProduct.tmul_zero]
  · intro h
    exact absurd (Finset.mem_univ b) h

omit [Fintype n] in
/-- A scalar can be moved across the tensor sign between two elementary matrices. -/
theorem single_tmul_single_comm (a b c d : n) (x : k) :
    Matrix.single a b x ⊗ₜ[k] Matrix.single c d (1 : k) =
      Matrix.single a b (1 : k) ⊗ₜ[k] Matrix.single c d x := by
  have h1 : Matrix.single a b x = x • Matrix.single a b (1 : k) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  have h2 : Matrix.single c d x = x • Matrix.single c d (1 : k) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [h1, h2, TensorProduct.smul_tmul]

/-- The element `∑ᵢⱼ Eᵢⱼ ⊗ Eⱼᵢ` is central: `(w ⊗ 1) * e = e * (1 ⊗ w)`. -/
theorem copairing_central (w : Matrix n n k) :
    (w ⊗ₜ[k] (1 : Matrix n n k)) * copairing k n =
      copairing k n * ((1 : Matrix n n k) ⊗ₜ[k] w) := by
  induction w using Matrix.induction_on' with
  | h_zero => simp
  | h_add p q hp hq =>
    rw [TensorProduct.add_tmul, add_mul, hp, hq, TensorProduct.tmul_add, mul_add]
  | h_std_basis a b x =>
    rw [single_tmul_one_mul_copairing, copairing_mul_one_tmul_single]
    exact Finset.sum_congr rfl fun j _ => single_tmul_single_comm a j j b x

/-- The element `∑ᵢⱼ Eᵢⱼ ⊗ Eⱼᵢ` commutes past the two tensor legs: `e * (z ⊗ 1) = (1 ⊗ z) * e`. -/
theorem copairing_mul_tmul_one (z : Matrix n n k) :
    copairing k n * (z ⊗ₜ[k] (1 : Matrix n n k)) = ((1 : Matrix n n k) ⊗ₜ[k] z) * copairing k n := by
  induction z using Matrix.induction_on' with
  | h_zero => simp
  | h_add p q hp hq =>
    rw [TensorProduct.add_tmul, mul_add, hp, hq, TensorProduct.tmul_add, add_mul]
  | h_std_basis a b x =>
    rw [copairing_mul_single_tmul_one, one_tmul_single_mul_copairing]
    exact Finset.sum_congr rfl fun i _ => single_tmul_single_comm i b a i x

/-- The element `∑ᵢⱼ Eᵢⱼ ⊗ Eⱼᵢ` is bicentral: `(w ⊗ 1) * e * (z ⊗ 1) = (1 ⊗ z) * e * (1 ⊗ w)`. -/
theorem copairing_bicentral (w z : Matrix n n k) :
    (w ⊗ₜ[k] (1 : Matrix n n k)) * copairing k n * (z ⊗ₜ[k] (1 : Matrix n n k)) =
      ((1 : Matrix n n k) ⊗ₜ[k] z) * copairing k n * ((1 : Matrix n n k) ⊗ₜ[k] w) := by
  calc (w ⊗ₜ[k] (1 : Matrix n n k)) * copairing k n * (z ⊗ₜ[k] (1 : Matrix n n k))
      = copairing k n * (((1 : Matrix n n k) ⊗ₜ[k] w) * (z ⊗ₜ[k] (1 : Matrix n n k))) := by
        rw [copairing_central w, mul_assoc]
    _ = copairing k n * ((z ⊗ₜ[k] (1 : Matrix n n k)) * ((1 : Matrix n n k) ⊗ₜ[k] w)) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          mul_one, one_mul, mul_one]
    _ = ((1 : Matrix n n k) ⊗ₜ[k] z) * copairing k n * ((1 : Matrix n n k) ⊗ₜ[k] w) := by
        rw [← mul_assoc, copairing_mul_tmul_one z]

/-- The identity matrix is the sum of the diagonal elementary matrices. -/
theorem sum_single_diag : ∑ i : n, Matrix.single i i (1 : k) = (1 : Matrix n n k) := by
  ext a b
  rw [Matrix.sum_apply]
  by_cases h : a = b
  · subst h
    rw [Finset.sum_eq_single a]
    · simp
    · intro i _ hi
      simp [hi]
    · intro h
      exact absurd (Finset.mem_univ a) h
  · rw [Matrix.one_apply_ne h]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Matrix.single_apply]
    split_ifs with h'
    · exact absurd (h'.1.symm.trans h'.2) h
    · rfl

/-- `∑ᵢⱼ tr(Eᵢⱼ) • Eⱼᵢ = 1`. -/
theorem lid_rTensor_trace_copairing :
    TensorProduct.lid k (Matrix n n k)
      ((Matrix.traceLinearMap n k k).rTensor (Matrix n n k) (copairing k n)) = 1 := by
  classical
  unfold copairing
  simp only [map_sum, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, Matrix.traceLinearMap_apply]
  rw [← sum_single_diag (k := k) (n := n)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [Matrix.trace_single_eq_same, one_smul]
  · intro j _ hj
    rw [Matrix.trace_single_eq_of_ne _ _ _ (Ne.symm hj), zero_smul]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- `∑ᵢⱼ tr(Eⱼᵢ) • Eᵢⱼ = 1`. -/
theorem rid_lTensor_trace_copairing :
    TensorProduct.rid k (Matrix n n k)
      ((Matrix.traceLinearMap n k k).lTensor (Matrix n n k) (copairing k n)) = 1 := by
  classical
  unfold copairing
  simp only [map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, Matrix.traceLinearMap_apply]
  rw [← sum_single_diag (k := k) (n := n)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [Matrix.trace_single_eq_same, one_smul]
  · intro j _ hj
    rw [Matrix.trace_single_eq_of_ne _ _ _ hj, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- The element `∑ᵢ Eᵢₐ ⊗ Eₐᵢ` is central: `(w ⊗ 1) * e = e * (1 ⊗ w)`. -/
theorem sepElement_central (a : n) (w : Matrix n n k) :
    (w ⊗ₜ[k] (1 : Matrix n n k)) * sepElement k n a =
      sepElement k n a * ((1 : Matrix n n k) ⊗ₜ[k] w) := by
  classical
  induction w using Matrix.induction_on' with
  | h_zero => simp
  | h_add p q hp hq =>
    rw [TensorProduct.add_tmul, add_mul, hp, hq, TensorProduct.tmul_add, mul_add]
  | h_std_basis c d x =>
    unfold sepElement
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single d, Finset.sum_eq_single c]
    · rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        Matrix.single_mul_single_same, Matrix.single_mul_single_same, mul_one, one_mul, mul_one,
        one_mul]
      exact single_tmul_single_comm c a a d x
    · intro i _ hi
      rw [Algebra.TensorProduct.tmul_mul_tmul, Matrix.single_mul_single_of_ne (h := hi),
        TensorProduct.tmul_zero]
    · intro h
      exact absurd (Finset.mem_univ c) h
    · intro i _ hi
      rw [Algebra.TensorProduct.tmul_mul_tmul, Matrix.single_mul_single_of_ne (h := Ne.symm hi),
        TensorProduct.zero_tmul]
    · intro h
      exact absurd (Finset.mem_univ d) h

/-- The multiplication map sends `∑ᵢ Eᵢₐ ⊗ Eₐᵢ` to the identity matrix. -/
theorem mul'_sepElement (a : n) :
    LinearMap.mul' k (Matrix n n k) (sepElement k n a) = 1 := by
  unfold sepElement
  simp only [map_sum, LinearMap.mul'_apply, Matrix.single_mul_single_same, mul_one]
  exact sum_single_diag

section Twisted

/-- The functional `x ↦ tr (d * x)` on square matrices. -/
def twistedTrace (d : Matrix n n k) : Matrix n n k →ₗ[k] k :=
  Matrix.traceLinearMap n k k ∘ₗ LinearMap.mulLeft k d

/-- The functional `twistedTrace d` sends `x` to `tr (d * x)`. -/
theorem twistedTrace_apply (d x : Matrix n n k) : twistedTrace d x = Matrix.trace (d * x) :=
  rfl

/-- The element `(∑ᵢⱼ Eᵢⱼ ⊗ Eⱼᵢ) * (c ⊗ 1) = ∑ᵢⱼ (Eᵢⱼ * c) ⊗ Eⱼᵢ`. -/
noncomputable def twistedCopairing (c : Matrix n n k) : Matrix n n k ⊗[k] Matrix n n k :=
  copairing k n * (c ⊗ₜ[k] (1 : Matrix n n k))

/-- The element `twistedCopairing c` written out as the sum `∑ᵢⱼ (Eᵢⱼ * c) ⊗ Eⱼᵢ`. -/
theorem twistedCopairing_eq_sum (c : Matrix n n k) :
    twistedCopairing c =
      ∑ i : n, ∑ j : n, (Matrix.single i j (1 : k) * c) ⊗ₜ[k] Matrix.single j i (1 : k) := by
  unfold twistedCopairing copairing
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]

/-- The element `∑ᵢⱼ (Eᵢⱼ * c) ⊗ Eⱼᵢ` is central, for every matrix `c`. -/
theorem twistedCopairing_central (c w : Matrix n n k) :
    (w ⊗ₜ[k] (1 : Matrix n n k)) * twistedCopairing c =
      twistedCopairing c * ((1 : Matrix n n k) ⊗ₜ[k] w) := by
  unfold twistedCopairing
  rw [← mul_assoc, copairing_central w, mul_assoc, mul_assoc,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
    one_mul, mul_one]

/-- For an invertible matrix `d`: `∑ᵢⱼ tr (d * (Eᵢⱼ * d⁻¹)) • Eⱼᵢ = 1`. -/
theorem lid_rTensor_twistedTrace_twistedCopairing (d : (Matrix n n k)ˣ) :
    TensorProduct.lid k (Matrix n n k)
      ((twistedTrace (d : Matrix n n k)).rTensor (Matrix n n k)
        (twistedCopairing ((d⁻¹ : (Matrix n n k)ˣ) : Matrix n n k))) = 1 := by
  classical
  rw [twistedCopairing_eq_sum]
  simp only [map_sum, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, twistedTrace_apply]
  rw [← sum_single_diag (k := k) (n := n)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [← Matrix.mul_assoc, Matrix.trace_units_conj, Matrix.trace_single_eq_same, one_smul]
  · intro j _ hj
    rw [← Matrix.mul_assoc, Matrix.trace_units_conj,
      Matrix.trace_single_eq_of_ne _ _ _ (Ne.symm hj), zero_smul]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- For an invertible matrix `d`: `∑ᵢⱼ tr (d * Eⱼᵢ) • (Eᵢⱼ * d⁻¹) = 1`. -/
theorem rid_lTensor_twistedTrace_twistedCopairing (d : (Matrix n n k)ˣ) :
    TensorProduct.rid k (Matrix n n k)
      ((twistedTrace (d : Matrix n n k)).lTensor (Matrix n n k)
        (twistedCopairing ((d⁻¹ : (Matrix n n k)ˣ) : Matrix n n k))) = 1 := by
  classical
  rw [twistedCopairing_eq_sum]
  simp only [map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, twistedTrace_apply]
  have key : ∀ i j : n, Matrix.trace ((d : Matrix n n k) * Matrix.single j i (1 : k)) •
      (Matrix.single i j (1 : k) * ((d⁻¹ : (Matrix n n k)ˣ) : Matrix n n k)) =
      Matrix.single i j ((d : Matrix n n k) i j) * ((d⁻¹ : (Matrix n n k)ˣ) : Matrix n n k) := by
    intro i j
    rw [Matrix.trace_mul_single, ← Matrix.smul_mul, Matrix.smul_single]
    simp
  simp only [key]
  simp only [← Finset.sum_mul]
  rw [← Matrix.matrix_eq_sum_single, Units.mul_inv]

/-- The upper unitriangular `2 × 2` matrix `!![1, 1; 0, 1]` as a unit. -/
def shear (k : Type*) [CommRing k] : (Matrix (Fin 2) (Fin 2) k)ˣ where
  val := !![1, 1; 0, 1]
  inv := !![1, -1; 0, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The functional `x ↦ tr (!![1, 1; 0, 1] * x)` is `x ↦ x 0 0 + x 1 0 + x 1 1`. -/
theorem twistedTrace_shear_apply (x : Matrix (Fin 2) (Fin 2) k) :
    twistedTrace ((shear k : (Matrix (Fin 2) (Fin 2) k)ˣ) : Matrix (Fin 2) (Fin 2) k) x =
      x 0 0 + x 1 0 + x 1 1 := by
  rw [twistedTrace_apply]
  simp [shear, Matrix.trace, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- The functional `x ↦ tr (!![1, 1; 0, 1] * x)` is not trace-like over a nontrivial ring:
it takes the value `1` on `E₁₀ * E₀₀` and `0` on `E₀₀ * E₁₀`. -/
theorem twistedTrace_shear_not_symmetric [Nontrivial k] :
    ¬ ∀ x y : Matrix (Fin 2) (Fin 2) k,
      twistedTrace ((shear k : (Matrix (Fin 2) (Fin 2) k)ˣ) : Matrix (Fin 2) (Fin 2) k) (x * y) =
        twistedTrace ((shear k : (Matrix (Fin 2) (Fin 2) k)ˣ) : Matrix (Fin 2) (Fin 2) k) (y * x) := by
  intro h
  have h' := h (Matrix.single 1 0 1) (Matrix.single 0 0 1)
  rw [twistedTrace_shear_apply, twistedTrace_shear_apply] at h'
  simp [Matrix.mul_apply, Matrix.single_apply] at h'

end Twisted

end MatrixWitness

/-!
## The tensor `1 ⊗ 1` of `(k × k) ⊗[k] (k × k)`

For the functional `fst` on the product algebra `k × k`, the tensor `1 ⊗ 1` satisfies
`fst(1) • 1 = 1` on both sides, but `(1, 0) ⊗ 1 ≠ 1 ⊗ (1, 0)` when `k` is nontrivial, so `1 ⊗ 1`
does not satisfy `(w ⊗ 1) * e = e * (1 ⊗ w)` for all `w`.
-/

namespace ProdWitness

variable (k : Type*) [CommRing k]

/-- `fst(1) • 1 = 1` in `k × k`, contracting the first leg of `1 ⊗ 1`. -/
theorem lid_rTensor_fst_one_tmul_one :
    TensorProduct.lid k (k × k)
      ((LinearMap.fst k k k).rTensor (k × k) ((1 : k × k) ⊗ₜ[k] (1 : k × k))) = 1 := by
  simp

/-- `fst(1) • 1 = 1` in `k × k`, contracting the second leg of `1 ⊗ 1`. -/
theorem rid_lTensor_fst_one_tmul_one :
    TensorProduct.rid k (k × k)
      ((LinearMap.fst k k k).lTensor (k × k) ((1 : k × k) ⊗ₜ[k] (1 : k × k))) = 1 := by
  simp

/-- The linear functional `x ⊗ y ↦ fst x * snd y` on `(k × k) ⊗ (k × k)`. -/
noncomputable def fstSnd : (k × k) ⊗[k] (k × k) →ₗ[k] k :=
  LinearMap.mul' k k ∘ₗ TensorProduct.map (LinearMap.fst k k k) (LinearMap.snd k k k)

/-- In `(k × k) ⊗ (k × k)` over a nontrivial ring, `(1, 0) ⊗ 1 ≠ 1 ⊗ (1, 0)`. -/
theorem tmul_one_ne_one_tmul [Nontrivial k] :
    ((1, 0) : k × k) ⊗ₜ[k] (1 : k × k) ≠ (1 : k × k) ⊗ₜ[k] ((1, 0) : k × k) := by
  intro h
  have h' := congrArg (fstSnd k) h
  simp [fstSnd] at h'

/-- Over a nontrivial ring the tensor `1 ⊗ 1` of `(k × k) ⊗ (k × k)` fails
`(w ⊗ 1) * e = e * (1 ⊗ w)` at `w = (1, 0)`. -/
theorem one_tmul_one_not_central [Nontrivial k] :
    ¬ ∀ w : k × k, (w ⊗ₜ[k] (1 : k × k)) * ((1 : k × k) ⊗ₜ[k] (1 : k × k)) =
      ((1 : k × k) ⊗ₜ[k] (1 : k × k)) * ((1 : k × k) ⊗ₜ[k] w) := by
  intro h
  have h' := h ((1, 0) : k × k)
  rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one,
    one_mul] at h'
  exact tmul_one_ne_one_tmul k h'

end ProdWitness

/-!
## The tensor square of a finite product of algebras

Elements `e i` of `A i ⊗[k] A i` assemble to an element `piTensor e` of the tensor square of the
product algebra `Π i, A i`.  If every `e i` satisfies `(w ⊗ 1) * e i = e i * (1 ⊗ w)` then so
does `piTensor e`, and if every `e i` multiplies to `1` then so does `piTensor e`.
-/

section Pi

variable {k ι : Type*} [CommRing k] [DecidableEq ι] {A : ι → Type*}
  [∀ i, Ring (A i)] [∀ i, Algebra k (A i)]

/-- Left multiplication by `w ⊗ 1` on the image of the `i`-th factor only sees `w i`. -/
theorem tmul_one_mul_map_single (i : ι) (w : Π i, A i) (t : A i ⊗[k] A i) :
    (w ⊗ₜ[k] (1 : Π i, A i)) *
        TensorProduct.map (LinearMap.single k A i) (LinearMap.single k A i) t =
      TensorProduct.map (LinearMap.single k A i) (LinearMap.single k A i)
        ((w i ⊗ₜ[k] (1 : A i)) * t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    simp only [TensorProduct.map_tmul, LinearMap.coe_single, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, ← Pi.single_mul_right]
  | add x y hx hy => simp only [mul_add, map_add, hx, hy]

/-- Right multiplication by `1 ⊗ w` on the image of the `i`-th factor only sees `w i`. -/
theorem map_single_mul_one_tmul (i : ι) (w : Π i, A i) (t : A i ⊗[k] A i) :
    TensorProduct.map (LinearMap.single k A i) (LinearMap.single k A i) t *
        ((1 : Π i, A i) ⊗ₜ[k] w) =
      TensorProduct.map (LinearMap.single k A i) (LinearMap.single k A i)
        (t * ((1 : A i) ⊗ₜ[k] w i)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    simp only [TensorProduct.map_tmul, LinearMap.coe_single, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, ← Pi.single_mul_left]
  | add x y hx hy => simp only [add_mul, map_add, hx, hy]

/-- The multiplication map on the image of the `i`-th factor. -/
theorem mul'_map_single (i : ι) (t : A i ⊗[k] A i) :
    LinearMap.mul' k (Π i, A i)
        (TensorProduct.map (LinearMap.single k A i) (LinearMap.single k A i) t) =
      Pi.single i (LinearMap.mul' k (A i) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [Pi.single_mul]
  | add x y hx hy => simp only [map_add, hx, hy, Pi.single_add]

variable [Fintype ι]

/-- The element of `(Π i, A i) ⊗ (Π i, A i)` assembled from elements `e i` of `A i ⊗ A i`:
the sum of their images under the inclusions of the factors. -/
noncomputable def piTensor (e : ∀ i, A i ⊗[k] A i) : (Π i, A i) ⊗[k] (Π i, A i) :=
  ∑ i, TensorProduct.map (LinearMap.single k A i) (LinearMap.single k A i) (e i)

/-- If every `e i` satisfies `(w ⊗ 1) * e i = e i * (1 ⊗ w)` in `A i ⊗ A i`, then `piTensor e`
satisfies the same identity in the tensor square of the product algebra. -/
theorem piTensor_central {e : ∀ i, A i ⊗[k] A i}
    (he : ∀ i (w : A i), (w ⊗ₜ[k] (1 : A i)) * e i = e i * ((1 : A i) ⊗ₜ[k] w))
    (w : Π i, A i) :
    (w ⊗ₜ[k] (1 : Π i, A i)) * piTensor e = piTensor e * ((1 : Π i, A i) ⊗ₜ[k] w) := by
  simp only [piTensor, Finset.mul_sum, Finset.sum_mul, tmul_one_mul_map_single,
    map_single_mul_one_tmul, he]

/-- If every `e i` multiplies to `1`, then so does `piTensor e`. -/
theorem mul'_piTensor {e : ∀ i, A i ⊗[k] A i} (he : ∀ i, LinearMap.mul' k (A i) (e i) = 1) :
    LinearMap.mul' k (Π i, A i) (piTensor e) = 1 := by
  simp only [piTensor, map_sum, mul'_map_single, he]
  exact Finset.univ_sum_single (1 : Π i, A i)

end Pi

/-!
## Tensor squares under a change of algebra and of base ring

For an algebra map `φ : A → B` from a `k`-algebra to an algebra over a commutative `k`-algebra
`K`, the map `x ⊗ y ↦ φ x ⊗ φ y` from `A ⊗[k] A` to `B ⊗[K] B` preserves the identity
`(w ⊗ 1) * e = e * (1 ⊗ w)` as soon as `B` is spanned over `K` by the image of `φ`, and it
intertwines the multiplication maps.  Two cases: a surjective algebra map (`K = k`), and the
base change `A → K ⊗[k] A`.
-/

section Tower

variable {k A B : Type*} (K : Type*) [CommRing k] [CommRing K] [Algebra k K] [Ring A]
  [Algebra k A] [Ring B] [Algebra k B] [Algebra K B] [IsScalarTower k K B]

/-- The algebra map `A ⊗[k] A → B ⊗[K] B` sending `x ⊗ y` to `φ x ⊗ φ y`, for an algebra map
`φ : A → B` into an algebra over a commutative `k`-algebra `K`. -/
noncomputable def tensorTower (φ : A →ₐ[k] B) : A ⊗[k] A →ₐ[k] B ⊗[K] B :=
  (Algebra.TensorProduct.mapOfCompatibleSMul K k k B B).comp (Algebra.TensorProduct.map φ φ)

/-- The value of `tensorTower K φ` on a pure tensor. -/
@[simp]
theorem tensorTower_tmul (φ : A →ₐ[k] B) (x y : A) :
    tensorTower K φ (x ⊗ₜ[k] y) = φ x ⊗ₜ[K] φ y := rfl

/-- If `B` is spanned over `K` by the image of `φ : A → B`, then `tensorTower K φ` sends an
element `e` with `(w ⊗ 1) * e = e * (1 ⊗ w)` for all `w : A` to an element with the same
property for all `w : B`. -/
theorem tensorTower_central (φ : A →ₐ[k] B) (hφ : Submodule.span K (Set.range φ) = ⊤)
    {e : A ⊗[k] A} (he : ∀ w : A, (w ⊗ₜ[k] (1 : A)) * e = e * ((1 : A) ⊗ₜ[k] w)) (w : B) :
    (w ⊗ₜ[K] (1 : B)) * tensorTower K φ e = tensorTower K φ e * ((1 : B) ⊗ₜ[K] w) := by
  have hw : w ∈ Submodule.span K (Set.range φ) := hφ ▸ Submodule.mem_top
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    have := congrArg (tensorTower K φ) (he a)
    simpa using this
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, add_mul, mul_add, hx, hy]
  | smul c x _ hx =>
    rw [← TensorProduct.smul_tmul', smul_mul_assoc, hx, TensorProduct.tmul_smul, mul_smul_comm]

/-- The multiplication map of `B` on the image of `tensorTower K φ` is `φ` applied to the
multiplication map of `A`. -/
theorem mul'_tensorTower (φ : A →ₐ[k] B) (e : A ⊗[k] A) :
    LinearMap.mul' K B (tensorTower K φ e) = φ (LinearMap.mul' k A e) := by
  induction e using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, hx, hy]

end Tower

section BaseChange

variable {k A : Type*} (K : Type*) [CommRing k] [CommRing K] [Algebra k K] [Ring A] [Algebra k A]

/-- The base change `K ⊗[k] A` is spanned over `K` by the elements `1 ⊗ a`. -/
theorem span_range_includeRight :
    Submodule.span K (Set.range (Algebra.TensorProduct.includeRight : A →ₐ[k] K ⊗[k] A)) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun t => ?_
  induction t using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | tmul c a =>
    have : c ⊗ₜ[k] a = c • ((1 : K) ⊗ₜ[k] a) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [this]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨a, rfl⟩)
  | add x y hx hy => exact Submodule.add_mem _ hx hy

end BaseChange

/-!
## Descent from `K ⊗ A` to `A`

Let `K` be a commutative `k`-algebra and `ρ : K → k` a `k`-linear map.  Under the identification
of the tensor square of `K ⊗[k] A` over `K` with `K ⊗[k] (A ⊗[k] A)`, applying `ρ` to the first
factor gives a `k`-linear map `descend ρ` to `A ⊗[k] A`.  It is compatible with multiplication
by elements of `A` on either side and with the multiplication maps, so when `ρ 1 = 1` it carries
an element `u` with `(w ⊗ 1) * u = u * (1 ⊗ w)` and product `1` to an element of `A ⊗[k] A` with
the same two properties.
-/

section Descent

variable {k K A : Type*} [CommRing k] [CommRing K] [Algebra k K] [Ring A] [Algebra k A]

/-- Every element of `(K ⊗ A) ⊗[K] (K ⊗ A)` is a sum of elements `(c ⊗ x) ⊗ (d ⊗ y)`. -/
theorem baseChange_tensor_induction {motive : (K ⊗[k] A) ⊗[K] (K ⊗[k] A) → Prop}
    (zero : motive 0)
    (tmul : ∀ (c d : K) (x y : A), motive ((c ⊗ₜ[k] x) ⊗ₜ[K] (d ⊗ₜ[k] y)))
    (add : ∀ s t, motive s → motive t → motive (s + t)) (t : (K ⊗[k] A) ⊗[K] (K ⊗[k] A)) :
    motive t := by
  induction t using TensorProduct.induction_on with
  | zero => exact zero
  | tmul b b' =>
    induction b using TensorProduct.induction_on with
    | zero => rw [TensorProduct.zero_tmul]; exact zero
    | tmul c x =>
      induction b' using TensorProduct.induction_on with
      | zero => rw [TensorProduct.tmul_zero]; exact zero
      | tmul d y => exact tmul c d x y
      | add p q hp hq => rw [TensorProduct.tmul_add]; exact add _ _ hp hq
    | add p q hp hq => rw [TensorProduct.add_tmul]; exact add _ _ hp hq
  | add s t hs ht => exact add _ _ hs ht

/-- The `k`-linear map `(K ⊗ A) ⊗[K] (K ⊗ A) → A ⊗ A` obtained from a `k`-linear functional
`ρ` on `K`: it sends `(c ⊗ x) ⊗ (d ⊗ y)` to `ρ (c * d) • (x ⊗ y)`. -/
noncomputable def descend (ρ : K →ₗ[k] k) : (K ⊗[k] A) ⊗[K] (K ⊗[k] A) →ₗ[k] A ⊗[k] A :=
  (TensorProduct.lid k (A ⊗[k] A)).toLinearMap ∘ₗ ρ.rTensor (A ⊗[k] A) ∘ₗ
    ((TensorProduct.AlgebraTensorModule.distribBaseChange k K A A).symm.restrictScalars
      k).toLinearMap

/-- The value of `descend ρ` on `(c ⊗ x) ⊗ (d ⊗ y)`. -/
theorem descend_tmul (ρ : K →ₗ[k] k) (c d : K) (x y : A) :
    descend ρ ((c ⊗ₜ[k] x) ⊗ₜ[K] (d ⊗ₜ[k] y)) = ρ (c * d) • (x ⊗ₜ[k] y) := by
  simp [descend]

/-- `descend ρ` turns left multiplication by `(1 ⊗ a) ⊗ 1` into left multiplication by
`a ⊗ 1`. -/
theorem descend_tmul_one_mul (ρ : K →ₗ[k] k) (a : A) (t : (K ⊗[k] A) ⊗[K] (K ⊗[k] A)) :
    descend ρ ((((1 : K) ⊗ₜ[k] a) ⊗ₜ[K] (1 : K ⊗[k] A)) * t) =
      (a ⊗ₜ[k] (1 : A)) * descend ρ t := by
  induction t using baseChange_tensor_induction with
  | zero => simp
  | tmul c d x y =>
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, descend_tmul, mul_smul_comm]
  | add s t hs ht => simp only [mul_add, map_add, hs, ht]

/-- `descend ρ` turns right multiplication by `1 ⊗ (1 ⊗ a)` into right multiplication by
`1 ⊗ a`. -/
theorem descend_mul_one_tmul (ρ : K →ₗ[k] k) (a : A) (t : (K ⊗[k] A) ⊗[K] (K ⊗[k] A)) :
    descend ρ (t * ((1 : K ⊗[k] A) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] a))) =
      descend ρ t * ((1 : A) ⊗ₜ[k] a) := by
  induction t using baseChange_tensor_induction with
  | zero => simp
  | tmul c d x y =>
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, descend_tmul, smul_mul_assoc]
  | add s t hs ht => simp only [add_mul, map_add, hs, ht]

/-- The multiplication map of `A` on `descend ρ t` is `ρ ⊗ id` applied to the product of `t`
in `K ⊗ A`. -/
theorem mul'_descend (ρ : K →ₗ[k] k) (t : (K ⊗[k] A) ⊗[K] (K ⊗[k] A)) :
    LinearMap.mul' k A (descend ρ t) =
      TensorProduct.lid k A (ρ.rTensor A (LinearMap.mul' K (K ⊗[k] A) t)) := by
  induction t using baseChange_tensor_induction with
  | zero => simp
  | tmul c d x y => simp [descend_tmul]
  | add s t hs ht => simp only [map_add, hs, ht]

/-- If `u` in the tensor square of `K ⊗ A` over `K` satisfies `(w ⊗ 1) * u = u * (1 ⊗ w)` for
all `w`, then `descend ρ u` satisfies the same identity in `A ⊗ A`. -/
theorem descend_central (ρ : K →ₗ[k] k) {u : (K ⊗[k] A) ⊗[K] (K ⊗[k] A)}
    (hu : ∀ w : K ⊗[k] A, (w ⊗ₜ[K] (1 : K ⊗[k] A)) * u = u * ((1 : K ⊗[k] A) ⊗ₜ[K] w))
    (a : A) :
    (a ⊗ₜ[k] (1 : A)) * descend ρ u = descend ρ u * ((1 : A) ⊗ₜ[k] a) := by
  rw [← descend_tmul_one_mul, hu, descend_mul_one_tmul]

/-- If `u` multiplies to `1` in `K ⊗ A` and `ρ 1 = 1`, then `descend ρ u` multiplies to `1`
in `A`. -/
theorem mul'_descend_eq_one (ρ : K →ₗ[k] k) (hρ : ρ 1 = 1)
    {u : (K ⊗[k] A) ⊗[K] (K ⊗[k] A)} (hu : LinearMap.mul' K (K ⊗[k] A) u = 1) :
    LinearMap.mul' k A (descend ρ u) = 1 := by
  rw [mul'_descend, hu, Algebra.TensorProduct.one_def]
  simp [hρ]

end Descent

/-!
## Averaging against a central tensor

Let `A` be an algebra over a commutative ring `k` and `M` an `A`-module.  For a `k`-linear
endomorphism `p` of `M` and a tensor `u = ∑ xᵢ ⊗ yᵢ` of `A ⊗[k] A`, the averaged endomorphism is
`m ↦ ∑ xᵢ • p (yᵢ • m)`.  If `(w ⊗ 1) * u = u * (1 ⊗ w)` for all `w`, it is `A`-linear; if
moreover `∑ xᵢ yᵢ = 1` and `p` is a projection onto an `A`-submodule `N`, it is an `A`-linear
retraction onto `N`.  Hence every `A`-submodule that is a `k`-linear direct summand is an
`A`-linear direct summand, and over a field every `A`-module is semisimple.
-/

section Averaging

variable {k A M : Type*} [CommRing k] [Ring A] [Algebra k A] [AddCommGroup M] [Module k M]
  [Module A M] [IsScalarTower k A M]

/-- For a `k`-linear endomorphism `p` of an `A`-module `M`, the `k`-linear map sending a tensor
`u = ∑ xᵢ ⊗ yᵢ` of `A ⊗[k] A` to the endomorphism `m ↦ ∑ xᵢ • p (yᵢ • m)`. -/
noncomputable def averaged (p : Module.End k M) : A ⊗[k] A →ₗ[k] Module.End k M :=
  TensorProduct.lift
    (LinearMap.mk₂ k (fun x y => Algebra.lsmul k k M x ∘ₗ p ∘ₗ Algebra.lsmul k k M y)
      (fun x x' y => by ext m; simp)
      (fun c x y => by ext m; simp)
      (fun x y y' => by ext m; simp)
      (fun c x y => by ext m; simp [smul_comm x c]))

/-- On a pure tensor, `averaged p (x ⊗ y)` is `m ↦ x • p (y • m)`. -/
@[simp]
theorem averaged_tmul (p : Module.End k M) (x y : A) (m : M) :
    averaged p (x ⊗ₜ[k] y) m = x • p (y • m) := by
  simp [averaged]

/-- `averaged p (u * (1 ⊗ a))` at `m` is `averaged p u` at `a • m`. -/
theorem averaged_mul_one_tmul (p : Module.End k M) (u : A ⊗[k] A) (a : A) (m : M) :
    averaged p (u * ((1 : A) ⊗ₜ[k] a)) m = averaged p u (a • m) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [mul_smul]
  | add u₁ u₂ h₁ h₂ => simp only [add_mul, map_add, LinearMap.add_apply, h₁, h₂]

/-- `averaged p ((a ⊗ 1) * u)` at `m` is `a • averaged p u m`. -/
theorem averaged_tmul_one_mul (p : Module.End k M) (u : A ⊗[k] A) (a : A) (m : M) :
    averaged p ((a ⊗ₜ[k] (1 : A)) * u) m = a • averaged p u m := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [mul_smul]
  | add u₁ u₂ h₁ h₂ => simp only [mul_add, map_add, LinearMap.add_apply, h₁, h₂, smul_add]

/-- If `p` takes its values in an `A`-submodule `N`, so does `averaged p u`. -/
theorem averaged_mem (p : Module.End k M) (N : Submodule A M) (hp : ∀ m, p m ∈ N)
    (u : A ⊗[k] A) (m : M) : averaged p u m ∈ N := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simpa using N.smul_mem x (hp _)
  | add u₁ u₂ h₁ h₂ => simpa using N.add_mem h₁ h₂

/-- If `p` fixes the elements of an `A`-submodule `N`, then `averaged p u` acts on `N` as the
product `∑ xᵢ yᵢ` of `u = ∑ xᵢ ⊗ yᵢ`. -/
theorem averaged_apply_of_mem (p : Module.End k M) (N : Submodule A M) (hp : ∀ n ∈ N, p n = n)
    (u : A ⊗[k] A) {n : M} (hn : n ∈ N) : averaged p u n = LinearMap.mul' k A u • n := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [hp _ (N.smul_mem y hn), mul_smul]
  | add u₁ u₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, add_smul]

/-- Averaging a `k`-linear retraction: let `u = ∑ xᵢ ⊗ yᵢ` satisfy `(w ⊗ 1) * u = u * (1 ⊗ w)`
for all `w` and `∑ xᵢ yᵢ = 1`.  If an `A`-submodule `N` of `M` is the image of a `k`-linear
projection `p`, then `m ↦ ∑ xᵢ • p (yᵢ • m)` is an `A`-linear retraction of `M` onto `N`. -/
theorem exists_linear_retraction {u : A ⊗[k] A}
    (hu : ∀ w : A, (w ⊗ₜ[k] (1 : A)) * u = u * ((1 : A) ⊗ₜ[k] w))
    (h1 : LinearMap.mul' k A u = 1) (N : Submodule A M) (p : Module.End k M)
    (hpN : ∀ m, p m ∈ N) (hp : ∀ n ∈ N, p n = n) :
    ∃ f : M →ₗ[A] N, ∀ n : N, f n = n := by
  let g : M →ₗ[A] M :=
    { toFun := averaged p u
      map_add' := fun m m' => map_add _ m m'
      map_smul' := fun a m => by
        rw [RingHom.id_apply, ← averaged_mul_one_tmul, ← hu a, averaged_tmul_one_mul] }
  refine ⟨g.codRestrict N (averaged_mem p N hpN u), fun n => Subtype.ext ?_⟩
  change averaged p u n = n
  rw [averaged_apply_of_mem p N hp u n.2, h1, one_smul]

/-- In the situation of `exists_linear_retraction`, the submodule `N` has a complement. -/
theorem exists_isCompl_of_central {u : A ⊗[k] A}
    (hu : ∀ w : A, (w ⊗ₜ[k] (1 : A)) * u = u * ((1 : A) ⊗ₜ[k] w))
    (h1 : LinearMap.mul' k A u = 1) (N : Submodule A M) (p : Module.End k M)
    (hpN : ∀ m, p m ∈ N) (hp : ∀ n ∈ N, p n = n) :
    ∃ Q : Submodule A M, IsCompl N Q := by
  obtain ⟨f, hf⟩ := exists_linear_retraction hu h1 N p hpN hp
  exact ⟨LinearMap.ker f, LinearMap.isCompl_of_proj hf⟩

end Averaging

section Field

variable {k A M : Type*} [Field k] [Ring A] [Algebra k A] [AddCommGroup M] [Module k M]
  [Module A M] [IsScalarTower k A M]

/-- Over a field `k`, if some `u = ∑ xᵢ ⊗ yᵢ` of `A ⊗[k] A` satisfies
`(w ⊗ 1) * u = u * (1 ⊗ w)` for all `w` and `∑ xᵢ yᵢ = 1`, then every `A`-module is
semisimple. -/
theorem isSemisimpleModule_of_central {u : A ⊗[k] A}
    (hu : ∀ w : A, (w ⊗ₜ[k] (1 : A)) * u = u * ((1 : A) ⊗ₜ[k] w))
    (h1 : LinearMap.mul' k A u = 1) : IsSemisimpleModule A M := by
  refine (isSemisimpleModule_iff A M).2 ⟨fun N => ?_⟩
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (N.restrictScalars k)
  refine exists_isCompl_of_central hu h1 N ((N.restrictScalars k).projection Q hQ)
    (fun m => ?_) (fun n hn => ?_)
  · rw [← Submodule.coe_projectionOnto_apply]
    exact ((N.restrictScalars k).projectionOnto Q hQ m).2
  · rw [← Submodule.coe_projectionOnto_apply,
      Submodule.projectionOnto_apply_of_mem_left hQ (x := n) hn]

end Field

/-!
## The tensor `1 ⊗ ε + ε ⊗ 1` of the dual numbers

Computations in `k[ε] ⊗[k] k[ε]` for the dual numbers `k[ε] = k ⊕ k ε`, `ε² = 0`: the tensor
`1 ⊗ ε + ε ⊗ 1` satisfies `(w ⊗ 1) * e = e * (1 ⊗ w)` and both its contractions against
`a + b ε ↦ b` are `1`.

For a general algebra `A` with an algebra map `π : A → k`, a functional `l` and an element `t`
such that `π t = 0` and `l (t * x) = π x`, every tensor `u = ∑ xᵢ ⊗ yᵢ` with
`(t ⊗ 1) * u = u * (1 ⊗ t)` has `π (∑ xᵢ yᵢ) = 0`; in particular `∑ xᵢ yᵢ ≠ 1` over a
nontrivial ring.  This applies to the dual numbers with `t = ε`.
-/

section Criterion

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

/-- The functional `x ⊗ y ↦ l x * π y` on `A ⊗ A`, for functionals `l` and `π` on `A`. -/
noncomputable def pairFunctional (l π : A →ₗ[k] k) : A ⊗[k] A →ₗ[k] k :=
  LinearMap.mul' k k ∘ₗ TensorProduct.map l π

/-- Let `π : A → k` be an algebra map, `l` a functional and `t` an element with
`l (t * x) = π x` for all `x`. Then `x ⊗ y ↦ l x * π y` sends `(t ⊗ 1) * u` to `π` of the
product of `u`. -/
theorem pairFunctional_tmul_one_mul (π : A →ₐ[k] k) (l : A →ₗ[k] k) (t : A)
    (h : ∀ x, l (t * x) = π x) (u : A ⊗[k] A) :
    pairFunctional l π.toLinearMap ((t ⊗ₜ[k] (1 : A)) * u) = π (LinearMap.mul' k A u) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [pairFunctional, h]
  | add u₁ u₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]

/-- If `π : A → k` is an algebra map with `π t = 0`, then `x ⊗ y ↦ l x * π y` vanishes on
`u * (1 ⊗ t)`. -/
theorem pairFunctional_mul_one_tmul (π : A →ₐ[k] k) (l : A →ₗ[k] k) (t : A)
    (h : π t = 0) (u : A ⊗[k] A) :
    pairFunctional l π.toLinearMap (u * ((1 : A) ⊗ₜ[k] t)) = 0 := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [pairFunctional, h]
  | add u₁ u₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂, add_zero]

/-- Let `π : A → k` be an algebra map, `l` a functional and `t` an element with `π t = 0` and
`l (t * x) = π x` for all `x`.  If `u = ∑ xᵢ ⊗ yᵢ` satisfies `(t ⊗ 1) * u = u * (1 ⊗ t)`, then
`π (∑ xᵢ yᵢ) = 0`. -/
theorem apply_mul'_eq_zero_of_augmentation (π : A →ₐ[k] k) (l : A →ₗ[k] k) (t : A)
    (h : ∀ x, l (t * x) = π x) (ht : π t = 0) {u : A ⊗[k] A}
    (hu : (t ⊗ₜ[k] (1 : A)) * u = u * ((1 : A) ⊗ₜ[k] t)) :
    π (LinearMap.mul' k A u) = 0 := by
  rw [← pairFunctional_tmul_one_mul π l t h, hu, pairFunctional_mul_one_tmul π l t ht]

/-- In the situation of `apply_mul'_eq_zero_of_augmentation`, over a nontrivial ring, the
product `∑ xᵢ yᵢ` of such a tensor is not `1`. -/
theorem mul'_ne_one_of_augmentation [Nontrivial k] (π : A →ₐ[k] k) (l : A →ₗ[k] k) (t : A)
    (h : ∀ x, l (t * x) = π x) (ht : π t = 0) {u : A ⊗[k] A}
    (hu : (t ⊗ₜ[k] (1 : A)) * u = u * ((1 : A) ⊗ₜ[k] t)) :
    LinearMap.mul' k A u ≠ 1 := by
  intro h1
  have key := apply_mul'_eq_zero_of_augmentation π l t h ht hu
  rw [h1, map_one] at key
  exact one_ne_zero key

end Criterion

section SquareZero

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

/-- If `t * t = 0` and every element of `A` is `a • 1 + b • t`, then `e = 1 ⊗ t + t ⊗ 1`
satisfies `(w ⊗ 1) * e = e * (1 ⊗ w)` for all `w`. -/
theorem one_tmul_add_tmul_one_central (t : A) (ht : t * t = 0)
    (hspan : ∀ w : A, ∃ a b : k, w = a • (1 : A) + b • t) (w : A) :
    (w ⊗ₜ[k] (1 : A)) * ((1 : A) ⊗ₜ[k] t + t ⊗ₜ[k] (1 : A)) =
      ((1 : A) ⊗ₜ[k] t + t ⊗ₜ[k] (1 : A)) * ((1 : A) ⊗ₜ[k] w) := by
  obtain ⟨a, b, rfl⟩ := hspan w
  simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, smul_mul_assoc,
    mul_smul_comm, ht, smul_zero, add_zero, TensorProduct.add_tmul, TensorProduct.tmul_add,
    TensorProduct.smul_tmul', TensorProduct.tmul_smul, TensorProduct.zero_tmul,
    TensorProduct.tmul_zero, zero_add]
  abel

end SquareZero

namespace DualNumberWitness

variable (k : Type*) [CommRing k]

/-- The functional `a + b ε ↦ b` on the dual numbers. -/
def coeffEps : DualNumber k →ₗ[k] k :=
  TrivSqZeroExt.sndHom k k

/-- The element `1 ⊗ ε + ε ⊗ 1` of `k[ε] ⊗ k[ε]`. -/
def copairing : DualNumber k ⊗[k] DualNumber k :=
  (1 : DualNumber k) ⊗ₜ[k] DualNumber.eps + DualNumber.eps ⊗ₜ[k] (1 : DualNumber k)

variable {k}

/-- Every dual number is `a • 1 + b • ε`. -/
theorem eq_smul_one_add_smul_eps (w : DualNumber k) :
    w = TrivSqZeroExt.fst w • (1 : DualNumber k) + TrivSqZeroExt.snd w • DualNumber.eps := by
  ext <;> simp

/-- The element `1 ⊗ ε + ε ⊗ 1` is central: `(w ⊗ 1) * e = e * (1 ⊗ w)`. -/
theorem copairing_central (w : DualNumber k) :
    (w ⊗ₜ[k] (1 : DualNumber k)) * copairing k = copairing k * ((1 : DualNumber k) ⊗ₜ[k] w) :=
  one_tmul_add_tmul_one_central DualNumber.eps DualNumber.eps_mul_eps
    (fun w => ⟨_, _, eq_smul_one_add_smul_eps w⟩) w

/-- Contracting the first leg of `1 ⊗ ε + ε ⊗ 1` against `a + b ε ↦ b` gives `1`. -/
theorem lid_rTensor_coeffEps_copairing :
    TensorProduct.lid k (DualNumber k) ((coeffEps k).rTensor (DualNumber k) (copairing k)) = 1 := by
  unfold copairing coeffEps
  ext <;> simp

/-- Contracting the second leg of `1 ⊗ ε + ε ⊗ 1` against `a + b ε ↦ b` gives `1`. -/
theorem rid_lTensor_coeffEps_copairing :
    TensorProduct.rid k (DualNumber k) ((coeffEps k).lTensor (DualNumber k) (copairing k)) = 1 := by
  unfold copairing coeffEps
  ext <;> simp

/-- The dual numbers are a finitely generated `k`-module. -/
theorem finite_dualNumber : Module.Finite k (DualNumber k) :=
  inferInstanceAs (Module.Finite k (k × k))

/-- The dual numbers are a projective `k`-module. -/
theorem projective_dualNumber : Module.Projective k (DualNumber k) :=
  inferInstanceAs (Module.Projective k (k × k))

/-- Over a nontrivial ring, a tensor `u = ∑ xᵢ ⊗ yᵢ` of `k[ε] ⊗ k[ε]` with
`(ε ⊗ 1) * u = u * (1 ⊗ ε)` has product `∑ xᵢ yᵢ ≠ 1`. -/
theorem mul'_ne_one_of_eps_central [Nontrivial k] {u : DualNumber k ⊗[k] DualNumber k}
    (hu : (DualNumber.eps ⊗ₜ[k] (1 : DualNumber k)) * u =
      u * ((1 : DualNumber k) ⊗ₜ[k] DualNumber.eps)) :
    LinearMap.mul' k (DualNumber k) u ≠ 1 := by
  refine mul'_ne_one_of_augmentation (TrivSqZeroExt.fstHom k k k) (coeffEps k)
    DualNumber.eps (fun x => ?_) ?_ hu
  · simp [coeffEps]
  · simp

end DualNumberWitness

/-!
## Algebras with surjective structure map

If the structure map `k → A` of a `k`-algebra is surjective (for instance `A = k ⧸ I`), then
`w ⊗ 1 = 1 ⊗ w` in `A ⊗[k] A` for every `w`, so that `1 ⊗ 1` satisfies
`(w ⊗ 1) * e = e * (1 ⊗ w)`; its product is `1`.

The `ℤ`-module `ZMod n` is not projective for `n ≥ 2`: a projective module embeds in a free
module, which has no `n`-torsion.
-/

namespace QuotientWitness

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

/-- If `k → A` is surjective then `w ⊗ 1 = 1 ⊗ w` in `A ⊗[k] A`. -/
theorem tmul_one_eq_one_tmul (h : Function.Surjective (algebraMap k A)) (w : A) :
    w ⊗ₜ[k] (1 : A) = (1 : A) ⊗ₜ[k] w := by
  obtain ⟨r, rfl⟩ := h w
  rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

/-- If `k → A` is surjective then `1 ⊗ 1` satisfies `(w ⊗ 1) * e = e * (1 ⊗ w)`. -/
theorem one_tmul_one_central (h : Function.Surjective (algebraMap k A)) (w : A) :
    (w ⊗ₜ[k] (1 : A)) * ((1 : A) ⊗ₜ[k] (1 : A)) =
      ((1 : A) ⊗ₜ[k] (1 : A)) * ((1 : A) ⊗ₜ[k] w) := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one,
    one_mul, tmul_one_eq_one_tmul h w]

variable (k A) in
/-- The multiplication map sends `1 ⊗ 1` to `1`. -/
theorem mul'_one_tmul_one : LinearMap.mul' k A ((1 : A) ⊗ₜ[k] (1 : A)) = 1 := by
  rw [LinearMap.mul'_apply, mul_one]

/-- If `k → A` is surjective then `A` is a finitely generated `k`-module. -/
theorem finite_of_surjective (h : Function.Surjective (algebraMap k A)) : Module.Finite k A :=
  Module.Finite.of_surjective (Algebra.linearMap k A) h

/-- The structure map `ℤ → ZMod n` is surjective. -/
theorem algebraMap_int_zmod_surjective (n : ℕ) :
    Function.Surjective (algebraMap ℤ (ZMod n)) :=
  ZMod.intCast_surjective

/-- For `n ≥ 2` the `ℤ`-module `ZMod n` is not projective. -/
theorem not_projective_int_zmod {n : ℕ} (hn : 1 < n) : ¬ Module.Projective ℤ (ZMod n) := by
  intro hP
  have : Fact (1 < n) := ⟨hn⟩
  obtain ⟨s, hs⟩ := Module.projective_def'.1 hP
  have h0 : (n : ℤ) • s 1 = 0 := by
    have hz : (n : ℤ) • (1 : ZMod n) = 0 := by
      rw [zsmul_eq_mul, mul_one, Int.cast_natCast, ZMod.natCast_self]
    rw [← map_smul, hz, map_zero]
  have h1 : s 1 = 0 := by
    rcases smul_eq_zero.1 h0 with h | h
    · exact absurd (Int.natCast_eq_zero.1 h) (by omega)
    · exact h
  have h2 := LinearMap.congr_fun hs 1
  rw [LinearMap.comp_apply, h1, map_zero, LinearMap.id_apply] at h2
  exact zero_ne_one h2

end QuotientWitness

end Frobenius
