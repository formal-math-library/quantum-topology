import Canon.Lemmas.Hopf.FRT.TypeA
import Canon.Lemmas.QuantumMatrix.Transpose
import Mathlib.Tactic.LinearCombination

/-!
# The quantum exterior algebra of the standard matrix of type `A`

For the standard matrix `R` of type `A` with parameter `q` and `R̂ = P R`, the vectors in the
eigenspaces of `R̂` for the eigenvalues other than `-q⁻¹` give the relations `e a * e a = 0` and
`e b * e a = -q • (e a * e b)` for `a < b`.

## Main results

* `Bialgebra.FRT.eigen_typeA`, `Bialgebra.FRT.hat_eigen_typeA`: the eigenvectors.
-/

open scoped TensorProduct

universe u v w

namespace Bialgebra.FRT

open QuantumGroup

variable {k : Type u} [Field k] {n : ℕ} {q : kˣ} {R : Matrix (Fin n × Fin n) (Fin n × Fin n) k}

/-- The matrix `R̂ = P R` on a vector, entry by entry. -/
theorem hat_apply_typeA
    (hR : ∀ i j a b : Fin n, R (i, j) (a, b) =
      (if a = i ∧ b = j then (if i = j then (q : k) else 1) else 0) +
        (if a = j ∧ b = i then (if j < i then (q : k) - ↑q⁻¹ else 0) else 0))
    (x : Fin n × Fin n → k) (i j : Fin n) :
    ∑ p, R (j, i) p * x p = (if i = j then (q : k) else 1) * x (j, i) +
      (if i < j then (q : k) - ↑q⁻¹ else 0) * x (i, j) := by
  simp only [Fintype.sum_prod_type, hR, add_mul, ite_and, ite_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, eq_comm (a := i) (b := j)]

variable (hR : ∀ i j a b : Fin n, R (i, j) (a, b) =
  (if a = i ∧ b = j then (if i = j then (q : k) else 1) else 0) +
    (if a = j ∧ b = i then (if j < i then (q : k) - ↑q⁻¹ else 0) else 0))
include hR

/-- An eigenvector of `R̂` for an eigenvalue other than `-q⁻¹` is a quantum symmetric tensor. -/
theorem eigen_typeA {μ : k} (hμ : μ ≠ -↑q⁻¹) {x : Fin n × Fin n → k}
    (hx : ∀ i j, ∑ p, R (j, i) p * x p = μ * x (i, j)) {i j : Fin n} (hij : i < j) :
    x (i, j) = q * x (j, i) := by
  have hq : (q : k) * ↑q⁻¹ = 1 := by simp
  have h₁ := hx i j
  have h₂ := hx j i
  simp only [hat_apply_typeA hR, hij.ne, hij.ne', hij, hij.not_gt, if_true, if_false] at h₁ h₂
  have h₃ : (μ + ↑q⁻¹) * ((μ - q) * x (j, i)) = 0 := by
    linear_combination (-1 : k) * h₁ + ((q : k) - ↑q⁻¹ - μ) * h₂ - x (j, i) * hq
  rcases mul_eq_zero.1 ((mul_eq_zero.1 h₃).resolve_left fun h => hμ (eq_neg_of_add_eq_zero_left h))
    with h | h
  · linear_combination h₂ + x (j, i) * h
  · linear_combination h₂ + (μ - q) * h

/-- Quantum symmetric tensors are eigenvectors of `R̂` for the eigenvalue `q`. -/
theorem hat_eigen_typeA {x : Fin n × Fin n → k}
    (hx : ∀ i j, i < j → x (i, j) = q * x (j, i)) (i j : Fin n) :
    ∑ p, R (j, i) p * x p = q * x (i, j) := by
  have hq : (q : k) * ↑q⁻¹ = 1 := by simp
  rw [hat_apply_typeA hR]
  rcases lt_trichotomy i j with h | rfl | h
  · simp only [h.ne, h, if_true, if_false]
    linear_combination (-(↑q⁻¹ : k)) * hx i j h - x (j, i) * hq
  · simp
  · simp only [h.ne', h.not_gt, if_false]
    linear_combination hx j i h

variable {A : Type v} [Ring A] [Algebra k A] {T : Matrix (Fin n) (Fin n) A} (hT : IsRTT R T)
  {Λ : Type w} [Ring Λ] [Algebra k Λ] {e : Fin n → Λ} (he : ∀ a, e a * e a = 0)
  (hab : ∀ a b, a < b → e b * e a = (-(q : k)) • (e a * e b))
include hT he hab

end Bialgebra.FRT
