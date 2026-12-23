import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Contractions for a weighted inner product

A square matrix is a contraction for non-negative weights of the indices when it does not
increase the weighted sum of squares. A matrix that acts on one factor of its index alone is one
when it is one on that factor, and products of contractions are contractions.

## Main definitions

* `LatticeConjectures.IsWeightedContraction`: contractions for weights.

## Main results

* `LatticeConjectures.isWeightedContraction_of_orthonormal_or_zero`
* `LatticeConjectures.IsWeightedContraction.lift`
* `LatticeConjectures.IsWeightedContraction.list_prod`
-/

open Matrix

namespace LatticeConjectures

variable {ι : Type*} [Fintype ι]

/-- The matrix `N` does not increase the sum of squares with the weights `w`. -/
def IsWeightedContraction (w : ι → ℝ) (N : Matrix ι ι ℂ) : Prop :=
  ∀ v, ∑ i, w i * Complex.normSq ((N *ᵥ v) i) ≤ ∑ i, w i * Complex.normSq (v i)

/-- The identity is a contraction. -/
theorem isWeightedContraction_one [DecidableEq ι] (w : ι → ℝ) :
    IsWeightedContraction w (1 : Matrix ι ι ℂ) := fun v => by rw [one_mulVec]

/-- The zero matrix is a contraction for non-negative weights. -/
theorem isWeightedContraction_zero {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    IsWeightedContraction w (0 : Matrix ι ι ℂ) := fun v => by
  simp only [zero_mulVec, Pi.zero_apply, map_zero, mul_zero, Finset.sum_const_zero]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Complex.normSq_nonneg _)

/-- A product of contractions is a contraction. -/
theorem IsWeightedContraction.mul {w : ι → ℝ} {A B : Matrix ι ι ℂ}
    (hA : IsWeightedContraction w A) (hB : IsWeightedContraction w B) :
    IsWeightedContraction w (A * B) := fun v => by
  rw [← mulVec_mulVec]
  exact (hA _).trans (hB v)

/-- A product of a list of contractions is a contraction. -/
theorem IsWeightedContraction.list_prod [DecidableEq ι] {w : ι → ℝ} {l : List (Matrix ι ι ℂ)}
    (h : ∀ A ∈ l, IsWeightedContraction w A) : IsWeightedContraction w l.prod := by
  induction l with
  | nil => exact isWeightedContraction_one w
  | cons A t ih =>
    rw [List.prod_cons]
    exact (h A List.mem_cons_self).mul (ih fun B hB => h B (List.mem_cons_of_mem _ hB))

/-- A multiple by a scalar of norm one of a contraction is a contraction. -/
theorem IsWeightedContraction.smul {w : ι → ℝ} {A : Matrix ι ι ℂ}
    (hA : IsWeightedContraction w A) {c : ℂ} (hc : Complex.normSq c = 1) :
    IsWeightedContraction w (c • A) := fun v => by
  simpa only [smul_mulVec, Pi.smul_apply, smul_eq_mul, map_mul, hc, one_mul] using hA v

/-- A matrix with orthonormal columns on a set and zero columns off it is a contraction. -/
theorem isWeightedContraction_of_orthonormal_or_zero [DecidableEq ι] {N : Matrix ι ι ℂ}
    (h : ∀ i, (∀ j, (Nᴴ * N) i j = if i = j then 1 else 0) ∨ ∀ j, N j i = 0) :
    IsWeightedContraction (fun _ => 1) N := by
  classical
  intro v
  simp only [one_mul]
  have hdiag : Nᴴ * N = diagonal fun i => if ∀ j, N j i = 0 then 0 else 1 := by
    ext i j
    by_cases hz : ∀ k, N k i = 0
    · simp [Matrix.mul_apply, Matrix.diagonal_apply, hz]
    · rcases h i with h' | h'
      · rw [h' j, Matrix.diagonal_apply, if_neg hz]
      · exact absurd h' hz
  have key : ∀ u : ι → ℂ, ((∑ i, Complex.normSq (u i) : ℝ) : ℂ) = star u ⬝ᵥ u := fun u => by
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self,
      Complex.star_def]
  have hsum : ∑ i, Complex.normSq ((N *ᵥ v) i) =
      ∑ i, (if ∀ j, N j i = 0 then (0 : ℝ) else 1) * Complex.normSq (v i) := by
    apply Complex.ofReal_injective
    rw [key, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hdiag, dotProduct,
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_diagonal]
    split_ifs <;>
      simp [Pi.star_apply, Complex.normSq_eq_conj_mul_self, mul_comm]
  rw [hsum]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs
  · simpa using Complex.normSq_nonneg (v i)
  · rw [one_mul]

/-- A matrix that acts on one factor of the index as a contraction is a contraction for product
weights. -/
theorem IsWeightedContraction.lift {R S : Type*} [Fintype R] [Fintype S] [DecidableEq R]
    {c : S → ℝ} {A : Matrix S S ℂ} (hA : IsWeightedContraction c A) (e : ι ≃ R × S)
    {a : R → ℝ} (ha : ∀ r, 0 ≤ a r) {w : ι → ℝ} (hw : ∀ i, w i = a (e i).1 * c (e i).2)
    {N : Matrix ι ι ℂ}
    (hN : ∀ i' i, N i' i = if (e i').1 = (e i).1 then A (e i').2 (e i).2 else 0) :
    IsWeightedContraction w N := fun v => by
  have hsplit : ∀ f : ι → ℂ, ∑ i, w i * Complex.normSq (f i) =
      ∑ r, a r * ∑ s, c s * Complex.normSq (f (e.symm (r, s))) := fun f => by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    simp only [hw, Equiv.apply_symm_apply, Finset.mul_sum, mul_assoc]
  rw [hsplit, hsplit]
  refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (ha r)
  have hv : ∀ s', (N *ᵥ v) (e.symm (r, s')) = (A *ᵥ fun s => v (e.symm (r, s))) s' := fun s' => by
    simp only [mulVec, dotProduct]
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Fintype.sum_eq_single r]
    · simp only [hN, Equiv.apply_symm_apply, if_true]
    · intro r' hr'
      simp [hN, Ne.symm hr']
  simp only [hv]
  exact hA _

end LatticeConjectures
