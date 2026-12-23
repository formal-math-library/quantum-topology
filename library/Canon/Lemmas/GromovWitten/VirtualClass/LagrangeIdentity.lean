/-
A power of the equivariant parameter in terms of the classes of the fixed points.
-/
import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.LinearAlgebra.Lagrange

/-!
# The fixed points of a projective space

In the equivariant cohomology of a projective space with the weights `m i` let `u` be the parameter
and `h` the class of a hyperplane.  The product of the `h - m i • u` with `i ≠ j` is the class of
the fixed point `j`.  A power of `u` is a combination of these classes, by Lagrange's interpolation.
So a linear form on a module over this ring is determined by its values on their multiples.

## Main results

* `GromovWitten.sum_prod_erase_eq_pow`
* `GromovWitten.pow_mul_eq_sum_of_interpolation`
* `GromovWitten.prod_erase_sub_eq`: the product of the weights at a fixed point.
-/

open Finset Polynomial

namespace GromovWitten

variable {K R A B ι : Type*} [Field K] [CommRing R] [Algebra K R] [Fintype ι] [DecidableEq ι]
  [Nonempty ι] {m : ι → K}

/-- **Lagrange's identity**: a power of the parameter is a combination of the classes of the fixed
points. -/
theorem sum_prod_erase_eq_pow (hm : Function.Injective m) (h u : R) :
    ∑ j, (∏ i ∈ univ.erase j, (m j - m i))⁻¹ • ∏ i ∈ univ.erase j, (h - m i • u) =
      u ^ (Fintype.card ι - 1) := by
  have key := congrArg (fun p => MvPolynomial.aeval ![h, u] (p.homogenize (Fintype.card ι - 1)))
    (Lagrange.sum_basis (s := univ) hm.injOn univ_nonempty)
  simp only [homogenize_finsetSum, map_sum, homogenize_one, map_pow, MvPolynomial.aeval_X,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at key
  rw [← key]
  refine sum_congr rfl fun j _ => ?_
  have hc : Fintype.card ι - 1 = ∑ _i ∈ univ.erase j, 1 := by simp
  have hd (i : ι) : (Lagrange.basisDivisor (m j) (m i)).natDegree ≤ 1 := by
    rw [Lagrange.basisDivisor]
    exact (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C_le _)
  rw [Lagrange.basis, hc, homogenize_finsetProd fun i _ => hd i, map_prod, ← prod_inv_distrib,
    ← prod_smul]
  refine prod_congr rfl fun i _ => ?_
  simp [Lagrange.basisDivisor, Algebra.smul_def]

/-- **A linear form in terms of its values** on the multiples of the classes of the fixed points. -/
theorem pow_mul_eq_sum_of_interpolation [AddCommGroup A] [Module K A] [Module R A]
    [IsScalarTower K R A] [CommRing B] [Algebra K B] (hm : Function.Injective m) {t : B} {u h : R}
    {c : A →ₗ[K] B} (hu : ∀ a, c (u • a) = t * c a) (a : A) : t ^ (Fintype.card ι - 1) * c a =
      ∑ j, (∏ i ∈ univ.erase j, (m j - m i))⁻¹ • c ((∏ i ∈ univ.erase j, (h - m i • u)) • a) := by
  have hp (k : ℕ) : c (u ^ k • a) = t ^ k * c a := by
    induction k with
    | zero => rw [pow_zero, pow_zero, one_smul, one_mul]
    | succ k ih => rw [pow_succ', mul_smul, hu, ih, pow_succ', mul_assoc]
  rw [← hp, ← sum_prod_erase_eq_pow hm h u, sum_smul, map_sum]
  exact sum_congr rfl fun j _ => by rw [smul_assoc, map_smul]

/-- **The product of the weights** on the tangent space at a fixed point, for the weights
`0, 1, …, r`. -/
theorem prod_erase_sub_eq (K : Type*) [CommRing K] {r : ℕ} (j : Fin (r + 1)) :
    ∏ i ∈ univ.erase j, (((j : ℕ) : K) - (i : ℕ)) =
      (-1) ^ (r - j) * (j : ℕ).factorial * (r - j).factorial := by
  have h (m : ℕ) : ∏ i ∈ (range ((j : ℕ) + m + 1)).erase j, (((j : ℕ) : K) - (i : ℕ)) =
      (-1) ^ m * (j : ℕ).factorial * m.factorial := by
    induction m with
    | zero =>
      rw [add_zero, range_add_one, erase_insert notMem_range_self, ← prod_range_reflect,
        ← prod_range_add_one_eq_factorial]
      push_cast
      rw [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, mul_one]
      refine prod_congr rfl fun i hi => ?_
      have := mem_range.1 hi
      rw [Nat.sub_sub, Nat.cast_sub (by omega)]
      push_cast
      ring
    | succ m ih =>
      rw [← add_assoc, range_add_one, erase_insert_of_ne (by omega), prod_insert (by simp), ih,
        Nat.factorial_succ]
      push_cast
      ring
  have h1 := h (r - j)
  rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.1 j.2)] at h1
  rw [← h1]
  refine prod_bij (fun i _ => (i : ℕ)) (fun i hi => ?_) (fun i _ i' _ => Fin.ext) (fun i hi => ?_)
    fun _ _ => rfl
  · exact mem_erase.2 ⟨fun h => (mem_erase.1 hi).1 (Fin.ext h), mem_range.2 i.2⟩
  · obtain ⟨h2, h3⟩ := mem_erase.1 hi
    exact ⟨⟨i, mem_range.1 h3⟩, mem_erase.2 ⟨fun h => h2 (congrArg Fin.val h), mem_univ _⟩, rfl⟩

end GromovWitten
