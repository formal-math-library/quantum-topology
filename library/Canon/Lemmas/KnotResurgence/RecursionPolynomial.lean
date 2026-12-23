/-
Recursions of functions of the colour are recursion polynomials in the shift.
-/
import Canon.KnotResurgence.QDifference
import Canon.QHolonomic.RecursionPolynomial
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Recursions and recursion polynomials

A recursion `a` of a function `J` of the colour has coefficients Laurent polynomials in `x = q ^ N`
and holds for `N ≥ 1`.  A power of `x` makes them polynomials `b j`, and then `∑ b_j(q Q) E ^ j` is
a recursion polynomial of the sequence `J 1, J 2, …`.

## Main results

* `QDifference.isRecursion_iff_qHolonomic`: the two notions of a recursion agree.
-/

noncomputable section

open LaurentPolynomial Polynomial

/-- The recursion polynomial with given coefficients of the powers of the shift. -/
theorem QHolonomic.isRecursion_sum_monomial_iff {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {q : R} {f : ℕ → M} {r : ℕ} {c : Fin r → R[X]} :
    IsRecursion q f (∑ i : Fin r, monomial (i : ℕ) (c i)) ↔
      ∀ n : ℕ, ∑ i : Fin r, (c i).eval (q ^ n) • f (n + i) = 0 := by
  refine forall_congr' fun n => Eq.congr_left ?_
  rw [Polynomial.sum_def, Finset.sum_subset (s₂ := Finset.range r), Finset.sum_range]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [finsetSum_coeff, Finset.sum_eq_single j
      (fun i _ hi => coeff_monomial_of_ne _ fun h => hi (Fin.ext h.symm))
      (fun h => (h (Finset.mem_univ j)).elim), coeff_monomial_same]
  · intro m hm
    by_contra h
    refine mem_support_iff.1 hm ?_
    rw [finsetSum_coeff]
    exact Finset.sum_eq_zero fun i _ => coeff_monomial_of_ne _ fun hi =>
      h (Finset.mem_range.2 (hi ▸ i.2))
  · intro m _ hm
    rw [notMem_support_iff.1 hm, eval_zero, zero_smul]

namespace QDifference

/-- The value at `q ^ N` of a coefficient that a power of `x` has made a polynomial. -/
theorem eval_map_of_toLaurent_eq {c : ℤ[T;T⁻¹][T;T⁻¹]} {b : ℤ[T;T⁻¹][X]} {k : ℕ}
    (h : toLaurent b = c * T k) (N : ℕ) :
    (b.map (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (4 : ℤ)).unit)).eval (T (4 * (N : ℤ))) =
      coefficientAt (isUnit_T (4 : ℤ)).unit (isUnit_T (4 * (N : ℤ))).unit c *
        T (4 * (N : ℤ) * k) := by
  have h' := congrArg (LaurentPolynomial.eval₂
    (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (4 : ℤ)).unit) (isUnit_T (4 * (N : ℤ))).unit) h
  rw [LaurentPolynomial.eval₂_toLaurent, map_mul, LaurentPolynomial.eval₂_T] at h'
  rw [Polynomial.eval_map]
  refine h'.trans (congrArg _ ?_)
  simp [T_pow, mul_comm]

/-- **Recursions of functions of the colour are recursion polynomials.**  The function `a` is a
recursion of `J` exactly if it is not zero and, once a power `x ^ k` has made its coefficients
polynomials `b j`, the operator `∑ b_j(q Q) E ^ j` kills the sequence `J 1, J 2, …`, where `E` is
the shift and `Q` multiplies with `q ^ n`. -/
theorem isRecursion_iff_qHolonomic {r : ℕ} {J : ℕ → ℤ[T;T⁻¹]}
    {a : Fin (r + 1) → ℤ[T;T⁻¹][T;T⁻¹]} :
    IsRecursion J a ↔ a ≠ 0 ∧ ∃ (k : ℕ) (b : Fin (r + 1) → ℤ[T;T⁻¹][X]),
      (∀ j, toLaurent (b j) = a j * T k) ∧
        QHolonomic.IsRecursion (T 4) (fun n => J (n + 1)) (∑ j : Fin (r + 1), monomial (j : ℕ)
          (((b j).map (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (4 : ℤ)).unit)).comp
            (Polynomial.C (T 4) * X))) := by
  have key {k : ℕ} {b : Fin (r + 1) → ℤ[T;T⁻¹][X]} (hb : ∀ j, toLaurent (b j) = a j * T k)
      (n : ℕ) : ∑ j : Fin (r + 1), (((b j).map (eval₂ (Int.castRingHom ℤ[T;T⁻¹])
        (isUnit_T (4 : ℤ)).unit)).comp (Polynomial.C (T 4) * X)).eval (T 4 ^ n) •
          J (n + j + 1) = 0 ↔ ∑ j : Fin (r + 1), coefficientAt (isUnit_T (4 : ℤ)).unit
            (isUnit_T (4 * ((n + 1 : ℕ) : ℤ))).unit (a j) * J (n + 1 + j) = 0 := by
    have hx : (Polynomial.C (T 4) * X : ℤ[T;T⁻¹][X]).eval (T 4 ^ n) =
        T (4 * ((n + 1 : ℕ) : ℤ)) := by
      rw [eval_mul, eval_C, eval_X, T_pow, ← T_add]
      exact congrArg T (by push_cast; ring)
    refine (Eq.congr_left ?_).trans (isUnit_T (4 * ((n + 1 : ℕ) : ℤ) * k)).mul_right_eq_zero
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eval_comp, hx, eval_map_of_toLaurent_eq (hb j), smul_eq_mul, add_right_comm]
    ring
  refine and_congr_right fun _ => ⟨fun h => ?_, fun ⟨k, b, hb, h⟩ N hN => ?_⟩
  · choose m c hc using fun j => exists_T_pow (a j)
    have hb (j) : toLaurent (X ^ (Finset.univ.sup m - m j) * c j) =
        a j * T (Finset.univ.sup m : ℕ) := by
      rw [map_mul, hc, toLaurent_X_pow, mul_comm, mul_assoc, ← T_add,
        Nat.cast_sub (Finset.le_sup (Finset.mem_univ j)), add_sub_cancel]
    exact ⟨_, _, hb, QHolonomic.isRecursion_sum_monomial_iff.2 fun n =>
      (key hb n).2 (h (n + 1) n.succ_pos)⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
    exact (key hb n).1 (QHolonomic.isRecursion_sum_monomial_iff.1 h n)

end QDifference
