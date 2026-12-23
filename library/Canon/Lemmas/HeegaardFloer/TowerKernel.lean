/-
Common multiples of the homogeneous classes of an infinity homology with one tower.
-/
import Canon.Lemmas.HeegaardFloer.GradedTower

/-!
# Common multiples in one tower

When a graded module over the polynomials in `U` is a copy of the Laurent polynomials, two
homogeneous elements that are not zero have a common multiple by monomials.  This is used for
`HF^∞`, whose degree the monomials move.

## Main results

* `FloerAnalysis.GradedTower.exists_monomial_smul_eq`: the common multiples.
* `FloerAnalysis.GradedTower.monomial_smul_mem_piece`: the degree of a multiple.
-/

open scoped Polynomial LaurentPolynomial
open Polynomial HeegaardFloer HeegaardFloer.PolynomialHomology

noncomputable section

namespace FloerAnalysis

namespace GradedTower

open FlavourLevels PolynomialHomology

section Module

variable {R : Type*} [CommRing R] [_root_.IsDomain R] {N : Type*} [AddCommGroup N] [Module R[X] N]
  (e : N ≃ₗ[R[X]] R[T;T⁻¹])
include e

/-- Only zero kills an element that is not zero. -/
theorem smul_ne_zero_of_equiv {P : R[X]} (hP : P ≠ 0) {x : N} (hx : x ≠ 0) : P • x ≠ 0 := by
  intro h
  have h1 := congrArg e h
  rw [map_smul, map_zero, Algebra.smul_def, LaurentPolynomial.algebraMap_eq_toLaurent,
    mul_eq_zero, map_eq_zero_iff _ Polynomial.toLaurent_injective] at h1
  exact h1.elim hP fun h => hx (e.injective (h.trans (map_zero _).symm))

/-- An element and one that is not zero have a common multiple. -/
theorem exists_smul_eq_smul {x y : N} (hy : y ≠ 0) :
    ∃ P Q : R[X], P ≠ 0 ∧ P • x = Q • y := by
  obtain ⟨n, p, hp⟩ := LaurentPolynomial.exists_T_pow (e x)
  obtain ⟨m, q, hq⟩ := LaurentPolynomial.exists_T_pow (e y)
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [map_zero, eq_comm, (LaurentPolynomial.isUnit_T _).mul_left_eq_zero] at hq
    exact hy (e.injective (hq.trans (map_zero e).symm))
  refine ⟨X ^ n * q, X ^ m * p, mul_ne_zero (pow_ne_zero _ X_ne_zero) hq0, e.injective ?_⟩
  simp only [map_smul, Algebra.smul_def, LaurentPolynomial.algebraMap_eq_toLaurent, map_mul, hp, hq,
    toLaurent_X_pow]
  ring

/-- Let `x` and `y` be homogeneous and not zero, `x` of at most the degree of `y`.  Then a multiple
of `x` by a scalar is one of `y` by a monomial. -/
theorem exists_monomial_smul_eq {A : ℤ → AddSubgroup N} (hA : DirectSum.IsInternal A)
    (hm : ∀ (r : R) (i : ℕ) {k : ℤ} {x : N}, x ∈ A k →
      (C r * X ^ i : R[X]) • x ∈ A (k - 2 * i))
    {k l : ℤ} {x y : N} (hx : x ∈ A k) (hy : y ∈ A l) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hkl : k ≤ l) :
    ∃ (i : ℕ) (r s : R), s ≠ 0 ∧ k = l - 2 * i ∧ (C r * X ^ i : R[X]) • y = (C s : R[X]) • x := by
  classical
  obtain ⟨P, Q, hP, hPQ⟩ := exists_smul_eq_smul e (x := x) hy0
  let _ := hA.chooseDecomposition
  have key : ∀ (P : R[X]) {k : ℤ} {x : N}, x ∈ A k → ∀ l : ℤ,
      (DirectSum.decompose A (P • x) l : N) =
        ∑ i ∈ P.support, if k - 2 * i = l then (C (P.coeff i) * X ^ i : R[X]) • x else 0 :=
    fun P k x hx l => by
      conv_lhs => rw [P.as_sum_support_C_mul_X_pow, Finset.sum_smul, DirectSum.decompose_sum]
      rw [DFinsupp.finsetSum_apply, AddSubgroup.val_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with h
      · exact DirectSum.decompose_of_mem_same A (h ▸ hm _ i hx)
      · exact DirectSum.decompose_of_mem_ne A (hm _ i hx) h
  obtain ⟨j, hj⟩ := Polynomial.nonempty_support_iff.2 hP
  have h1 := (key P hx (k - 2 * j)).symm.trans ((congrArg (fun z => (DirectSum.decompose A z
    (k - 2 * j) : N)) hPQ).trans (key Q hy _))
  rw [Finset.sum_eq_single j (fun i _ hi => if_neg fun h => hi (by omega))
    (fun h => absurd hj h), if_pos rfl] at h1
  have hr := Polynomial.mem_support_iff.1 hj
  obtain ⟨i, hi, hi0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1 ▸ smul_ne_zero_of_equiv e
    (mul_ne_zero (C_ne_zero.2 hr) (pow_ne_zero j X_ne_zero)) hx0)
  have hl : l - 2 * i = k - 2 * j := by
    by_contra h
    exact hi0 (if_neg h)
  rw [Finset.sum_eq_single i (fun i' _ hi' => if_neg fun h => hi' (by omega))
    (fun h => absurd hi h), if_pos hl] at h1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show j ≤ i by omega)
  refine ⟨m, Q.coeff (j + m), P.coeff j, hr, by push_cast at hl; omega, sub_eq_zero.1 ?_⟩
  by_contra h0
  refine smul_ne_zero_of_equiv e (pow_ne_zero j X_ne_zero) h0 ?_
  rw [smul_sub, smul_smul, smul_smul, sub_eq_zero, mul_comm _ (C (P.coeff j)), h1]
  congr 1
  ring

end Module

variable {R : Type*} [CommRing R] {G : Type*} [Finite G] {c : G → G → ℤ → R} {M : G → ℤ}
  (H : IsGradedBy c M)
include H

/-- The monomials move the degree of a class of `HF^∞`. -/
theorem monomial_smul_mem_piece (r : R) (i : ℕ) {k : ℤ}
    {h : levelHomology c Flavour.infinity.levels} (hh : h ∈ levelInfinityPiece c M k) :
    (C r * X ^ i : R[X]) • h ∈ levelInfinityPiece c M (k - 2 * i) := by
  rw [mul_smul]
  refine C_smul_mem_piece (H.commute Flavour.infinity) r ?_
  induction i with
  | zero =>
    rw [pow_zero, one_smul, Nat.cast_zero, mul_zero, sub_zero]
    exact hh
  | succ i ih =>
    rw [pow_succ', mul_smul, show k - 2 * ((i + 1 : ℕ) : ℤ) = k - 2 * i - 2 by push_cast; ring]
    exact X_smul_mem_piece H Flavour.infinity ih

end GradedTower

end FloerAnalysis

end
