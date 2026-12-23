import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.LinearCombination

/-!
# Taking a root out of an alphabet

For elementary symmetric polynomials `e 0 = 1, e 1, …, e m` of an alphabet with a root `z`, the
sequence `dropRoot z e` consists of those of the other roots and `rootPoly e m` is the monic
polynomial with the alphabet as its roots.  Reducing by this polynomial and reading the top
coefficient is the divided difference: doing so for two roots, one after the other, kills every
polynomial that is symmetric in the two.

## Main results

* `FoamCat.sub_mul_rootPoly_dropRoot`: division of the root polynomial.
* `FoamCat.rootPoly_mul`: the root polynomial of a union.
* `FoamCat.topCoeff_topCoeff_eq_zero`: the double reduction of a symmetric polynomial.
-/

open Polynomial

namespace FoamCat

variable {A B : Type*} [CommRing A] [CommRing B]

/-- The elementary symmetric polynomials of the roots other than `z`. -/
def dropRoot (z : A) (e : ℕ → A) : ℕ → A
  | 0 => e 0
  | i + 1 => e (i + 1) - z * dropRoot z e i

/-- The monic polynomial whose roots have the elementary symmetric polynomials `e 1, …, e m`. -/
noncomputable def rootPoly (e : ℕ → A) (m : ℕ) : A[X] :=
  ∑ i ∈ Finset.range (m + 1), C ((-1) ^ i * e i) * X ^ (m - i)

/-- The generating polynomial of the first `m` members of a sequence. -/
noncomputable def truncPoly (e : ℕ → A) (m : ℕ) : A[X] :=
  ∑ i ∈ Finset.range m, C (e i) * X ^ i

/-- The recursion of root polynomials. -/
theorem rootPoly_succ (e : ℕ → A) (m : ℕ) :
    rootPoly e (m + 1) = X * rootPoly e m + C ((-1) ^ (m + 1) * e (m + 1)) := by
  rw [rootPoly, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, rootPoly, Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi => ?_) rfl
  rw [Nat.succ_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)), pow_succ]
  ring

/-- The root polynomial of no roots. -/
theorem rootPoly_zero (e : ℕ → A) : rootPoly e 0 = C (e 0) := by
  simp [rootPoly]

/-- The root polynomial is monic. -/
theorem monic_rootPoly {e : ℕ → A} (he : e 0 = 1) (m : ℕ) :
    (rootPoly e m).Monic ∧ (rootPoly e m).degree ≤ m := by
  have hdeg : (rootPoly e m).degree ≤ m := by
    refine (degree_sum_le _ _).trans (Finset.sup_le fun i _ => ?_)
    exact (degree_C_mul_X_pow_le _ _).trans (by exact_mod_cast Nat.sub_le m i)
  refine ⟨monic_of_degree_le m hdeg ?_, hdeg⟩
  rw [rootPoly, finsetSum_coeff, Finset.sum_eq_single 0 (fun i hi hi0 => by
    rw [coeff_C_mul_X_pow, if_neg]
    have := Finset.mem_range.1 hi
    omega) (fun h => absurd (by simp) h)]
  simp [he]

/-- The degree of a root polynomial. -/
theorem natDegree_rootPoly [Nontrivial A] {e : ℕ → A} (he : e 0 = 1) (m : ℕ) :
    (rootPoly e m).natDegree = m := by
  refine le_antisymm (natDegree_le_iff_degree_le.2 (monic_rootPoly he m).2) ?_
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have hm := (monic_rootPoly he m).1
    rw [rootPoly_succ, natDegree_add_C, natDegree_X_mul hm.ne_zero]
    omega

/-- Root polynomials commute with ring maps. -/
theorem map_rootPoly (φ : A →+* B) (e : ℕ → A) (m : ℕ) :
    (rootPoly e m).map φ = rootPoly (φ ∘ e) m := by
  simp [rootPoly, Polynomial.map_sum]

/-- Dropping a root commutes with ring maps. -/
theorem map_dropRoot (φ : A →+* B) (z : A) (e : ℕ → A) :
    ∀ i, φ (dropRoot z e i) = dropRoot (φ z) (φ ∘ e) i
  | 0 => rfl
  | i + 1 => by simp [dropRoot, map_dropRoot φ z e i]

/-- Dropping a root only reads the earlier members. -/
theorem dropRoot_congr (z : A) {e e' : ℕ → A} :
    ∀ i, (∀ j ≤ i, e j = e' j) → dropRoot z e i = dropRoot z e' i
  | 0, h => h 0 le_rfl
  | i + 1, h => by
    rw [dropRoot, dropRoot, dropRoot_congr z i fun j hj => h j (by omega), h (i + 1) le_rfl]

/-- The member past the last is the value of the root polynomial. -/
theorem dropRoot_eq_eval (z : A) (e : ℕ → A) :
    ∀ m, dropRoot z e m = (-1) ^ m * (rootPoly e m).eval z
  | 0 => by simp [dropRoot, rootPoly_zero]
  | m + 1 => by
    have h : ((-1 : A) ^ (m + 1)) ^ 2 = 1 := by rw [← pow_mul, pow_mul']; simp
    rw [dropRoot, dropRoot_eq_eval z e m, rootPoly_succ, eval_add, eval_mul, eval_X, eval_C]
    linear_combination (-e (m + 1)) * h

/-- The root polynomial is the linear factor times that of the other roots, up to its value. -/
theorem sub_mul_rootPoly_dropRoot (z : A) (e : ℕ → A) :
    ∀ m, (X - C z) * rootPoly (dropRoot z e) m =
      rootPoly e (m + 1) - C ((rootPoly e (m + 1)).eval z)
  | 0 => by
    simp [rootPoly_succ, rootPoly_zero, dropRoot]
    ring
  | m + 1 => by
    have ih := sub_mul_rootPoly_dropRoot z e m
    have hq : (rootPoly e (m + 1)).eval z = (-1) ^ (m + 1) * dropRoot z e (m + 1) := by
      rw [dropRoot_eq_eval, ← mul_assoc, ← mul_pow]
      simp
    rw [rootPoly_succ (dropRoot z e), rootPoly_succ e (m + 1), mul_add, mul_left_comm, ih,
      eval_add, eval_mul, eval_X, eval_C, hq]
    simp only [map_add, map_mul]
    ring

/-- Dropping two roots is symmetric. -/
theorem dropRoot_comm (z w : A) (e : ℕ → A) :
    ∀ i, dropRoot z (dropRoot w e) i = dropRoot w (dropRoot z e) i
  | 0 => rfl
  | i + 1 => by
    have key : w * (dropRoot w e i - dropRoot z (dropRoot w e) i) =
        z * (dropRoot z e i - dropRoot w (dropRoot z e) i) := by
      match i with
      | 0 => simp [dropRoot]
      | j + 1 =>
        rw [show dropRoot z (dropRoot w e) (j + 1) =
            dropRoot w e (j + 1) - z * dropRoot z (dropRoot w e) j from rfl,
          show dropRoot w (dropRoot z e) (j + 1) =
            dropRoot z e (j + 1) - w * dropRoot w (dropRoot z e) j from rfl,
          dropRoot_comm z w e j]
        ring
    simp only [dropRoot]
    linear_combination -key - (w + z) * dropRoot_comm z w e i

/-- Multiplying by `1 + z T` puts the root back, up to the member past the last. -/
theorem one_add_mul_truncPoly (z : A) (e : ℕ → A) :
    ∀ m, (1 + C z * X) * truncPoly (dropRoot z e) m =
      truncPoly e (m + 1) - C (dropRoot z e m) * X ^ m
  | 0 => by simp [truncPoly, dropRoot]
  | m + 1 => by
    rw [truncPoly, Finset.sum_range_succ, ← truncPoly, mul_add, one_add_mul_truncPoly z e m,
      truncPoly, truncPoly, Finset.sum_range_succ _ (m + 1)]
    simp only [dropRoot, map_sub, map_mul]
    ring

/-- Multiplication by `1 + z T` is injective. -/
theorem eq_zero_of_one_add_mul {z : A} {P : A[X]} (h : (1 + C z * X) * P = 0) : P = 0 := by
  ext i
  induction i with
  | zero => simpa [add_mul, mul_assoc] using congrArg (coeff · 0) h
  | succ i ih =>
    have h' := congrArg (coeff · (i + 1)) h
    simpa [add_mul, mul_assoc, ih] using h'

/-- A polynomial is the generating polynomial of its coefficients. -/
theorem truncPoly_coeff {E : A[X]} {m : ℕ} (hE : E.natDegree < m) :
    truncPoly E.coeff m = E := by
  conv_rhs => rw [E.as_sum_range' m hE]
  simp [truncPoly, C_mul_X_pow_eq_monomial]

/-- The root polynomial is the reflection of the generating polynomial at `-T`. -/
theorem rootPoly_eq_reflect {E : A[X]} {m : ℕ} (hE : E.natDegree ≤ m) :
    rootPoly E.coeff m = reflect m (E.comp (-X)) := by
  have h : E.comp (-X) = ∑ i ∈ Finset.range (m + 1), C ((-1) ^ i * E.coeff i) * X ^ i := by
    conv_lhs => rw [← truncPoly_coeff (Nat.lt_succ_of_le hE)]
    rw [truncPoly, sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comp, C_comp, X_pow_comp, neg_pow, map_mul, map_pow, map_neg, map_one]
    ring
  ext j
  rw [coeff_reflect, h, rootPoly, finsetSum_coeff, finsetSum_coeff]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [coeff_C_mul_X_pow, coeff_C_mul_X_pow]
  have hi' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  by_cases hj : j ≤ m
  · rw [revAt_le hj]
    by_cases hc : j = m - i
    · rw [if_pos hc, if_pos (by omega)]
    · rw [if_neg hc, if_neg (by omega)]
  · rw [revAt_eq_self_of_lt (by omega), if_neg (by omega), if_neg (by omega)]

/-- The root polynomial of a union is the product. -/
theorem rootPoly_mul {E E' : A[X]} {m m' : ℕ} (hE : E.natDegree ≤ m) (hE' : E'.natDegree ≤ m') :
    rootPoly (E * E').coeff (m + m') = rootPoly E.coeff m * rootPoly E'.coeff m' := by
  have hle : ∀ {P : A[X]} {d : ℕ}, P.natDegree ≤ d → (P.comp (-X)).natDegree ≤ d :=
    fun {P d} hP => natDegree_comp_le.trans (by
      refine le_trans (Nat.mul_le_mul_left _ ?_) (le_of_eq_of_le (mul_one _) hP)
      rw [natDegree_neg]
      exact natDegree_X_le)
  rw [rootPoly_eq_reflect (natDegree_mul_le.trans (Nat.add_le_add hE hE')),
    rootPoly_eq_reflect hE, rootPoly_eq_reflect hE', mul_comp, reflect_mul _ _ (hle hE) (hle hE')]

/-- The coefficient of degree `n` of the remainder of the division by `W`. -/
noncomputable def topCoeff (W : A[X]) (n : ℕ) : A[X] →ₗ[A] A :=
  (lcoeff A n).comp (modByMonicHom W)

/-- The reduced coefficient as a coefficient. -/
theorem topCoeff_apply (W : A[X]) (n : ℕ) (p : A[X]) :
    topCoeff W n p = (p %ₘ W).coeff n :=
  rfl

/-- Reduced coefficients commute with ring maps. -/
theorem map_topCoeff (φ : A →+* B) {W : A[X]} (hW : W.Monic) (n : ℕ) (p : A[X]) :
    φ (topCoeff W n p) = topCoeff (W.map φ) n (p.map φ) := by
  rw [topCoeff_apply, topCoeff_apply, ← map_modByMonic φ hW, coeff_map]

/-- Reduced coefficients do not see multiples of the modulus. -/
theorem topCoeff_mul_self {W : A[X]} (hW : W.Monic) (n : ℕ) (p : A[X]) :
    topCoeff W n (W * p) = 0 := by
  rw [topCoeff_apply, self_mul_modByMonic hW, coeff_zero]

/-- Reduced coefficients are linear over the coefficients. -/
theorem topCoeff_C_mul (W : A[X]) (n : ℕ) (c : A) (p : A[X]) :
    topCoeff W n (C c * p) = c * topCoeff W n p := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

/-- The double reduction does not change when the two variables are exchanged. -/
theorem topCoeff_topCoeff_swap {W : A[X]} (hW : W.Monic) (n : ℕ) (G : A[X][X]) :
    topCoeff W n (topCoeff (W.map C) n (Bivariate.swap G)) =
      topCoeff W n (topCoeff (W.map C) n G) := by
  have mono : ∀ i j r, topCoeff W n (topCoeff (W.map C) n (monomial i (monomial j r))) =
      r * topCoeff W n (X ^ i) * topCoeff W n (X ^ j) := by
    intro i j r
    have h := map_topCoeff (C : A →+* A[X]) hW n (X ^ i)
    rw [Polynomial.map_pow, map_X] at h
    rw [← C_mul_X_pow_eq_monomial, topCoeff_C_mul, ← h, mul_comm (monomial j r),
      ← C_mul_X_pow_eq_monomial, topCoeff_C_mul, topCoeff_C_mul]
    ring
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial i f =>
    induction f using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial j r =>
      rw [Bivariate.swap_monomial_monomial, mono, mono]
      ring

/-- Reducing by the polynomial of the roots other than one is, up to the value of the whole root
polynomial, reducing the product with the linear factor by the whole one. -/
theorem topCoeff_topCoeff_factor {V : A[X][X]} {W : A[X]} {n : ℕ} (hV : V.Monic)
    (hVdeg : V.degree ≤ (n + 1 : ℕ)) (hW : W.Monic) (hWdeg : W.natDegree = n + 2)
    (h : (X - C X) * V = W.map C - C W) (q : A[X][X]) :
    topCoeff W (n + 1) (topCoeff (W.map C) (n + 1) ((X - C X) * q)) =
      topCoeff W (n + 1) (topCoeff V n q) := by
  nontriviality A
  have hW' : (W.map C).Monic := hW.map C
  set r := q %ₘ V with hr
  have hrdeg : r.degree < (n + 1 : ℕ) := lt_of_lt_of_le (degree_modByMonic_lt q hV) hVdeg
  have hprod : ((X - C X) * r) %ₘ W.map C = (X - C X) * r := by
    refine (modByMonic_eq_self_iff hW').2 ?_
    refine lt_of_le_of_lt (degree_mul_le _ _) ?_
    rw [degree_X_sub_C, degree_eq_natDegree hW'.ne_zero, hW.natDegree_map, hWdeg]
    rcases eq_or_ne r 0 with h0 | h0
    · rw [h0, degree_zero, WithBot.add_bot]
      exact WithBot.bot_lt_coe _
    · rw [degree_eq_natDegree h0] at hrdeg ⊢
      norm_cast at hrdeg ⊢
      omega
  have hcoeff : ((X - C X) * r).coeff (n + 1) = r.coeff n := by
    rw [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul, coeff_eq_zero_of_degree_lt hrdeg, mul_zero,
      sub_zero]
  have e : (X - C X) * q = W.map C * (q /ₘ V) + (-W) • (q /ₘ V) + (X - C X) * r := by
    rw [hr, smul_eq_C_mul, map_neg]
    linear_combination (-(X - C X)) * (modByMonic_add_div q V) + (q /ₘ V) * h
  rw [e]
  simp only [map_add, topCoeff_mul_self hW', zero_add, map_smul, smul_eq_mul, neg_mul,
    map_neg, topCoeff_mul_self hW, neg_zero]
  simp only [topCoeff_apply (W.map C), hprod, hcoeff, topCoeff_apply V, ← hr]

/-- **The double reduction of a symmetric polynomial vanishes.** -/
theorem topCoeff_topCoeff_eq_zero [Algebra ℚ A] {V : A[X][X]} {W : A[X]} {n : ℕ} (hV : V.Monic)
    (hVdeg : V.degree ≤ (n + 1 : ℕ)) (hW : W.Monic) (hWdeg : W.natDegree = n + 2)
    (h : (X - C X) * V = W.map C - C W) {G : A[X][X]} (hG : Bivariate.swap G = G) :
    topCoeff W (n + 1) (topCoeff V n G) = 0 := by
  rw [← topCoeff_topCoeff_factor hV hVdeg hW hWdeg h]
  have hs := topCoeff_topCoeff_swap hW (n + 1) ((X - C X) * G)
  rw [map_mul, map_sub, Bivariate.swap_Y, Bivariate.swap_X, hG,
    show (C X - X : A[X][X]) * G = -((X - C X) * G) by ring, map_neg, map_neg] at hs
  set x := topCoeff W (n + 1) (topCoeff (W.map C) (n + 1) ((X - C X) * G))
  have h2 : IsUnit (2 : A) := by
    rw [← map_ofNat (algebraMap ℚ A)]
    exact (IsUnit.mk0 (2 : ℚ) two_ne_zero).map _
  refine h2.mul_right_eq_zero.1 ?_
  linear_combination -hs

end FoamCat
