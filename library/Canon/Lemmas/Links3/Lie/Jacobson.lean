/-
Jacobson's formula for the `p`-th power of a sum.
-/
import Canon.RepresentationTheory.Modular.Localization.BMR
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Nat.Choose.Dvd

/-!
# Jacobson's formula

In an associative algebra of characteristic `p` the difference `(x + y) ^ p - x ^ p - y ^ p` is a
sum of iterated commutators of `x` and `y`. So the `p`-th powers make the algebra a restricted Lie
algebra.

The proof compares the coefficients of the derivative of `(x t + y) ^ p`, a polynomial in a central
variable `t`. This derivative is the `(p - 1)`-fold commutator of `x` with `x t + y`.

## Main results

* `Published3.Jacobson.add_pow_eq`: the formula.
* `Published3.Jacobson.ad_pow`: the `p`-th power of `ad a` is `ad (a ^ p)`.
* `Published3.Jacobson.powerMap`: the `p`-th powers as the `p`-th power map of a Lie algebra.
-/

open Polynomial LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Published3.Jacobson

variable {p : ℕ} [hp : Fact p.Prime]

section Power

variable {R : Type*} [Ring R] [CharP R p]

/-- In characteristic `p` the binomial coefficients of `p - 1` are signs. -/
theorem choose_pred {m : ℕ} (hm : m < p) : ((p - 1).choose m : R) = (-1) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := ih (by omega)
    have h2 : ((p.choose (m + 1) : ℕ) : R) = 0 :=
      (CharP.cast_eq_zero_iff R p _).2 (Nat.Prime.dvd_choose_self hp.out (by omega) hm)
    have h3 : p.choose (m + 1) = (p - 1).choose m + (p - 1).choose (m + 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hp.out.one_le]
      rw [Nat.choose_succ_succ]
    rw [h3, Nat.cast_add, h1] at h2
    rw [pow_succ, mul_neg_one]
    exact eq_neg_of_add_eq_zero_right h2

/-- In characteristic `p` the power `(a - b) ^ (p - 1)` is the sum of all `a ^ i * b ^ (p - 1 - i)`.
-/
theorem sub_pow_pred {a b : R} (h : Commute a b) :
    (a - b) ^ (p - 1) = ∑ i ∈ Finset.range p, a ^ i * b ^ (p - 1 - i) := by
  have hp0 := hp.out.pos
  have h1 : (-1 : R) ^ (p - 1) = 1 := by
    rw [← choose_pred (p := p) (by omega), Nat.choose_self, Nat.cast_one]
  rw [sub_eq_add_neg, h.neg_right.add_pow, Nat.sub_add_cancel hp.out.one_le]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  have h2 : (-1 : R) ^ (p - 1 - i) * (-1) ^ i = 1 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega), h1]
  rw [choose_pred (p := p) hi, neg_pow b]
  rcases neg_one_pow_eq_or R i with h3 | h3
  · rw [h3, mul_one] at h2
    rw [h3, h2, one_mul, mul_one]
  · rw [h3, mul_neg_one, neg_eq_iff_eq_neg] at h2
    rw [h3, h2, neg_one_mul, mul_neg_one, mul_neg, neg_neg]

omit hp [CharP R p] in
/-- The derivative of a power of a polynomial over a ring that need not be commutative. -/
theorem derivative_pow_eq_sum (u : R[X]) (n : ℕ) :
    derivative (u ^ n) = ∑ i ∈ Finset.range n, u ^ i * derivative u * u ^ (n - 1 - i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, derivative_mul, ih, Finset.sum_range_succ, Finset.sum_mul]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    rw [mul_assoc, ← pow_succ]
    congr 2
    omega

end Power

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

variable (k) in
/-- The iterated commutator of `x` with `x t + y` is a sum over the words in `x` and `y`. -/
theorem commutator_pow (x y : A) (n : ℕ) :
    ((LinearMap.mulLeft k (C x * X + C y) - LinearMap.mulRight k (C x * X + C y)) ^ n :
      Module.End k A[X]) (C x) =
      ∑ w : Fin n → Bool, C ((List.ofFn w).foldr (fun b z => ⁅if b then x else y, z⁆) x) *
        X ^ (List.ofFn w).count true := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_sum, ← (Fin.consEquiv fun _ => Bool).sum_comp,
      Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    have h : ∀ b : Bool, List.ofFn (Fin.cons b w : Fin (n + 1) → Bool) = b :: List.ofFn w := fun b =>
      List.ofFn_cons b w
    change _ = C ((List.ofFn (Fin.cons true w : Fin (n + 1) → Bool)).foldr _ x) * X ^
      (List.ofFn (Fin.cons true w : Fin (n + 1) → Bool)).count true +
        C ((List.ofFn (Fin.cons false w : Fin (n + 1) → Bool)).foldr _ x) * X ^
      (List.ofFn (Fin.cons false w : Fin (n + 1) → Bool)).count true
    rw [h, h, List.count_cons_self, List.count_cons_of_ne (by decide), List.foldr_cons,
      List.foldr_cons]
    generalize (List.ofFn w).foldr (fun b z => ⁅if b then x else y, z⁆) x = z
    generalize (List.ofFn w).count true = m
    change (C x * X + C y) * (C z * X ^ m) - C z * X ^ m * (C x * X + C y) =
      C (x * z - z * x) * X ^ (m + 1) + C (y * z - z * y) * X ^ m
    have h1 : ∀ a : A, X ^ m * C a = C a * X ^ m := fun a => X_pow_mul_C a m
    rw [add_mul, mul_add, mul_assoc (C z) (X ^ m) (C x * X), ← mul_assoc (X ^ m) (C x) X, h1,
      mul_assoc (C z) (X ^ m) (C y), h1, mul_assoc (C x) X, ← mul_assoc X (C z), X_mul_C]
    simp only [C_sub, C_mul, sub_mul, pow_succ', mul_assoc]
    rw [← (commute_X_pow X m).eq]
    abel

variable [CharP k p]

/-- **Jacobson's formula** for the `p`-th power of a sum. -/
theorem add_pow_eq (x y : A) : (x + y) ^ p = x ^ p + y ^ p + jacobsonSum k p x y := by
  cases subsingleton_or_nontrivial A with
  | inl h => exact Subsingleton.elim _ _
  | inr h =>
  have hp0 := hp.out.pos
  let u : A[X] := C x * X + C y
  have : CharP (Module.End k A[X]) p :=
    charP_of_injective_algebraMap (FaithfulSMul.algebraMap_injective k _) p
  have hu : derivative u = C x := by simp [u]
  -- the derivative of the power of `x t + y`
  have hd : derivative (u ^ p) =
      ∑ w : Fin (p - 1) → Bool, C ((List.ofFn w).foldr (fun b z => ⁅if b then x else y, z⁆) x) *
        X ^ (List.ofFn w).count true := by
    rw [← commutator_pow k, sub_pow_pred (LinearMap.commute_mulLeft_right (R := k) _ _),
      derivative_pow_eq_sum, hu, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Module.End.mul_apply, LinearMap.pow_mulRight, LinearMap.pow_mulLeft]
    exact mul_assoc _ _ _
  -- it determines all coefficients but the first and the last
  have hc : ∀ i < p - 1, (u ^ p).coeff (i + 1) =
      ((i + 1 : ℕ) : k)⁻¹ • (derivative (u ^ p)).coeff i := by
    intro i hi
    have hk : ((i + 1 : ℕ) : k) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff k p]
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i) (by omega)
    rw [coeff_derivative, ← Nat.cast_succ, (Nat.cast_commute _ _).symm.eq, ← nsmul_eq_mul,
      ← Nat.cast_smul_eq_nsmul k, inv_smul_smul₀ hk]
  have h0 : (u ^ p).coeff 0 = y ^ p := by
    change constantCoeff (u ^ p) = _
    rw [map_pow]
    simp [u]
  have hdeg : u.natDegree ≤ 1 := natDegree_linear_le
  have h1 : (u ^ p).coeff p = x ^ p := by
    have := coeff_pow_of_natDegree_le (m := p) hdeg
    rw [mul_one] at this
    rw [this]
    simp [u]
  have hs : (x + y) ^ p = ∑ i ∈ Finset.range (p + 1), (u ^ p).coeff i := by
    have h2 : eval 1 (u ^ p) = (x + y) ^ p := by
      change eval₂RingHom' (RingHom.id A) 1 (fun a => Commute.one_right a) (u ^ p) = _
      rw [map_pow]
      congr 1
      simp [u]
    have h3 : (u ^ p).natDegree < p + 1 :=
      Nat.lt_succ_of_le ((natDegree_pow_le_of_le p hdeg).trans_eq (mul_one p))
    rw [← h2, eval_eq_sum_range' h3]
    simp
  have hJ : ∑ i ∈ Finset.range (p - 1), (u ^ p).coeff (i + 1) = jacobsonSum k p x y := by
    rw [Finset.sum_congr rfl fun i hi => hc i (Finset.mem_range.1 hi), hd, jacobsonSum]
    simp only [finsetSum_coeff, coeff_C_mul_X_pow, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with hw
    · rfl
    · have hl : (List.ofFn w).count true ≤ p - 1 :=
        List.count_le_length.trans_eq List.length_ofFn
      rw [show (List.ofFn w).count true + 1 = p by omega, CharP.cast_eq_zero, inv_zero, zero_smul]
  have h4 := Finset.sum_range_succ' (fun i => (u ^ p).coeff i) (p - 1)
  rw [Nat.sub_add_cancel hp.out.one_le, hJ, h0] at h4
  rw [hs, Finset.sum_range_succ, h1, h4]
  abel

/-- In an associative algebra of characteristic `p` the `p`-th power of `ad a` is `ad (a ^ p)`. -/
theorem ad_pow (a : A) : ad k A (a ^ p) = ad k A a ^ p := by
  cases subsingleton_or_nontrivial A with
  | inl h => exact LinearMap.ext fun _ => Subsingleton.elim _ _
  | inr h =>
  have : CharP (Module.End k A) p :=
    charP_of_injective_algebraMap (FaithfulSMul.algebraMap_injective k _) p
  have h1 : ∀ b : A, ad k A b = LinearMap.mulLeft k b - LinearMap.mulRight k b := fun _ => rfl
  rw [h1, h1, sub_pow_char_of_commute (p := p) (LinearMap.commute_mulLeft_right (R := k) _ _),
    LinearMap.pow_mulLeft, LinearMap.pow_mulRight]

/-- The `p`-th powers of an associative algebra as a `p`-th power map of its Lie algebra. -/
def powerMap (k A : Type*) [Field k] [Ring A] [Algebra k A] (p : ℕ) [Fact p.Prime] [CharP k p] :
    PMap k A p where
  toFun a := a ^ p
  map_smul' c a := smul_pow c a p
  ad_map' := ad_pow
  map_add' := add_pow_eq

end Published3.Jacobson
