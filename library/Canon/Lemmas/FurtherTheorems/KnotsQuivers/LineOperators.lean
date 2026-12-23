import Canon.Lemmas.FurtherTheorems.KnotsQuivers.GaussSums
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Operators on the coordinates of tangles
-/

open Finset MelvinMorton Polynomial

namespace FurtherTheorems.KnotsQuivers

variable {K : Type*} [Field K] (q : K)

/-- The linear form on polynomials that takes the values of `f` on the line `k + l = j`. -/
noncomputable def lineEval (f : ℕ → ℕ → K) (j : ℕ) : K[X] →ₗ[K] K :=
  Polynomial.lsum fun k => LinearMap.toSpanSingleton K K (f k (j - k))

/-- The value at a monomial. -/
theorem lineEval_C_mul_X_pow (f : ℕ → ℕ → K) (j k : ℕ) (c : K) :
    lineEval f j (C c * X ^ k) = c * f k (j - k) := by
  rw [lineEval, Polynomial.lsum_apply, C_mul_X_pow_eq_monomial,
    sum_monomial_index _ _ (by simp), LinearMap.toSpanSingleton_apply, smul_eq_mul]

/-- The value at a multiple. -/
theorem lineEval_C_mul (f : ℕ → ℕ → K) (j : ℕ) (c : K) (P : K[X]) :
    lineEval f j (C c * P) = c * lineEval f j P := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

/-- The value at a power of the variable times a q-Pochhammer symbol. -/
theorem lineEval_X_pow_mul_qPochhammer (f : ℕ → ℕ → K) (j h n : ℕ) (p z : K) :
    lineEval f j (X ^ h * Ring.qPochhammer (C z * X) (C p) n) =
      ∑ u ∈ range (n + 1), gaussBinom p n u * ((-1) ^ u * p ^ u.choose 2 * z ^ u) *
        f (h + u) (j - (h + u)) := by
  rw [← sum_gaussBinom_choose, mul_sum, map_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [← lineEval_C_mul_X_pow]
  congr 1
  simp only [map_gaussBinom, map_mul, map_pow, map_neg, map_one, pow_add]
  ring

/-- The change of basis from ladders to webs. -/
noncomputable def ladderOp (f : ℕ → ℕ → K) (h n : ℕ) : K :=
  (q ^ (2 * h * n))⁻¹ * ∑ u ∈ range (n + 1), gaussBinom (q ^ 2) n u * q ^ u ^ 2 * f (h + u) (n - u)

/-- The crossing of the upward cables, up to the exchange of indices. -/
noncomputable def expandOp (f : ℕ → ℕ → K) (h n : ℕ) : K :=
  ∑ u ∈ range (n + 1), gaussBinom (q ^ 2) n u * (∏ l ∈ range u, ((q ^ 2) ^ n - (q ^ 2) ^ l)) /
    q ^ (2 * h * u + u ^ 2) * f (h + u) (n - u)

/-- The exchange of indices. -/
def swapOp (f : ℕ → ℕ → K) (h n : ℕ) : K := q ^ (2 * h * n) * f n h

/-- The double crossing with the downward cable in the basis of ladders, up to factors. -/
noncomputable def turnOp (f : ℕ → ℕ → K) (h n : ℕ) : K :=
  q ^ (h ^ 2 + 2 * h * n) * lineEval f (h + n) (X ^ h * Ring.qPochhammer X (C (q ^ 2)) n)

/-- The crossing in the basis of ladders. -/
noncomputable def crossOp (f : ℕ → ℕ → K) (h n : ℕ) : K :=
  ((-q) ^ n)⁻¹ * lineEval f (h + n) (Ring.qPochhammer (C (-q) * X) (C (q ^ 2)) h)

variable {q}

/-- `2 * (u choose 2) + u = u ^ 2`. -/
theorem two_mul_choose_two_add (u : ℕ) : 2 * u.choose 2 + u = u ^ 2 := by
  induction u with
  | zero => rfl
  | succ u ih => rw [Nat.choose_succ_succ, Nat.choose_one_right]; nlinarith

/-- A coefficient of `(-q x; q²)_n`. -/
theorem neg_one_pow_mul_choose (q : K) (u : ℕ) :
    (-1) ^ u * (q ^ 2) ^ u.choose 2 * (-q) ^ u = q ^ u ^ 2 := by
  rw [← two_mul_choose_two_add u, pow_add, pow_mul, neg_pow q]
  have hs : ((-1 : K) ^ u) * (-1) ^ u = 1 := by rw [← mul_pow]; simp
  linear_combination ((q ^ 2) ^ u.choose 2 * q ^ u) * hs

/-- The change of basis by a polynomial. -/
theorem ladderOp_eq_lineEval (f : ℕ → ℕ → K) (h n : ℕ) :
    ladderOp q f h n = (q ^ (2 * h * n))⁻¹ *
      lineEval f (h + n) (X ^ h * Ring.qPochhammer (C (-q) * X) (C (q ^ 2)) n) := by
  rw [lineEval_X_pow_mul_qPochhammer, ladderOp]
  congr 1
  exact sum_congr rfl fun u _ => by rw [neg_one_pow_mul_choose, Nat.add_sub_add_left]

/-- The double crossing in the two bases. -/
theorem ladderOp_turnOp (hq : q ≠ 0) (f : ℕ → ℕ → K) :
    ladderOp q (turnOp q f) = expandOp q fun k l => q ^ k ^ 2 * f k l := by
  funext h n
  have h1 : ladderOp q (turnOp q f) h n = q ^ h ^ 2 * lineEval f (h + n) (X ^ h *
      ∑ u ∈ range (n + 1), gaussBinom (C (q ^ 2)) n u *
        ((C (q ^ 2) ^ n * X) ^ u * Ring.qPochhammer X (C (q ^ 2)) (n - u))) := by
    rw [ladderOp, mul_sum, mul_sum, map_sum, mul_sum]
    refine sum_congr rfl fun u hu => ?_
    obtain ⟨s, rfl⟩ : ∃ s, n = u + s := ⟨n - u, by have := mem_range.1 hu; omega⟩
    rw [turnOp, Nat.add_sub_cancel_left, Nat.add_assoc h u s,
      show X ^ h * (gaussBinom (C (q ^ 2)) (u + s) u * ((C (q ^ 2) ^ (u + s) * X) ^ u *
        Ring.qPochhammer X (C (q ^ 2)) s)) = C (gaussBinom (q ^ 2) (u + s) u *
          ((q ^ 2) ^ (u + s)) ^ u) * (X ^ (h + u) * Ring.qPochhammer X (C (q ^ 2)) s) by
        simp only [map_gaussBinom, map_mul, map_pow, pow_add]; ring, lineEval_C_mul]
    field_simp
    ring
  rw [h1, sum_gaussBinom_mul_pow, expandOp, mul_sum, map_sum, mul_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [show X ^ h * (gaussBinom (C (q ^ 2)) n u * (X ^ u *
      ∏ l ∈ range u, (C (q ^ 2) ^ n - C (q ^ 2) ^ l))) =
      C (gaussBinom (q ^ 2) n u * ∏ l ∈ range u, ((q ^ 2) ^ n - (q ^ 2) ^ l)) * X ^ (h + u) by
    simp only [map_gaussBinom, map_mul, map_pow, map_prod, map_sub, pow_add]; ring,
    lineEval_C_mul_X_pow, Nat.add_sub_add_left]
  field_simp
  ring

/-- Cutting a q-Pochhammer symbol after its first factors. -/
theorem qPochhammer_add {R : Type*} [CommRing R] (x p : R) (m n : ℕ) :
    Ring.qPochhammer x p (m + n) = Ring.qPochhammer x p m * Ring.qPochhammer (p ^ m * x) p n := by
  simp only [Ring.qPochhammer, prod_range_add, pow_add]
  exact congrArg _ (prod_congr rfl fun i _ => by ring)

/-- The crossing in the two bases. -/
theorem expandOp_swapOp_ladderOp (hq : q ≠ 0) (f : ℕ → ℕ → K) :
    expandOp q (swapOp q (ladderOp q f)) = ladderOp q (crossOp q f) := by
  have h0 : expandOp q (swapOp q (ladderOp q f)) = ladderOp q (turnOp q fun k l =>
      (q ^ k ^ 2)⁻¹ * swapOp q (ladderOp q f) k l) := by
    rw [ladderOp_turnOp hq]
    congr 1
    funext k l
    rw [mul_inv_cancel_left₀ (pow_ne_zero _ hq)]
  rw [h0]
  congr 1
  funext h n
  have hX : (X : K[X]) = C 1 * X := by simp
  rw [turnOp, hX, ← hX, show Ring.qPochhammer (X : K[X]) (C (q ^ 2)) n =
    Ring.qPochhammer (C 1 * X) (C (q ^ 2)) n by rw [← hX], lineEval_X_pow_mul_qPochhammer, crossOp,
    eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ (neg_ne_zero.2 hq)),
    ← mul_one (Ring.qPochhammer (C (-q) * X) (C (q ^ 2)) h),
    ← sum_gaussBinom_pow_mul (C (q ^ 2)) n (C (q ^ 2) ^ h * (C (-q) * X)), mul_sum, mul_sum,
    mul_sum, map_sum]
  refine sum_congr rfl fun v hv => ?_
  obtain ⟨s, rfl⟩ : ∃ s, n = v + s := ⟨n - v, by have := mem_range.1 hv; omega⟩
  have hA : (q ^ 2) ^ v.choose 2 * q ^ v = q ^ v ^ 2 := by
    rw [← pow_mul, ← pow_add, two_mul_choose_two_add]
  rw [swapOp, ladderOp_eq_lineEval, Nat.add_sub_add_left, Nat.add_sub_cancel_left,
    show s + (h + v) = h + (v + s) by omega,
    show Ring.qPochhammer (C (-q) * X) (C (q ^ 2)) h * (gaussBinom (C (q ^ 2)) (v + s) v *
      ((C (q ^ 2) ^ h * (C (-q) * X)) ^ s *
        Ring.qPochhammer (C (q ^ 2) ^ h * (C (-q) * X)) (C (q ^ 2)) v)) =
      C (gaussBinom (q ^ 2) (v + s) v * ((q ^ 2) ^ h * (-q)) ^ s) *
        (X ^ s * Ring.qPochhammer (C (-q) * X) (C (q ^ 2)) (h + v)) by
      rw [qPochhammer_add]
      simp only [map_gaussBinom, map_mul, map_pow]; ring, lineEval_C_mul]
  generalize lineEval f _ _ = L
  have hs : ((-1 : K) ^ v) * (-1) ^ v = 1 := by rw [← mul_pow]; simp
  rw [show (-q) ^ (v + s) = (-1) ^ v * q ^ v * (-q) ^ s by rw [pow_add, neg_pow q v],
    show (q ^ (2 * s * (h + v)))⁻¹ * L = (q ^ (2 * (h + v) * s))⁻¹ * L by ring_nf,
    mul_inv_cancel_left₀ (pow_ne_zero _ hq),
    show q ^ (h + v) ^ 2 = q ^ h ^ 2 * q ^ (2 * h * v) * q ^ v ^ 2 by ring, ← hA, mul_pow]
  field_simp
  linear_combination (q ^ (2 * h * v) * (-q) ^ s * q ^ (2 * h * s) * q ^ h ^ 2 *
    gaussBinom (q ^ 2) (v + s) v * L) * hs

/-- The value at a q-Pochhammer symbol times a polynomial. -/
theorem lineEval_qPochhammer_mul_sum (f : ℕ → ℕ → K) (j a b : ℕ) (p z : K) (c : ℕ → K) :
    lineEval f j (Ring.qPochhammer (C z * X) (C p) a * ∑ i ∈ range b, C (c i) * X ^ i) =
      ∑ m ∈ range (a + 1), ∑ i ∈ range b,
        gaussBinom p a m * ((-1) ^ m * p ^ m.choose 2 * z ^ m) * c i * f (m + i) (j - (m + i)) := by
  rw [mul_sum, map_sum, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [show Ring.qPochhammer (C z * X) (C p) a * (C (c i) * X ^ i) =
    C (c i) * (X ^ i * Ring.qPochhammer (C z * X) (C p) a) by ring, lineEval_C_mul,
    lineEval_X_pow_mul_qPochhammer, mul_sum]
  exact sum_congr rfl fun m _ => by rw [add_comm i m]; ring

/-- The sum behind the square of a crossing. -/
theorem sum_gaussBinom_ladder (q : K) (n : ℕ) (y : K[X]) :
    ∑ u ∈ range (n + 1), gaussBinom (C (q ^ 2)) n u * (C (q ^ u ^ 2 * (-q) ^ u) *
        Ring.qPochhammer y (C (q ^ 2)) u) =
      ∑ u ∈ range (n + 1), C (gaussBinom (q ^ 2) n u * q ^ (2 * u ^ 2) *
        Ring.qPochhammer ((q ^ 2) ^ (u + 1)) (q ^ 2) (n - u)) * y ^ u := by
  have h := sum_gaussBinom_choose_mul (C (q ^ 2)) n (C (q ^ 2)) y
  refine Eq.trans (sum_congr rfl fun u _ => ?_) (h.trans (sum_congr rfl fun u _ => ?_))
  · rw [← two_mul_choose_two_add u, neg_pow q]
    simp only [map_mul, map_pow, map_neg, map_one]
    ring
  · rw [← two_mul_choose_two_add u]
    simp only [map_mul, map_pow, map_gaussBinom, Ring.qPochhammer, map_prod, map_sub, map_one]
    rw [prod_congr rfl fun j _ => show (1 : K[X]) - C q ^ 2 * (C q ^ 2) ^ u * (C q ^ 2) ^ j =
      1 - (C q ^ 2) ^ (u + 1) * (C q ^ 2) ^ j by ring]
    ring

/-- The square of a crossing in the basis of ladders. -/
theorem crossOp_crossOp (hq : q ≠ 0) (f : ℕ → ℕ → K) (h n : ℕ) :
    crossOp q (crossOp q f) h n = ((-q) ^ (2 * n + h))⁻¹ * ∑ u ∈ range (h + 1),
      gaussBinom (q ^ 2) h u * q ^ (2 * u ^ 2) *
        Ring.qPochhammer ((q ^ 2) ^ (u + 1)) (q ^ 2) (h - u) * (-q) ^ u * f u (h + n - u) := by
  have h1 : crossOp q (crossOp q f) h n = ((-q) ^ (2 * n + h))⁻¹ * lineEval f (h + n)
      (∑ u ∈ range (h + 1), gaussBinom (C (q ^ 2)) h u * (C (q ^ u ^ 2 * (-q) ^ u) *
        Ring.qPochhammer (C (-q) * X) (C (q ^ 2)) u)) := by
    rw [crossOp, ← one_mul (Ring.qPochhammer _ _ _), ← pow_zero X, lineEval_X_pow_mul_qPochhammer,
      map_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun u hu => ?_
    have hu' := mem_range.1 hu
    rw [zero_add, crossOp, show u + (h + n - u) = h + n by omega,
      show gaussBinom (C (q ^ 2)) h u * (C (q ^ u ^ 2 * (-q) ^ u) *
        Ring.qPochhammer (C (-q) * X) (C (q ^ 2)) u) = C (gaussBinom (q ^ 2) h u *
          (q ^ u ^ 2 * (-q) ^ u)) * Ring.qPochhammer (C (-q) * X) (C (q ^ 2)) u by
        simp only [map_gaussBinom, map_mul, map_pow]; ring, lineEval_C_mul,
      neg_one_pow_mul_choose, show 2 * n + h = n + (h + n - u) + u by omega, pow_add, pow_add]
    have := neg_ne_zero.2 hq
    field_simp
  rw [h1, sum_gaussBinom_ladder, map_sum]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, lineEval_C_mul_X_pow]

/-- A crossing of ladders in the basis of webs. -/
theorem ladderOp_crossOp (hq : q ≠ 0) (f : ℕ → ℕ → K) (h n : ℕ) :
    ladderOp q (crossOp q f) h n = (q ^ (2 * h * n) * (-q) ^ n)⁻¹ *
      ∑ m ∈ range (h + 1), ∑ i ∈ range (n + 1), gaussBinom (q ^ 2) h m * q ^ m ^ 2 *
        (gaussBinom (q ^ 2) n i * q ^ (2 * i ^ 2) *
          Ring.qPochhammer ((q ^ 2) ^ (i + 1)) (q ^ 2) (n - i) * (-q) ^ i * q ^ (2 * h * i)) *
        f (m + i) (h + n - (m + i)) := by
  have h1 : ladderOp q (crossOp q f) h n = (q ^ (2 * h * n) * (-q) ^ n)⁻¹ * lineEval f (h + n)
      (Ring.qPochhammer (C (-q) * X) (C (q ^ 2)) h * ∑ u ∈ range (n + 1),
        gaussBinom (C (q ^ 2)) n u * (C (q ^ u ^ 2 * (-q) ^ u) *
          Ring.qPochhammer (C (q ^ 2) ^ h * (C (-q) * X)) (C (q ^ 2)) u)) := by
    rw [ladderOp, mul_sum, mul_sum, map_sum, mul_sum]
    refine sum_congr rfl fun u hu => ?_
    have hu' := mem_range.1 hu
    rw [crossOp, show h + u + (n - u) = h + n by omega,
      show Ring.qPochhammer (C (-q) * X) (C (q ^ 2)) h * (gaussBinom (C (q ^ 2)) n u *
        (C (q ^ u ^ 2 * (-q) ^ u) *
          Ring.qPochhammer (C (q ^ 2) ^ h * (C (-q) * X)) (C (q ^ 2)) u)) =
        C (gaussBinom (q ^ 2) n u * (q ^ u ^ 2 * (-q) ^ u)) *
          Ring.qPochhammer (C (-q) * X) (C (q ^ 2)) (h + u) by
        rw [qPochhammer_add]
        simp only [map_gaussBinom, map_mul, map_pow]; ring, lineEval_C_mul,
      show (-q) ^ n = (-q) ^ (n - u) * (-q) ^ u by rw [← pow_add]; congr 1; omega]
    have := neg_ne_zero.2 hq
    field_simp
  rw [h1, sum_gaussBinom_ladder, sum_congr rfl fun i _ => show C (gaussBinom (q ^ 2) n i *
    q ^ (2 * i ^ 2) * Ring.qPochhammer ((q ^ 2) ^ (i + 1)) (q ^ 2) (n - i)) *
      (C (q ^ 2) ^ h * (C (-q) * X)) ^ i = C (gaussBinom (q ^ 2) n i * q ^ (2 * i ^ 2) *
        Ring.qPochhammer ((q ^ 2) ^ (i + 1)) (q ^ 2) (n - i) * (-q) ^ i *
          q ^ (2 * h * i)) * X ^ i by
      simp only [map_mul, map_pow]; ring, lineEval_qPochhammer_mul_sum]
  congr 1
  exact sum_congr rfl fun m _ => sum_congr rfl fun i _ => by rw [neg_one_pow_mul_choose]

/-- A double crossing followed by a crossing in the basis of ladders. -/
theorem crossOp_turnOp (f : ℕ → ℕ → K) (h n : ℕ) :
    crossOp q (turnOp q f) h n = ((-q) ^ n)⁻¹ *
      ∑ v ∈ range (n + 1), ∑ i ∈ range (h + 1), gaussBinom (q ^ 2) n v *
        ((-1) ^ v * (q ^ 2) ^ v.choose 2) * (gaussBinom (q ^ 2) h i *
          (∏ l ∈ range i, ((q ^ 2) ^ h - (q ^ 2) ^ l)) * q ^ (2 * n * i)) *
        f (v + i) (h + n - (v + i)) := by
  have h1 : crossOp q (turnOp q f) h n = ((-q) ^ n)⁻¹ * lineEval f (h + n)
      (Ring.qPochhammer (C 1 * X) (C (q ^ 2)) n * ∑ u ∈ range (h + 1),
        gaussBinom (C (q ^ 2)) h u * ((C (q ^ 2) ^ h * (C (q ^ 2) ^ n * X)) ^ u *
          Ring.qPochhammer (C (q ^ 2) ^ n * X) (C (q ^ 2)) (h - u))) := by
    rw [crossOp, ← one_mul (Ring.qPochhammer (C (-q) * X) _ _), ← pow_zero X,
      lineEval_X_pow_mul_qPochhammer]
    congr 1
    rw [mul_sum, map_sum]
    refine sum_congr rfl fun u hu => ?_
    have hu' := mem_range.1 hu
    rw [neg_one_pow_mul_choose, zero_add, turnOp, show u + (h + n - u) = h + n by omega,
      show h + n - u = n + (h - u) by omega, qPochhammer_add, C_1, one_mul,
      show Ring.qPochhammer X (C (q ^ 2)) n * (gaussBinom (C (q ^ 2)) h u *
        ((C (q ^ 2) ^ h * (C (q ^ 2) ^ n * X)) ^ u *
          Ring.qPochhammer (C (q ^ 2) ^ n * X) (C (q ^ 2)) (h - u))) =
        C (gaussBinom (q ^ 2) h u * (q ^ u ^ 2 * q ^ (u ^ 2 + 2 * u * (n + (h - u))))) *
          (X ^ u * (Ring.qPochhammer X (C (q ^ 2)) n *
            Ring.qPochhammer (C (q ^ 2) ^ n * X) (C (q ^ 2)) (h - u))) by
        obtain ⟨s, rfl⟩ : ∃ s, h = u + s := ⟨h - u, by omega⟩
        rw [Nat.add_sub_cancel_left]
        simp only [map_gaussBinom, map_mul, map_pow]; ring, lineEval_C_mul]
    ring
  rw [h1, sum_gaussBinom_mul_pow, sum_congr rfl fun i _ => show gaussBinom (C (q ^ 2)) h i *
    ((C (q ^ 2) ^ n * X) ^ i * ∏ l ∈ range i, (C (q ^ 2) ^ h - C (q ^ 2) ^ l)) =
      C (gaussBinom (q ^ 2) h i * (∏ l ∈ range i, ((q ^ 2) ^ h - (q ^ 2) ^ l)) *
        q ^ (2 * n * i)) * X ^ i by
      simp only [map_gaussBinom, map_mul, map_pow, map_prod, map_sub]; ring,
    lineEval_qPochhammer_mul_sum]
  simp only [one_pow, mul_one]

end FurtherTheorems.KnotsQuivers
