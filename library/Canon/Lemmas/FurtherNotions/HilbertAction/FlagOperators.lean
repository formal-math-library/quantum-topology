/-
The operators of all slopes in a representation of half of the elliptic Hall algebra.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.FlagNeighbours
import Canon.Lemmas.FurtherNotions.HilbertAction.FlagRay
import Canon.Lemmas.FurtherNotions.HilbertAction.FlagSeries

/-!
# The operators of all slopes

A representation of half of the elliptic Hall algebra in which the `u_(1,m)` add a box to a diagram
takes the generators `u_(N,M)` of all slopes to the operators that add `N` boxes, with the exponents
`⌊i M / N⌋ - ⌊(i - 1) M / N⌋`.

## Main definitions

* `FurtherNotions.HilbertAction.FlagRelations q t D P`: the relations between the operators that add
  boxes.

## Main results

* `FurtherNotions.HilbertAction.FlagRelations.smul_hallImage`: the images of the generators.
-/

noncomputable section

namespace FurtherNotions.HilbertAction

open Finset EllipticHall EllipticHall.HallAlgebra FurtherTheory

variable {K : Type*} [Field K] {q t : K} {E : Type*} [Ring E] [Algebra K E]

/-- The image of a list repeated `n` times, and `1` for `n = 0`. -/
def repeated (D : List ℤ → E) (l : List ℤ) : ℕ → E
  | 0 => 1
  | n + 1 => D (repeatList l l n)

/-- The relations between the operators `D l` that add boxes with the exponents of the list `l`, and
the sums `P c l n` for the list `l` repeated `n + 1` times. -/
structure FlagRelations (q t : K) (D : List ℤ → E) (P : K → List ℤ → ℕ → E) : Prop where
  commutator {v w : List ℤ} (h : Neighbours v w) :
    D w * D v - D v * D w = -((1 - q) * (1 - t)) • D (v ++ w)
  commutator_repeatList {v w : List ℤ} (h : Neighbours v w) (n : ℕ) :
    D (repeatList (v ++ w) w n) * D v - D v * D (repeatList (v ++ w) w n) =
      -((1 - q) * (1 - t)) • P 1 (v ++ w) n
  commutator_repeatList_singleton (m : ℤ) (n : ℕ) :
    D (repeatList [m] [m + 1] n) * D [m - 1] - D [m - 1] * D (repeatList [m] [m + 1] n) =
      -((1 - q) * (1 - t)) • P 1 [m] (n + 1)
  sum_mul_repeated {c w : K} (h : c * w = q * t) {l : List ℤ} (hl : l ≠ []) (n : ℕ) :
    ∑ p ∈ antidiagonal n, w ^ p.1 • (P c l p.1 * repeated D l p.2) =
      (∑ i ∈ range (n + 1), w ^ i) • repeated D l (n + 1)

/-- The exponents of a multiple of a vector and a neighbour of it. -/
theorem slopeExponents_mul_add {n a : ℕ} {m b : ℤ} (hn : 0 < n) (ha : 0 < a)
    (h : n * b - a * m = 1) (k : ℕ) : slopeExponents (k * n + a) (k * m + b) =
      repeatList (slopeExponents n m) (slopeExponents a b) k := by
  induction k with
  | zero => simp [repeatList]
  | succ k ih =>
    rw [repeatList, ← ih, ← slopeExponents_add hn (by omega) (by push_cast; linear_combination h)]
    congr 1
    · ring
    · push_cast
      ring

namespace FlagRelations

variable {D : List ℤ → E} {P : K → List ℤ → ℕ → E} (h : FlagRelations q t D P)
  (hq0 : q ≠ 0) (ht0 : t ≠ 0) (hq : ∀ k : ℕ, 0 < k → q ^ k ≠ 1) (ht : t ≠ 1)
  (hqt : ∀ k : ℕ, 0 < k → (q * t) ^ k ≠ 1)

include h

/-- The first recursion for the repeated lists. -/
theorem repeated_succ (hqt : q * t ≠ 0) {l : List ℤ} (hl : l ≠ []) (k : ℕ) :
    repeated D l (k + 1) = ∑ r ∈ range (k + 1), ((1 - (q * t)⁻¹) * (q * t)⁻¹ ^ (k - r)) •
      (P 1 l r * repeated D l (k - r)) + (q * t)⁻¹ ^ (k + 1) • repeated D l (k + 1) := by
  have h1 := h.sum_mul_repeated (one_mul (q * t)) hl k
  have h2 := geom_sum_mul (q * t) (k + 1)
  generalize q * t = Q at *
  have h3 (n : ℕ) : Q⁻¹ ^ n * Q ^ n = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hqt, one_pow]
  have h4 : ∀ r ∈ range (k + 1), ((1 - Q⁻¹) * Q⁻¹ ^ (k - r)) • (P 1 l r * repeated D l (k - r)) =
      ((1 - Q⁻¹) * Q⁻¹ ^ k) • Q ^ r • (P 1 l r * repeated D l (k - r)) := fun r hr => by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (mem_range.1 hr))
    rw [smul_smul, Nat.add_sub_cancel_left, pow_add]
    congr 1
    linear_combination -((1 - Q⁻¹) * Q⁻¹ ^ s) * h3 r
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h1
  rw [sum_congr rfl h4, ← smul_sum, h1, smul_smul, ← add_smul, eq_comm]
  refine (congrArg (· • _) ?_).trans (one_smul K _)
  linear_combination Q⁻¹ ^ (k + 1) * h2 + h3 (k + 1) -
    Q⁻¹ ^ k * (∑ i ∈ range (k + 1), Q ^ i) * inv_mul_cancel₀ hqt

include hq0 hq ht hqt

/-- The images of the generators of primitive vectors. -/
theorem smul_hallImage [CharZero K] {A : nonnegative q⁻¹ t →ₐ[K] E}
    (hA : ∀ m : ℤ, hallImage A (1, m) = D [m]) {N : ℕ} (hN : 0 < N) {M : ℤ}
    (hg : Int.gcd N M = 1) : -((1 - q) * (1 - t)) • hallImage A (N, M) =
      (-((1 - q) * (1 - t))) ^ N • D (slopeExponents N M) := by
  have hc : -((1 - q) * (1 - t)) ≠ 0 := neg_ne_zero.2 (mul_ne_zero
    (sub_ne_zero.2 fun e => hq 1 one_pos (by rw [pow_one, e])) (sub_ne_zero.2 ht.symm))
  induction N using Nat.strong_induction_on generalizing M with
  | _ N ih =>
  rcases (Nat.succ_le_of_lt hN).eq_or_lt with rfl | hN1
  · rw [Nat.succ_eq_add_one, zero_add, pow_one, slopeExponents_one, ← hA, Nat.cast_one]
  · obtain ⟨a, a', b, b', ha, ha', h1, rfl, rfl⟩ := exists_add_eq_of_gcd_eq_one hN1 hg
    have h2 := ih a (by omega) ha (M := b) (by
      refine Int.isCoprime_iff_gcd_eq_one.1 ⟨b', -a', ?_⟩
      linear_combination h1)
    have h3 := ih a' (by omega) ha' (M := b') (by
      refine Int.isCoprime_iff_gcd_eq_one.1 ⟨-b, a, ?_⟩
      linear_combination h1)
    have h4 := hallImage_add (q := q⁻¹) (t := t) (fun k hk e => hq k hk (by
      rwa [inv_pow, inv_eq_one] at e)) ht (fun e => hqt 1 one_pos (by
        rw [pow_one, ← e, mul_inv_cancel₀ hq0])) A (x := (a, b)) (y := (a', b')) (by simp)
      (by simp) (by simp only [det]; linear_combination h1)
    have h5 := h.commutator (neighbours_slopeExponents ha ha' h1)
    rw [← slopeExponents_add ha ha' h1] at h5
    have h6 : (((a + a' : ℕ) : ℤ), b + b') = ((a : ℤ), b) + ((a' : ℤ), b') := by simp
    rw [h6, h4, ← (IsUnit.mk0 _ hc).smul_left_cancel]
    generalize -((1 - q) * (1 - t)) = c at *
    have h7 : c • c • (hallImage A (a', b') * hallImage A (a, b) -
        hallImage A (a, b) * hallImage A (a', b')) =
        (c • hallImage A (a', b')) * (c • hallImage A (a, b)) -
          (c • hallImage A (a, b)) * (c • hallImage A (a', b')) := by
      simp only [smul_mul_assoc, mul_smul_comm, smul_sub]
    rw [h7, h2, h3]
    simp only [smul_mul_assoc, mul_smul_comm]
    rw [smul_smul, smul_smul, mul_comm (c ^ a'), ← smul_sub, h5, smul_smul, smul_smul]
    congr 1
    ring

include ht0

/-- The coefficients of the exponential series of a ray. -/
private theorem raySeries_eq [CharZero K] {A : nonnegative q⁻¹ t →ₐ[K] E}
    (hA : ∀ m : ℤ, hallImage A (1, m) = D [m]) {n : ℕ} (hn : 0 < n) {m : ℤ}
    (hg : Int.gcd n m = 1) {θ : ℕ → E}
    (h1 : θ 1 = ((1 - q⁻¹) * (1 - t⁻¹) * (1 - q⁻¹⁻¹ * t)) • hallImage A (n, m))
    (h2 : ∀ (x y : ℤ × ℤ) (d : ℕ), 0 ≤ x.1 → 0 ≤ y.1 → deg x = 1 → IsEmptyTriangle x y →
      x + y = (d : ℤ) • ((n : ℤ), m) → ((1 - q⁻¹) * (1 - t⁻¹) * (1 - q⁻¹⁻¹ * t)) •
        (hallImage A y * hallImage A x - hallImage A x * hallImage A y) =
          (Int.sign (det x y) : K) • θ d) (k : ℕ) :
    θ (k + 1) = ((1 - (q * t)⁻¹) * (-((1 - q) * (1 - t))) ^ ((k + 1) * n)) •
      P 1 (slopeExponents n m) k := by
  have hc : -((1 - q) * (1 - t)) ≠ 0 := neg_ne_zero.2 (mul_ne_zero
    (sub_ne_zero.2 fun e => hq 1 one_pos (by rw [pow_one, e])) (sub_ne_zero.2 ht.symm))
  have hα : (1 - q⁻¹) * (1 - t⁻¹) * (1 - q⁻¹⁻¹ * t) =
      (1 - (q * t)⁻¹) * -((1 - q) * (1 - t)) := by
    rw [inv_inv]
    field_simp
    ring
  rw [hα] at h1 h2
  have key : ∀ (a a' : ℕ) (b b' : ℤ), 0 < a → 0 < a' → a + a' = (k + 1) * n →
      b + b' = (k + 1) * m → a * m - b * n = 1 →
      D (slopeExponents a' b') * D (slopeExponents a b) -
        D (slopeExponents a b) * D (slopeExponents a' b') =
          -((1 - q) * (1 - t)) • P 1 (slopeExponents n m) k →
      θ (k + 1) = ((1 - (q * t)⁻¹) * (-((1 - q) * (1 - t))) ^ ((k + 1) * n)) •
        P 1 (slopeExponents n m) k := fun a a' b b' ha ha' e1 e2 e3 e4 => by
    have e5 : (a : ℤ) + a' = (k + 1) * n := by exact_mod_cast e1
    have e6 : ((a' : ℤ), b') = ((k + 1 : ℕ) : ℤ) • ((n : ℤ), m) - ((a : ℤ), b) := by
      rw [Prod.smul_mk, Prod.mk_sub_mk, smul_eq_mul, smul_eq_mul]
      push_cast
      rw [← e5, ← e2]
      simp
    have e7 : det ((a : ℤ), b) ((n : ℤ), m) = 1 := e3
    have e8 : det ((a : ℤ), b) ((a' : ℤ), b') = k + 1 := by
      simp only [det]
      linear_combination a * e2 - b * e5 + (k + 1) * e3
    have e9 := h2 (a, b) (a', b') (k + 1) (by simp) (by simp)
      (deg_eq_one_of_natAbs_det (by rw [e7]; rfl))
      (e6 ▸ isEmptyTriangle_multiple e7 k.succ_pos) (by rw [e6, add_sub_cancel])
    rw [e8, Int.sign_eq_one_of_pos (by positivity), Int.cast_one, one_smul] at e9
    have e10 := h.smul_hallImage hq0 hq ht hqt hA ha (M := b)
      (Int.isCoprime_iff_gcd_eq_one.1 ⟨m, -n, by linear_combination e3⟩)
    have e11 := h.smul_hallImage hq0 hq ht hqt hA ha' (M := b')
      (Int.isCoprime_iff_gcd_eq_one.1 ⟨-m, n, by linear_combination n * e2 - m * e5 + e3⟩)
    rw [← e9]
    generalize -((1 - q) * (1 - t)) = c at *
    rw [← (IsUnit.mk0 _ hc).smul_left_cancel]
    have e12 : c • ((1 - (q * t)⁻¹) * c) • (hallImage A (a', b') * hallImage A (a, b) -
        hallImage A (a, b) * hallImage A (a', b')) = (1 - (q * t)⁻¹) •
        ((c • hallImage A (a', b')) * (c • hallImage A (a, b)) -
          (c • hallImage A (a, b)) * (c • hallImage A (a', b'))) := by
      simp only [smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]
      congr 2 <;> ring
    rw [e12, e10, e11]
    simp only [smul_mul_assoc, mul_smul_comm]
    rw [smul_smul (c ^ a'), smul_smul (c ^ a), mul_comm (c ^ a'), ← smul_sub, e4, ← pow_add, e1]
    simp only [smul_smul]
    congr 1
    ring
  rcases (Nat.succ_le_of_lt hn).eq_or_lt with rfl | hn1
  · rw [Nat.succ_eq_add_one, zero_add, slopeExponents_one, mul_one] at *
    cases k with
    | zero =>
      have e1 := h.sum_mul_repeated (one_mul (q * t)) (l := [m]) (by simp) 0
      simp only [Nat.antidiagonal_zero, sum_singleton, pow_zero, one_smul, repeated, mul_one,
        zero_add, range_one, repeatList] at e1
      rw [zero_add, pow_one, h1, e1, Nat.cast_one, hA]
    | succ j =>
      refine key 1 (j * 1 + 1) (m - 1) (j * m + (m + 1)) one_pos (by omega) (by ring)
        (by push_cast; ring) (by push_cast; ring) ?_
      rw [slopeExponents_mul_add one_pos one_pos (by push_cast; ring), slopeExponents_one,
        slopeExponents_one, slopeExponents_one]
      exact h.commutator_repeatList_singleton m j
  · obtain ⟨a, a', b, b', ha, ha', e1, rfl, rfl⟩ := exists_add_eq_of_gcd_eq_one hn1 hg
    refine key a (k * (a + a') + a') b (k * (b + b') + b') ha (by omega) (by ring) (by ring)
      (by push_cast; linear_combination e1) ?_
    rw [slopeExponents_mul_add hn ha' (by push_cast; linear_combination e1),
      slopeExponents_add ha ha' e1]
    exact h.commutator_repeatList (neighbours_slopeExponents ha ha' e1) k

/-- **The images of the generators** in terms of the operators that add boxes. -/
theorem smul_hallImage_smul [CharZero K] {A : nonnegative q⁻¹ t →ₐ[K] E}
    (hA : ∀ m : ℤ, hallImage A (1, m) = D [m]) {n : ℕ} (hn : 0 < n) {m : ℤ}
    (hg : Int.gcd n m = 1) (k : ℕ) :
    -((1 - q ^ (k + 1)) * (1 - t ^ (k + 1))) • hallImage A (((k + 1 : ℕ) : ℤ) • ((n : ℤ), m)) =
      (-((1 - q) * (1 - t))) ^ ((k + 1) * n) • P (q * t) (slopeExponents n m) k := by
  have hc : -((1 - q) * (1 - t)) ≠ 0 := neg_ne_zero.2 (mul_ne_zero
    (sub_ne_zero.2 fun e => hq 1 one_pos (by rw [pow_one, e])) (sub_ne_zero.2 ht.symm))
  have hq' : ∀ k : ℕ, 0 < k → q⁻¹ ^ k ≠ 1 := fun k hk e => hq k hk (by
    rwa [inv_pow, inv_eq_one] at e)
  have hQ : ∀ k : ℕ, 0 < k → (q * t)⁻¹ ^ k ≠ 1 := fun k hk e => hqt k hk (by
    rwa [inv_pow, inv_eq_one] at e)
  have hQ0 : q * t ≠ 0 := mul_ne_zero hq0 ht0
  have hl : slopeExponents n m ≠ [] := fun e => hn.ne' (by
    rw [← length_slopeExponents n m, e, List.length_nil])
  obtain ⟨θ, h0, h1, h2⟩ := exists_raySeries hq' A (p := ((n : ℤ), m)) hg (by simp)
  have h3 := h.raySeries_eq hq0 ht0 hq ht hqt hA hn hg (by simpa [h0] using h1 0) h2
  have hα : ∀ j : ℕ, (1 - q⁻¹ ^ j) * (1 - t⁻¹ ^ j) * (1 - (q⁻¹⁻¹ * t) ^ j) =
      (1 - (q * t)⁻¹ ^ j) * -((1 - q ^ j) * (1 - t ^ j)) := fun j => by
    rw [inv_inv, inv_pow, inv_pow, inv_pow, mul_pow]
    field_simp
    ring
  simp only [hα] at h1
  generalize -((1 - q) * (1 - t)) = c at *
  have h4 := eq_of_exponentialSeries hQ
    (a := fun j => ((c ^ (j * n))⁻¹ * -((1 - q ^ j) * (1 - t ^ j))) •
      hallImage A ((j : ℤ) • ((n : ℤ), m)))
    (P := fun j => P (q * t) (slopeExponents n m) (j - 1)) (θ := fun j => (c ^ (j * n))⁻¹ • θ j)
    (H := repeated D (slopeExponents n m)) (by simp [h0]) rfl (fun i j => by
      simp only [smul_mul_assoc, mul_smul_comm]
      rw [smul_comm, hallImage_mul_comm hq' A (by simp [det]; ring)]) (fun k => by
      rw [smul_comm, h1, smul_sum]
      refine sum_congr rfl fun r hr => ?_
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (mem_range.1 hr))
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Nat.add_sub_cancel_left]
      congr 1
      rw [show (r + s + 1) * n = (r + 1) * n + s * n by ring, pow_add, mul_inv]
      ring) (fun k => by
      cases k with
      | zero => simp [repeated, h0]
      | succ k =>
        rw [sum_range_succ', h0, zero_mul, pow_zero, inv_one, one_smul, one_mul, Nat.sub_zero]
        refine (h.repeated_succ hQ0 hl k).trans (congrArg (· + _) (sum_congr rfl fun r _ => ?_))
        rw [h3, Nat.add_sub_add_right, smul_smul, mul_left_comm, inv_mul_cancel₀ (pow_ne_zero _ hc),
          mul_one, smul_mul_assoc, smul_smul, mul_comm]) (fun k => by
      have h5 := h.sum_mul_repeated (mul_one (q * t)) hl k
      rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h5
      simpa using h5.symm) k
  simp only [Nat.add_sub_cancel] at h4
  rw [h4, mul_smul, smul_inv_smul₀ (pow_ne_zero _ hc)]

end FlagRelations

end FurtherNotions.HilbertAction

end
