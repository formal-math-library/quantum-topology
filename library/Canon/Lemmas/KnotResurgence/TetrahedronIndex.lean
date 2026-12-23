/-
Recursions, symmetries and lower degree bound of the tetrahedron index.
-/
import Canon.KnotResurgence.TetrahedronIndex
import Mathlib.Tactic.LinearCombination

/-!
# Identities of the tetrahedron index

The two three-term recursions follow by telescoping the defining sum.  A solution of both is
fixed by its values at `(0, 0)` and `(0, 1)`, which gives the duality
`I_Δ(m, e) = I_Δ(-e, -m)`; together with the reindexing `n ↦ n + e` it makes the symmetric form
invariant under all permutations, and so bounds its degree from below.
-/

noncomputable section

open HahnSeries Finset PowerSeries

namespace ThreeDIndex

/-- The next Pochhammer product has one more factor. -/
theorem qPochhammerSelf_succ {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    qPochhammerSelf x (n + 1) = qPochhammerSelf x n * (1 - x ^ (n + 1)) := by
  rw [qPochhammerSelf, qPochhammerSelf, Finset.prod_Icc_succ_top (by omega)]

/-- The inverse Pochhammer series inverts the product. -/
theorem invPochhammer_mul (n : ℕ) :
    invPochhammer n * qPochhammerSelf ((X : ℤ⟦X⟧) ^ 2) n = 1 := by
  rw [invPochhammer, mul_comm]
  refine PowerSeries.mul_invOfUnit _ 1 ?_
  induction n with
  | zero => simp [qPochhammerSelf]
  | succ n ih => simp [qPochhammerSelf_succ, ih]

/-- The next inverse series times its new factor is the previous one. -/
theorem invPochhammer_succ_mul (n : ℕ) :
    invPochhammer (n + 1) * (1 - X ^ (2 * (n + 1))) = invPochhammer n := by
  have h := invPochhammer_mul (n + 1)
  rw [qPochhammerSelf_succ, ← pow_mul] at h
  linear_combination invPochhammer n * h -
    invPochhammer (n + 1) * (1 - X ^ (2 * (n + 1))) * invPochhammer_mul n

/-- The variable power `t ^ k`. -/
abbrev varPow (k : ℤ) : LaurentSeries ℤ := single k 1

/-- Powers of the variable add their exponents. -/
theorem varPow_add (a b : ℤ) : varPow (a + b) = varPow a * varPow b := by
  simp [single_mul_single]

/-- A natural power of the variable as a Laurent series. -/
theorem coe_X_pow (n : ℕ) : ((X ^ n : ℤ⟦X⟧) : LaurentSeries ℤ) = varPow n := by
  simp [ofPowerSeries_X_pow]

/-- The three-term relation between the summands of the index. -/
theorem varPow_mul_term_succ (m e : ℤ) (n : ℕ) :
    varPow e * term (m + 1) e (n + 1) - term m e (n + 1) + varPow (-m) * term m (e + 1) n = 0 := by
  simp only [term]
  by_cases h : 0 ≤ (n : ℤ) + 1 + e
  · rw [if_pos (by push_cast; omega), if_pos (by push_cast; omega), if_pos (by omega)]
    have hx : ((invPochhammer (n + 1) : ℤ⟦X⟧) : LaurentSeries ℤ) *
        (1 - varPow (2 * (n + 1) : ℕ)) = (invPochhammer n : LaurentSeries ℤ) := by
      rw [← coe_X_pow, ← map_one (ofPowerSeries ℤ ℤ), ← map_sub, ← map_mul,
        invPochhammer_succ_mul]
    have hs : ∀ k : ℤ, single k ((-1 : ℤ) ^ n) = (-1) ^ n * varPow k := by
      intro k
      rcases Nat.even_or_odd n with hn | hn
      · simp [hn.neg_one_pow]
      · simp [hn.neg_one_pow, single_neg]
    have hs' : ∀ k : ℤ, single k ((-1 : ℤ) ^ (n + 1)) = -((-1) ^ n * varPow k) := by
      intro k; rw [← hs, pow_succ, mul_neg_one, single_neg]
    have hn : ((n + 1 : ℕ) : ℤ) + e = n + (e + 1) := by push_cast; ring
    have he : varPow e * varPow (exponent (m + 1) e (n + 1)) =
        varPow (-m) * varPow (exponent m (e + 1) n) := by
      rw [← varPow_add, ← varPow_add]; congr 1; simp only [exponent]; push_cast; ring_nf
    have he' : varPow (exponent m e (n + 1)) =
        varPow (-m) * varPow (exponent m (e + 1) n) * varPow (2 * (n + 1) : ℕ) := by
      rw [← varPow_add, ← varPow_add]; congr 1; simp only [exponent]; push_cast; ring_nf
    rw [hn, hs, hs', hs', map_mul, map_mul]
    linear_combination (norm := ring_nf)
      (-((-1) ^ n) * (invPochhammer (n + 1) : LaurentSeries ℤ) *
        (invPochhammer (n + (e + 1)).toNat : LaurentSeries ℤ)) * he +
      ((-1) ^ n * (invPochhammer (n + 1) : LaurentSeries ℤ) *
        (invPochhammer (n + (e + 1)).toNat : LaurentSeries ℤ)) * he' -
      ((-1) ^ n * varPow (-m) * varPow (exponent m (e + 1) n) *
        (invPochhammer (n + (e + 1)).toNat : LaurentSeries ℤ)) * hx
  · rw [if_neg (by push_cast; omega), if_neg (by push_cast; omega), if_neg (by omega)]
    simp

/-- A coefficient of the index is a finite sum over the summands. -/
theorem coeff_tetrahedronIndex_eq_sum {m e d : ℤ} {N : ℕ} (h : d + m ^ 2 + e * m < N) :
    (tetrahedronIndex m e).coeff d = ∑ n ∈ range N, (term m e n).coeff d := by
  refine SummableFamily.coeff_hsum_eq_sum_of_subset (s := terms m e) fun n hn => ?_
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra hN
  exact hn (coeff_term_eq_zero (by have := exponent_add_sq_le m e n; omega))

/-- Multiplying by a power of the variable shifts coefficients. -/
theorem coeff_varPow_mul (k d : ℤ) (x : LaurentSeries ℤ) :
    (varPow k * x).coeff d = x.coeff (d - k) := by
  rw [varPow, coeff_single_mul, one_mul]

/-- The first recursion `q ^ (e/2) I(m+1, e) + q ^ (-m/2) I(m, e+1) = I(m, e)`. -/
theorem tetrahedronIndex_recursion (m e : ℤ) :
    varPow e * tetrahedronIndex (m + 1) e + varPow (-m) * tetrahedronIndex m (e + 1) =
      tetrahedronIndex m e := by
  ext d
  obtain ⟨N, hN₁, hN₂, hN₃⟩ : ∃ N : ℕ, d - e + (m + 1) ^ 2 + e * (m + 1) < N ∧
      d - -m + m ^ 2 + (e + 1) * m < N ∧ d + m ^ 2 + e * m < N :=
    ⟨(max (d - e + (m + 1) ^ 2 + e * (m + 1))
      (max (d - -m + m ^ 2 + (e + 1) * m) (d + m ^ 2 + e * m))).toNat + 1,
      by omega, by omega, by omega⟩
  have h0 : varPow e * term (m + 1) e 0 = term m e 0 := by
    simp only [term]
    split_ifs
    · rw [← mul_assoc, single_mul_single]
      congr 2
      congr 1; simp [exponent]; ring
    · simp
  have key : ∀ K, ∑ n ∈ range (K + 1), (varPow e * term (m + 1) e n - term m e n) +
      ∑ n ∈ range K, varPow (-m) * term m (e + 1) n = 0 := by
    intro K
    induction K with
    | zero => simp [h0]
    | succ K ih =>
      rw [sum_range_succ, sum_range_succ (fun n => varPow (-m) * _) K]
      linear_combination ih + varPow_mul_term_succ m e K
  have := congrArg (fun x : LaurentSeries ℤ => x.coeff d) (key N)
  simp only [coeff_add, coeff_sum, coeff_sub, coeff_varPow_mul, sum_sub_distrib,
    coeff_zero] at this
  simp only [coeff_add, coeff_varPow_mul]
  rw [coeff_tetrahedronIndex_eq_sum (N := N + 1) (by push_cast; omega),
    coeff_tetrahedronIndex_eq_sum hN₂,
    coeff_tetrahedronIndex_eq_sum (N := N + 1) (by push_cast; omega)]
  linarith

/-- Reindexing the sum by `n ↦ n + e`. -/
theorem tetrahedronIndex_eq_negVarPow_mul (m e : ℤ) :
    tetrahedronIndex m e = negVarPow (-e) * tetrahedronIndex (m + e) (-e) := by
  ext d
  rw [negVarPow, coeff_single_mul]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, d + m ^ 2 + e * m < N := ⟨(d + m ^ 2 + e * m).toNat + 1, by omega⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, d - -e + (m + e) ^ 2 + -e * (m + e) < K :=
    ⟨(d - -e + (m + e) ^ 2 + -e * (m + e)).toNat + 1, by omega⟩
  rw [coeff_tetrahedronIndex_eq_sum hN, coeff_tetrahedronIndex_eq_sum hK, mul_sum]
  have hz : ∀ (m e d : ℤ) n, (term m e n).coeff d ≠ 0 →
      0 ≤ (n : ℤ) + e ∧ (n : ℤ) - m ^ 2 - e * m ≤ d := by
    intro m e d n hn
    refine ⟨?_, ?_⟩
    · by_contra h
      exact hn (by simp [term, h])
    · by_contra h
      exact hn (coeff_term_eq_zero (by have := exponent_add_sq_le m e n; omega))
  have hterm : ∀ n k : ℕ, (k : ℤ) = n + e →
      (term m e n).coeff d =
        (((-e).negOnePow : ℤ)) * (term (m + e) (-e) k).coeff (d - -e) := by
    intro n k hk
    rw [term, term, if_pos (by omega), if_pos (by omega), coeff_single_mul, coeff_single_mul,
      show (k : ℤ) + -e = n by omega, show (n : ℤ) + e = k by omega, Int.toNat_natCast,
      Int.toNat_natCast, mul_comm (invPochhammer k), ← mul_assoc,
      show d - -e - exponent (m + e) (-e) k = d - exponent m e n by
        simp only [exponent, hk]; ring]
    congr 1
    have hs : ∀ j : ℕ, ((-1 : ℤ) ^ j) = ((j : ℤ).negOnePow : ℤ) := fun j => by
      simp [Int.negOnePow_def]
    rw [hs, hs, ← Units.val_mul, ← Int.negOnePow_add, show -e + (k : ℤ) = n by omega]
  refine Finset.sum_bij_ne_zero (fun n _ _ => ((n : ℤ) + e).toNat) ?_ ?_ ?_ ?_
  · intro n hn h
    have := hz _ _ _ _ h
    rw [hterm n ((n : ℤ) + e).toNat (by omega)] at h
    have := hz _ _ _ _ (right_ne_zero_of_mul h)
    simp only [mem_range]
    omega
  · intro a _ ha b _ hb h
    have := hz _ _ _ _ ha
    have := hz _ _ _ _ hb
    omega
  · intro k _ hk
    have := hz _ _ _ _ (right_ne_zero_of_mul hk)
    have hn := hterm ((k : ℤ) + -e).toNat k (by omega)
    rw [← hn] at hk
    have := hz _ _ _ _ hk
    exact ⟨_, by simp only [mem_range]; omega, hk, by omega⟩
  · intro n _ h
    have := hz _ _ _ _ h
    exact hterm n _ (by omega)

/-- The second recursion `q ^ (e/2) I(m-1, e) + q ^ (-m/2) I(m, e-1) = I(m, e)`. -/
theorem tetrahedronIndex_recursion' (m e : ℤ) :
    varPow e * tetrahedronIndex (m - 1) e + varPow (-m) * tetrahedronIndex m (e - 1) =
      tetrahedronIndex m e := by
  have h := tetrahedronIndex_recursion (m + e - 1) (-e)
  rw [tetrahedronIndex_eq_negVarPow_mul (m - 1) e, tetrahedronIndex_eq_negVarPow_mul m (e - 1),
    tetrahedronIndex_eq_negVarPow_mul m e, show m + (e - 1) = m + e - 1 by ring,
    show m - 1 + e = m + e - 1 by ring, show -(e - 1) = -e + 1 by ring, negVarPow_add]
  rw [show m + e - 1 + 1 = m + e by ring] at h
  have h1 : negVarPow 1 = -varPow 1 := by simp [negVarPow, single_neg]
  have h2 : varPow e * varPow (-e) = (1 : LaurentSeries ℤ) := by
    rw [← varPow_add, add_neg_cancel]; simp
  have h3 : varPow (-m) * varPow 1 = varPow e * varPow (-(m + e - 1)) := by
    rw [← varPow_add, ← varPow_add]; ring_nf
  rw [h1]
  linear_combination (norm := ring_nf) (-negVarPow (-e) * varPow e) * h +
    negVarPow (-e) * tetrahedronIndex (m + e) (-e) * h2 -
    negVarPow (-e) * tetrahedronIndex (m + e - 1) (-e + 1) * h3

/-- Powers of the variable are no zero divisors. -/
theorem varPow_mul_cancel {k : ℤ} {x : LaurentSeries ℤ} (h : varPow k * x = 0) : x = 0 := by
  have := congrArg (varPow (-k) * ·) h
  simpa [← mul_assoc, ← varPow_add] using this

/-- A solution of both recursions that vanishes at `(0, 0)` and `(0, 1)` vanishes. -/
theorem eq_zero_of_recursion (F : ℤ → ℤ → LaurentSeries ℤ)
    (h₁ : ∀ m e, varPow e * F (m + 1) e + varPow (-m) * F m (e + 1) = F m e)
    (h₂ : ∀ m e, varPow e * F (m - 1) e + varPow (-m) * F m (e - 1) = F m e)
    (h00 : F 0 0 = 0) (h01 : F 0 1 = 0) : ∀ m e, F m e = 0 := by
  have col : ∀ e, F 0 (e + 1) + F 0 (e - 1) - 2 * F 0 e + varPow (2 * e) * F 0 e = 0 := by
    intro e
    have a := h₁ 0 e
    have b := h₁ 0 (e - 1)
    have c := h₂ 1 e
    rw [sub_add_cancel] at b
    rw [sub_self] at c
    have e1 : varPow e * varPow (-1) = (varPow (e - 1) : LaurentSeries ℤ) := by
      rw [← varPow_add]; ring_nf
    have e2 : varPow e * varPow e = (varPow (2 * e) : LaurentSeries ℤ) := by
      rw [← varPow_add]; ring_nf
    simp only [neg_zero, show varPow 0 = (1 : LaurentSeries ℤ) from rfl, zero_add, one_mul] at a b
    linear_combination (norm := ring_nf) a - b + varPow e * c -
      (F 1 (e - 1)) * e1 - F 0 e * e2
  have hz : ∀ e, F 0 e = 0 ∧ F 0 (e + 1) = 0 := by
    intro e
    induction e using Int.induction_on with
    | zero => exact ⟨h00, h01⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have := col ((n : ℤ) + 1)
      rw [add_sub_cancel_right, ih.1, ih.2] at this
      simpa using this
    | pred n ih =>
      refine ⟨?_, by simpa using ih.1⟩
      have := col (-(n : ℤ))
      rw [ih.1, ih.2] at this
      simpa using this
  intro m
  induction m using Int.induction_on with
  | zero => exact fun e => (hz e).1
  | succ n ih =>
    intro e
    have := h₁ n e
    rw [ih, ih, mul_zero, add_zero] at this
    exact varPow_mul_cancel this
  | pred n ih =>
    intro e
    have := h₂ (-(n : ℤ)) e
    rw [ih, ih, mul_zero, add_zero] at this
    exact varPow_mul_cancel this

/-- Duality. -/
theorem tetrahedronIndex_neg_swap (m e : ℤ) :
    tetrahedronIndex (-e) (-m) = tetrahedronIndex m e := by
  refine sub_eq_zero.1 (eq_zero_of_recursion
    (fun m e => tetrahedronIndex (-e) (-m) - tetrahedronIndex m e) ?_ ?_ ?_ ?_ m e)
  · intro m e
    have a := tetrahedronIndex_recursion' (-e) (-m)
    have b := tetrahedronIndex_recursion m e
    simp only [neg_neg] at a
    simp only [show -(m + 1) = -m - 1 by ring, show -(e + 1) = -e - 1 by ring]
    linear_combination a - b
  · intro m e
    have a := tetrahedronIndex_recursion (-e) (-m)
    have b := tetrahedronIndex_recursion' m e
    simp only [neg_neg] at a
    simp only [show -(m - 1) = -m + 1 by ring, show -(e - 1) = -e + 1 by ring]
    linear_combination a - b
  · simp
  · have a := tetrahedronIndex_recursion (-1) 0
    have b := tetrahedronIndex_recursion' 0 1
    have h0 : varPow 0 = (1 : LaurentSeries ℤ) := rfl
    norm_num [h0] at a b ⊢
    linear_combination b - a

/-- The symmetric index is unchanged by reversing its arguments. -/
theorem symmetricIndex_rev (a b c : ℤ) : symmetricIndex a b c = symmetricIndex c b a := by
  rw [symmetricIndex, symmetricIndex, ← tetrahedronIndex_neg_swap, neg_sub, neg_sub]

/-- The symmetric index is unchanged by exchanging its first two arguments. -/
theorem symmetricIndex_comm_left (a b c : ℤ) : symmetricIndex a b c = symmetricIndex b a c := by
  rw [symmetricIndex, symmetricIndex, tetrahedronIndex_eq_negVarPow_mul (b - c), ← mul_assoc,
    ← negVarPow_add, show -b + -(a - b) = -a by ring, show b - c + (a - b) = a - c by ring,
    neg_sub]

/-- Coefficients below the lowest exponent vanish. -/
theorem coeff_symmetricIndex_of_le {a b c d : ℤ} (hc : b ≤ c)
    (hd : d < (a - b) * (c - b) - b) : (symmetricIndex a b c).coeff d = 0 := by
  rw [symmetricIndex, negVarPow, coeff_single_mul]
  refine mul_eq_zero_of_right _ ?_
  rw [tetrahedronIndex, SummableFamily.coeff_hsum]
  refine finsum_eq_zero_of_forall_eq_zero fun n => coeff_term_eq_zero ?_
  simp only [exponent]
  nlinarith [mul_nonneg (Int.natCast_nonneg n) (sub_nonneg.2 hc),
    mul_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg n), Int.natCast_nonneg n]

/-- The lowest coefficient is a sign. -/
theorem coeff_symmetricIndex_lead_of_le {a b c : ℤ} (ha : b ≤ a) (hc : b ≤ c) :
    (symmetricIndex a b c).coeff ((a - b) * (c - b) - b) = (b.negOnePow : ℤ) := by
  rw [symmetricIndex, negVarPow, coeff_single_mul, Int.negOnePow_neg,
    show (a - b) * (c - b) - b - -b = exponent (b - c) (a - b) 0 by simp [exponent]; ring]
  have h : (tetrahedronIndex (b - c) (a - b)).coeff (exponent (b - c) (a - b) 0) = 1 := by
    rw [tetrahedronIndex, SummableFamily.coeff_hsum, finsum_eq_single _ 0 fun n hn => ?_]
    · show (term _ _ 0).coeff _ = 1
      rw [term, if_pos (by simpa using ha), coeff_single_mul, sub_self, PowerSeries.coeff_coe,
        if_neg (lt_irrefl _)]
      simp [invPochhammer]
    · refine coeff_term_eq_zero ?_
      have : (1 : ℤ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
      simp only [exponent, Nat.cast_zero]
      nlinarith
  rw [h, mul_one]

/-- The lowest exponent of the symmetric index: `(x - μ) (y - μ) - μ` for the smallest argument
`μ` and the other two arguments `x`, `y`. -/
def lowestExponent (a b c : ℤ) : ℤ :=
  (a - min a (min b c)) * (b - min a (min b c)) + (b - min a (min b c)) * (c - min a (min b c)) +
    (a - min a (min b c)) * (c - min a (min b c)) - min a (min b c)

/-- The arguments can be ordered with the least in the middle. -/
theorem symmetricIndex_min_middle (a b c : ℤ) :
    ∃ x y z, y ≤ x ∧ y ≤ z ∧ min a (min b c) = y ∧
      symmetricIndex a b c = symmetricIndex x y z ∧
      lowestExponent a b c = (x - y) * (z - y) - y := by
  rcases le_total b a with h | h <;> rcases le_total b c with h' | h' <;>
    rcases le_total a c with h'' | h''
  all_goals
    first
    | (have hm : min a (min b c) = b := by omega
       exact ⟨a, b, c, by omega, by omega, hm, rfl, by rw [lowestExponent, hm]; ring⟩)
    | (have hm : min a (min b c) = a := by omega
       exact ⟨b, a, c, by omega, by omega, hm, symmetricIndex_comm_left a b c,
         by rw [lowestExponent, hm]; ring⟩)
    | (have hm : min a (min b c) = c := by omega
       exact ⟨b, c, a, by omega, by omega, hm,
         by rw [symmetricIndex_rev, symmetricIndex_comm_left],
         by rw [lowestExponent, hm]; ring⟩)

/-- The symmetric index starts no lower than `lowestExponent`. -/
theorem coeff_symmetricIndex_eq_zero {a b c d : ℤ} (hd : d < lowestExponent a b c) :
    (symmetricIndex a b c).coeff d = 0 := by
  obtain ⟨x, y, z, -, hyz, -, he, hl⟩ := symmetricIndex_min_middle a b c
  rw [he]
  exact coeff_symmetricIndex_of_le hyz (hl ▸ hd)

/-- Its coefficient there is `±1`. -/
theorem coeff_symmetricIndex_lowestExponent (a b c : ℤ) :
    (symmetricIndex a b c).coeff (lowestExponent a b c) =
      ((min a (min b c)).negOnePow : ℤ) := by
  obtain ⟨x, y, z, hyx, hyz, hm, he, hl⟩ := symmetricIndex_min_middle a b c
  rw [he, hl, hm]
  exact coeff_symmetricIndex_lead_of_le hyx hyz

/-- A series bounded below is a power of the variable times a power series. -/
theorem eq_varPow_mul_mk (x : LaurentSeries ℤ) (a : ℤ) (h : ∀ d < a, x.coeff d = 0) :
    x = varPow a * ((PowerSeries.mk fun n => x.coeff (a + n) : ℤ⟦X⟧) : LaurentSeries ℤ) := by
  ext d
  rw [coeff_varPow_mul, PowerSeries.coeff_coe]
  split_ifs with hd
  · exact h d (by omega)
  · rw [PowerSeries.coeff_mk]; congr 1; omega

/-- A coefficient of a product of series bounded below is a finite convolution. -/
theorem coeff_mul_add {x y : LaurentSeries ℤ} {a b : ℤ} (hx : ∀ d < a, x.coeff d = 0)
    (hy : ∀ d < b, y.coeff d = 0) (j : ℕ) :
    (x * y).coeff (a + b + j) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j, x.coeff (a + p.1) * y.coeff (b + p.2) := by
  conv_lhs => rw [eq_varPow_mul_mk x a hx, eq_varPow_mul_mk y b hy,
    mul_mul_mul_comm, ← varPow_add, ← map_mul, coeff_varPow_mul, add_sub_cancel_left]
  rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_mul]
  simp

/-- A product vanishes below the sum of the bounds. -/
theorem coeff_mul_eq_zero {x y : LaurentSeries ℤ} {a b d : ℤ} (hx : ∀ d < a, x.coeff d = 0)
    (hy : ∀ d < b, y.coeff d = 0) (hd : d < a + b) : (x * y).coeff d = 0 := by
  rw [eq_varPow_mul_mk x a hx, eq_varPow_mul_mk y b hy, mul_mul_mul_comm, ← varPow_add,
    ← map_mul, coeff_varPow_mul, PowerSeries.coeff_coe, if_pos (by omega)]

theorem coeff_invPochhammer_succ (n k : ℕ) :
    PowerSeries.coeff k (invPochhammer (n + 1)) = PowerSeries.coeff k (invPochhammer n) +
      if 2 * (n + 1) ≤ k then PowerSeries.coeff (k - 2 * (n + 1)) (invPochhammer (n + 1)) else 0 := by
  conv_rhs => rw [← invPochhammer_succ_mul n, mul_sub, mul_one, map_sub,
    PowerSeries.coeff_mul_X_pow']
  ring

theorem invPochhammer_zero : invPochhammer 0 = 1 := by
  simpa [qPochhammerSelf] using invPochhammer_mul 0

theorem coeff_term (m e d : ℤ) (n : ℕ) :
    (term m e n).coeff d = if 0 ≤ n + e ∧ exponent m e n ≤ d then
      (-1) ^ n * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (d - exponent m e n).toNat,
        PowerSeries.coeff p.1 (invPochhammer n) *
          PowerSeries.coeff p.2 (invPochhammer (n + e).toNat) else 0 := by
  by_cases h : 0 ≤ n + e
  · rw [term, if_pos h, coeff_single_mul, PowerSeries.coeff_coe]
    by_cases hd : exponent m e n ≤ d
    · rw [if_neg (by omega), if_pos ⟨h, hd⟩, PowerSeries.coeff_mul,
        show (d - exponent m e n).natAbs = (d - exponent m e n).toNat by omega]
    · rw [if_pos (by omega), if_neg (fun h' => hd h'.2), mul_zero]
  · rw [term, if_neg h, if_neg (fun h' => h h'.1)]; rfl

/-- The coefficients of `1 / (q; q)_n` up to `q²`. -/
theorem coeff_invPochhammer (n : ℕ) :
    PowerSeries.coeff 0 (invPochhammer n) = 1 ∧ PowerSeries.coeff 1 (invPochhammer n) = 0 ∧
      PowerSeries.coeff 2 (invPochhammer n) = (if n = 0 then 0 else 1) ∧
      PowerSeries.coeff 3 (invPochhammer n) = 0 ∧
      PowerSeries.coeff 4 (invPochhammer n) = (if n = 0 then 0 else if n = 1 then 1 else 2) := by
  induction n with
  | zero => simp [invPochhammer_zero, PowerSeries.coeff_one]
  | succ n ih =>
    obtain ⟨h0, h1, h2, h3, h4⟩ := ih
    have e0 : PowerSeries.coeff 0 (invPochhammer (n + 1)) = 1 := by
      rw [coeff_invPochhammer_succ, h0, if_neg (by omega), add_zero]
    have e1 : PowerSeries.coeff 1 (invPochhammer (n + 1)) = 0 := by
      rw [coeff_invPochhammer_succ, h1, if_neg (by omega), add_zero]
    have e2 : PowerSeries.coeff 2 (invPochhammer (n + 1)) = 1 := by
      rcases n with _ | n
      · rw [coeff_invPochhammer_succ, h2]; simp [e0]
      · rw [coeff_invPochhammer_succ, h2, if_neg (show ¬2 * (n + 1 + 1) ≤ 2 by omega)]; simp
    refine ⟨e0, e1, by simpa using e2, ?_, ?_⟩
    · rw [coeff_invPochhammer_succ, h3]
      split_ifs with h
      · obtain rfl : n = 0 := by omega
        rw [zero_add]; exact e1
      · rfl
    · rw [coeff_invPochhammer_succ, h4]
      rcases n with _ | _ | n
      · simpa using e2
      · simp [e0]
      · rw [if_neg (show ¬2 * (n + 2 + 1) ≤ 4 by omega)]; simp

/-- `J(0, 0, 0) = 1 - q - ⋯`. -/
theorem coeff_symmetricIndex_zero_low :
    (symmetricIndex 0 0 0).coeff 0 = 1 ∧ (symmetricIndex 0 0 0).coeff 1 = 0 ∧
      (symmetricIndex 0 0 0).coeff 2 = -1 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    simp only [symmetricIndex, negVarPow, neg_zero, sub_zero, coeff_single_mul, Int.negOnePow_zero,
      Units.val_one, one_mul]
    rw [coeff_tetrahedronIndex_eq_sum (N := 5) (by norm_num)]
    simp +decide [Finset.sum_range_succ, coeff_term, exponent, Finset.Nat.antidiagonal_succ,
      coeff_invPochhammer]

end ThreeDIndex

end
