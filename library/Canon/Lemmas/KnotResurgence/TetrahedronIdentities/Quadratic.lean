/-
The quadratic identity of the tetrahedron index.
-/
import Canon.Lemmas.KnotResurgence.TetrahedronIdentities.QSummation
import Canon.Lemmas.KnotResurgence.TetrahedronIdentities.Summation

/-!
# The quadratic identity

`∑ e, q ^ e I(m, e) I(m, e + c)` is `1` for `c = 0` and `0` otherwise.  For `m ≤ 0` the terms of
the two series are grouped by the sum of the indices with equal bases, and each group is a product
of two alternating sums; the reflection `(m, e) ↦ (-m, e + m)` gives the case `m > 0`.
-/

noncomputable section

open HahnSeries Finset

namespace ThreeDIndex

/-- The summand of the index with inverse Pochhammer series extended by zero. -/
theorem term_eq (m e : ℤ) (n : ℕ) :
    term m e n = (-1) ^ n * varPow (exponent m e n) * intInvPochhammer n *
      intInvPochhammer ((n : ℤ) + e) := by
  rw [term]
  split_ifs with h
  · have hs : (single (exponent m e n) ((-1 : ℤ) ^ n) : LaurentSeries ℤ) =
        (-1) ^ n * varPow (exponent m e n) := by
      rcases neg_one_pow_eq_or ℤ n with hn | hn <;> rcases n.even_or_odd with hp | hp <;>
        simp_all [hp.neg_one_pow, single_neg]
    rw [hs, map_mul, intInvPochhammer_natCast]
    conv_rhs => rw [intInvPochhammer, if_pos h]
    ring
  · simp [intInvPochhammer_of_neg (not_le.1 h)]

/-- A summand with `n + e < 0` vanishes. -/
theorem nonneg_of_term_ne_zero {m e : ℤ} {n : ℕ} (h : term m e n ≠ 0) : 0 ≤ (n : ℤ) + e := by
  by_contra hn
  exact h (if_neg hn)

/-- The double family of summands of `q ^ z I(m, z) I(m, z + c)`. -/
def quadraticTerm (m c : ℤ) (p : ℤ × ℕ × ℕ) : LaurentSeries ℤ :=
  varPow (2 * p.1) * (term m p.1 p.2.1 * term m (p.1 + c) p.2.2)

/-- Products of summands vanish below the sum of their exponents. -/
theorem coeff_quadraticTerm_eq_zero {m c d : ℤ} {p : ℤ × ℕ × ℕ}
    (h : d < 2 * p.1 + exponent m p.1 p.2.1 + exponent m (p.1 + c) p.2.2) :
    (quadraticTerm m c p).coeff d = 0 := by
  rw [quadraticTerm, coeff_varPow_mul]
  exact coeff_mul_eq_zero (fun d' hd => coeff_term_eq_zero hd)
    (fun d' hd => coeff_term_eq_zero hd) (by omega)

/-- For `m ≤ 0` the double family is summable. -/
theorem exists_family_quadraticTerm {m : ℤ} (hm : m ≤ 0) (c : ℤ) :
    ∃ s : SummableFamily ℤ ℤ (ℤ × ℕ × ℕ), ∀ p, s p = quadraticTerm m c p := by
  refine exists_family_of_finite _ fun D => ?_
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ((B : ℤ) = |D| + |m * c| + 2) :=
    ⟨(|D| + |m * c| + 2).toNat, Int.toNat_of_nonneg (by positivity)⟩
  refine (((Set.finite_Icc (-(B : ℤ)) B).prod ((Set.finite_Iic B).prod
    (Set.finite_Iic B)))).subset ?_
  rintro ⟨z, n, k⟩ ⟨d, hd, hne⟩
  have hz : term m z n ≠ 0 ∧ term m (z + c) k ≠ 0 := by
    constructor <;> intro h <;> simp [quadraticTerm, h] at hne
  have h1 := nonneg_of_term_ne_zero hz.1
  have h2 := nonneg_of_term_ne_zero hz.2
  have hd' : 2 * z + exponent m z n + exponent m (z + c) k ≤ D := by
    by_contra h
    exact hne (coeff_quadraticTerm_eq_zero (by dsimp only; omega))
  simp only [exponent] at hd'
  have hD := le_abs_self D
  have hmc := neg_abs_le (m * c)
  have hmc' := le_abs_self (m * c)
  have hn : 0 ≤ (n : ℤ) := Int.natCast_nonneg n
  have hk : 0 ≤ (k : ℤ) := Int.natCast_nonneg k
  have key : (n : ℤ) * (n - 1) + 2 * (n + z) + k * (k + 1) ≤ B - 2 := by
    nlinarith [mul_nonneg (show 0 ≤ -m by omega) (add_nonneg hn h1),
      mul_nonneg (show 0 ≤ -m by omega) (add_nonneg hk h1),
      mul_nonneg (show 0 ≤ -m by omega) hn, mul_nonneg (show 0 ≤ -m by omega) hk]
  have a1 : 0 ≤ (n : ℤ) * (n - 1) := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp
    · exact mul_nonneg hn (by omega)
  have a2 : (n : ℤ) - 1 ≤ n * (n - 1) := by nlinarith [sq_nonneg ((n : ℤ) - 1)]
  have a3 : (k : ℤ) ≤ k * (k + 1) := by nlinarith [mul_nonneg hk hk]
  have a4 : 0 ≤ (k : ℤ) * (k + 1) := mul_nonneg hk (by omega)
  simp only [Set.mem_prod, Set.mem_Icc, Set.mem_Iic]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega

/-- A member of a group is a product of summands of two alternating sums. -/
theorem quadraticTerm_eq (m c : ℤ) (N i j : ℕ) :
    quadraticTerm m c ((N : ℤ) - i - j, j, i) =
      varPow (2 * N - m * (2 * N + c)) * (altSummand N i * altSummand (N + c) j) := by
  simp only [quadraticTerm, term_eq, altSummand, exponent]
  rw [show (j : ℤ) + (N - i - j) = N - i by ring,
    show (i : ℤ) + (N - i - j + c) = N + c - j by ring]
  have e : varPow (2 * ((N : ℤ) - i - j)) *
      (varPow ((j : ℤ) * (j + 1) - (2 * j + (N - i - j)) * m) *
        varPow ((i : ℤ) * (i + 1) - (2 * i + (N - i - j + c)) * m)) =
      (varPow (2 * N - m * (2 * N + c)) *
        (varPow ((i : ℤ) * (i - 1)) * varPow ((j : ℤ) * (j - 1))) : LaurentSeries ℤ) := by
    simp only [← varPow_add]; congr 1; ring
  linear_combination ((-1) ^ i * (-1) ^ j * intInvPochhammer i * intInvPochhammer j *
    intInvPochhammer ((N : ℤ) - i) * intInvPochhammer ((N : ℤ) + c - j)) * e

/-- The quadratic identity for `m ≤ 0`. -/
theorem exists_family_quadratic_of_nonpos {m : ℤ} (hm : m ≤ 0) (c : ℤ) :
    ∃ t : SummableFamily ℤ ℤ ℤ,
      (∀ z, t z = varPow (2 * z) * (tetrahedronIndex m z * tetrahedronIndex m (z + c))) ∧
        t.hsum = if c = 0 then 1 else 0 := by
  classical
  obtain ⟨s, hs⟩ := exists_family_quadraticTerm hm c
  obtain ⟨t, ht, htsum⟩ := exists_fiberwise s Prod.fst
  obtain ⟨u, hu, husum⟩ := exists_fiberwise s fun p => (p.2.2 : ℤ) + (p.2.1 + p.1)
  refine ⟨t, fun z => ?_, ?_⟩
  · rw [eq_hsum_of_fiber ht z (varPow (2 * z) • (terms m z).mul (terms m (z + c)))
      (fun q => (z, q)) (fun a b h => (Prod.ext_iff.1 h).2) (by ext; simp [Prod.ext_iff, eq_comm])
      (fun q => by rw [hs, SummableFamily.smul_apply]; rfl),
      SummableFamily.hsum_smul, SummableFamily.hsum_mul]
    rfl
  · rw [htsum, ← husum]
    have hfib : ∀ b : ℤ, u b = if b = 0 then (if c = 0 then 1 else 0) else 0 := by
      intro b
      rcases lt_or_ge b 0 with hb | hb
      · rw [eq_sum_of_fiber hu b ∅ (by simp) ?_, sum_empty, if_neg (by omega)]
        rintro ⟨z, n, k⟩ h -
        rw [hs, quadraticTerm]
        by_cases hn : 0 ≤ (n : ℤ) + z
        · dsimp only at h; omega
        · rw [show term m z n = 0 from if_neg hn, zero_mul, mul_zero]
      obtain ⟨N, rfl⟩ : ∃ N : ℕ, b = N := ⟨b.toNat, by omega⟩
      have hsum : u N = ∑ p ∈ range (N + 1) ×ˢ range (((N : ℤ) + c).toNat + 1),
          quadraticTerm m c ((N : ℤ) - p.1 - p.2, p.2, p.1) := by
        rw [eq_sum_of_fiber hu N ((range (N + 1) ×ˢ range (((N : ℤ) + c).toNat + 1)).image
          fun p => ((N : ℤ) - p.1 - p.2, p.2, p.1)) ?_ ?_, sum_image ?_]
        · simp only [hs]
        · intro p _ q _ h
          simp only [Prod.mk.injEq] at h
          exact Prod.ext h.2.2 h.2.1
        · intro a ha
          obtain ⟨p, -, rfl⟩ := mem_image.1 ha
          dsimp only; omega
        · rintro ⟨z, n, k⟩ h hn
          rw [hs]
          by_contra hne
          have hz : term m z n ≠ 0 ∧ term m (z + c) k ≠ 0 := by
            constructor <;> intro h' <;> simp [quadraticTerm, h'] at hne
          have h1 := nonneg_of_term_ne_zero hz.1
          have h2 := nonneg_of_term_ne_zero hz.2
          dsimp only at h
          refine hn (mem_image.2 ⟨(k, n), mem_product.2 ⟨mem_range.2 ?_, mem_range.2 ?_⟩, ?_⟩)
          · omega
          · omega
          · simp only [Prod.mk.injEq, and_true]; omega
      rw [hsum, sum_product, sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
        quadraticTerm_eq m c N i j]
      simp only [← mul_sum, ← sum_mul]
      rw [sum_altSummand]
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp only [Nat.cast_zero, zero_add, if_true, one_mul]
        rcases lt_or_ge c 0 with hc | hc
        · rw [sum_eq_zero, mul_zero, if_neg (by omega)]
          intro j _
          simp [altSummand, intInvPochhammer_of_neg (show c - (j : ℤ) < 0 by omega)]
        · obtain ⟨k, rfl⟩ : ∃ k : ℕ, c = k := ⟨c.toNat, by omega⟩
          rw [Int.toNat_natCast, sum_altSummand]
          rcases Nat.eq_zero_or_pos k with rfl | hk
          · simp
          · simp [hk.ne']
      · simp [hN.ne']
    ext d
    rw [SummableFamily.coeff_hsum, finsum_eq_single _ 0 fun b hb => by
      rw [hfib, if_neg hb, coeff_zero], hfib, if_pos rfl]

/-- The reflection `I(m, e) = (-t) ^ m I(-m, e + m)`. -/
theorem tetrahedronIndex_reflect (m e : ℤ) :
    tetrahedronIndex m e = negVarPow m * tetrahedronIndex (-m) (e + m) := by
  have h : symmetricIndex e 0 (-m) = symmetricIndex e (-m) 0 := by
    rw [symmetricIndex_rev, symmetricIndex_comm_left, symmetricIndex_rev]
  simpa [symmetricIndex, negVarPow, sub_neg_eq_add] using h

/-- The quadratic identity. -/
theorem exists_family_quadratic (m c : ℤ) :
    ∃ t : SummableFamily ℤ ℤ ℤ,
      (∀ z, t z = varPow (2 * z) * (tetrahedronIndex m z * tetrahedronIndex m (z + c))) ∧
        t.hsum = if c = 0 then 1 else 0 := by
  rcases le_total m 0 with hm | hm
  · exact exists_family_quadratic_of_nonpos hm c
  obtain ⟨t, ht, hsum⟩ := exists_family_quadratic_of_nonpos (neg_nonpos.2 hm) c
  refine ⟨SummableFamily.Equiv (Equiv.subRight m) t, fun z => ?_,
    by rw [SummableFamily.hsum_equiv, hsum]⟩
  rw [SummableFamily.Equiv_toFun, Equiv.subRight_symm_apply, ht, tetrahedronIndex_reflect m z,
    tetrahedronIndex_reflect m (z + c), show z + c + m = z + m + c by ring]
  have e : varPow (2 * z) * (negVarPow m * negVarPow m) =
      (varPow (2 * (z + m)) : LaurentSeries ℤ) := by
    rw [← negVarPow_add, negVarPow, Int.negOnePow_even _ ⟨m, rfl⟩, Units.val_one, ← varPow_add]
    congr 1; ring
  linear_combination (-(tetrahedronIndex (-m) (z + m)) * tetrahedronIndex (-m) (z + m + c)) * e

/-- The quadratic identity in symmetric form:
`∑ a, q ^ a J(a, b, c) J(a + x, b, c)` is `1` for `x = 0` and `0` otherwise. -/
theorem exists_family_symmetricIndex_quadratic (b c x : ℤ) :
    ∃ t : SummableFamily ℤ ℤ ℤ,
      (∀ a, t a = negVarPow (2 * a) * (symmetricIndex a b c * symmetricIndex (a + x) b c)) ∧
        t.hsum = if x = 0 then 1 else 0 := by
  obtain ⟨t, ht, hsum⟩ := exists_family_quadratic (b - c) x
  refine ⟨SummableFamily.Equiv (Equiv.addRight b) t, fun a => ?_,
    by rw [SummableFamily.hsum_equiv, hsum]⟩
  rw [SummableFamily.Equiv_toFun, Equiv.addRight_symm, Equiv.coe_addRight, ht,
    symmetricIndex, symmetricIndex, show a + x - b = a + -b + x by ring,
    show a - b = a + -b by ring]
  have e : negVarPow (2 * a) * (negVarPow (-b) * negVarPow (-b)) =
      (varPow (2 * (a + -b)) : LaurentSeries ℤ) := by
    rw [← negVarPow_add, ← negVarPow_add, negVarPow, Int.negOnePow_even _ ⟨a - b, by ring⟩,
      Units.val_one]
    congr 1; ring_nf
  linear_combination (-(tetrahedronIndex (b - c) (a + -b)) *
    tetrahedronIndex (b - c) (a + -b + x)) * e

end ThreeDIndex

end
