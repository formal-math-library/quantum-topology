/-
The pentagon identity of the tetrahedron index.
-/
import Canon.Lemmas.KnotResurgence.TetrahedronIdentities.Quadratic

/-!
# The pentagon identity

`I(m₁ - e₂, e₁) I(m₂ - e₁, e₂)` is the sum over `e₃` of
`q ^ e₃ I(m₁, e₁ + e₃) I(m₂, e₂ + e₃) I(m₁ + m₂, e₃)`.  For `m₁ + m₂ ≤ 0` the sextuple sum on the
right is grouped by the two indices of the left side, and each group is a product of the two finite
q-sums.  Both sides satisfy a recursion that lowers `m₁ + m₂`, which gives the general case.
-/

noncomputable section

open HahnSeries Finset

namespace ThreeDIndex

/-- The summands of the three indices on the right of the pentagon identity. -/
def pentagonTerm (m₁ m₂ e₁ e₂ : ℤ) (p : ℤ × ℕ × ℕ × ℕ) : LaurentSeries ℤ :=
  varPow (2 * p.1) *
    (term m₁ (e₁ + p.1) p.2.1 * (term m₂ (e₂ + p.1) p.2.2.1 * term (m₁ + m₂) p.1 p.2.2.2))

/-- A nonzero coefficient lies above the sum of the exponents, with all six indices natural. -/
theorem le_of_coeff_pentagonTerm_ne_zero {m₁ m₂ e₁ e₂ z d : ℤ} {n k l : ℕ}
    (h : (pentagonTerm m₁ m₂ e₁ e₂ (z, n, k, l)).coeff d ≠ 0) :
    0 ≤ (n : ℤ) + (e₁ + z) ∧ 0 ≤ (k : ℤ) + (e₂ + z) ∧ 0 ≤ (l : ℤ) + z ∧
      2 * z + exponent m₁ (e₁ + z) n + exponent m₂ (e₂ + z) k +
        exponent (m₁ + m₂) z l ≤ d := by
  refine ⟨nonneg_of_term_ne_zero (m := m₁) fun h' => h (by simp [pentagonTerm, h']),
    nonneg_of_term_ne_zero (m := m₂) fun h' => h (by simp [pentagonTerm, h']),
    nonneg_of_term_ne_zero (m := m₁ + m₂) fun h' => h (by simp [pentagonTerm, h']), ?_⟩
  by_contra hd
  rw [pentagonTerm, coeff_varPow_mul] at h
  refine h (coeff_mul_eq_zero (fun d' h' => coeff_term_eq_zero h')
    (fun d' (h' : d' < exponent m₂ (e₂ + z) k + exponent (m₁ + m₂) z l) =>
      coeff_mul_eq_zero (fun _ h'' => coeff_term_eq_zero h'')
        (fun _ h'' => coeff_term_eq_zero h'') h') ?_)
  dsimp only
  omega

/-- For `m₁ + m₂ ≤ 0` the terms form a summable family. -/
theorem exists_family_pentagonTerm {m₁ m₂ : ℤ} (hM : m₁ + m₂ ≤ 0) (e₁ e₂ : ℤ) :
    ∃ s : SummableFamily ℤ ℤ (ℤ × ℕ × ℕ × ℕ), ∀ p, s p = pentagonTerm m₁ m₂ e₁ e₂ p := by
  refine exists_family_of_finite _ fun D => ?_
  obtain ⟨B, hB⟩ : ∃ B : ℕ, (B : ℤ) = 2 * |D| + |(2 * m₁ + 1) * e₁ + (2 * m₂ + 1) * e₂| +
      (4 * |m₁| + 2) ^ 2 + (4 * |m₂| + 2) ^ 2 + 2 :=
    ⟨_, Int.toNat_of_nonneg (by positivity)⟩
  refine (((Set.finite_Icc (-(B : ℤ)) B).prod ((Set.finite_Iic B).prod
    ((Set.finite_Iic B).prod (Set.finite_Iic B))))).subset ?_
  rintro ⟨z, n, k, l⟩ ⟨d, hd, hne⟩
  obtain ⟨ha, hb, hc, hE⟩ := le_of_coeff_pentagonTerm_ne_zero hne
  simp only [exponent] at hE
  have hn : 0 ≤ (n : ℤ) := Int.natCast_nonneg n
  have hk : 0 ≤ (k : ℤ) := Int.natCast_nonneg k
  have hl : 0 ≤ (l : ℤ) := Int.natCast_nonneg l
  have bn : (n : ℤ) - (4 * |m₁| + 2) ^ 2 ≤ 2 * n ^ 2 + (1 - 4 * m₁) * n := by
    nlinarith [mul_nonneg hn (sub_nonneg.2 (le_abs_self m₁)), abs_nonneg m₁,
      sq_nonneg ((n : ℤ) - (2 * |m₁| + 1)), sq_nonneg (n : ℤ)]
  have bk : (k : ℤ) - (4 * |m₂| + 2) ^ 2 ≤ 2 * k ^ 2 + (1 - 4 * m₂) * k := by
    nlinarith [mul_nonneg hk (sub_nonneg.2 (le_abs_self m₂)), abs_nonneg m₂,
      sq_nonneg ((k : ℤ) - (2 * |m₂| + 1)), sq_nonneg (k : ℤ)]
  have bl : (l : ℤ) - 1 ≤ 2 * l ^ 2 := by nlinarith [sq_nonneg ((l : ℤ) - 1)]
  have bD : d ≤ |D| := hd.trans (le_abs_self D)
  have be := le_abs_self ((2 * m₁ + 1) * e₁ + (2 * m₂ + 1) * e₂)
  have key : ((n : ℤ) + (e₁ + z)) + ((k : ℤ) + (e₂ + z)) + 2 * ((l : ℤ) + z) +
      n + k + l ≤ B - 1 := by
    nlinarith [mul_nonneg (show 0 ≤ -(m₁ + m₂) by omega) hc]
  simp only [Set.mem_prod, Set.mem_Icc, Set.mem_Iic]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> omega

/-- A member of a group is a product of summands of the two finite sums. -/
theorem pentagonTerm_eq (m₁ m₂ e₁ e₂ : ℤ) (n k i j : ℕ) (hi : i ≤ n) (hi' : i ≤ k) :
    pentagonTerm m₁ m₂ e₁ e₂ ((i : ℤ) - j, n - i, k - i, j) =
      (-1) ^ (n + k) *
        varPow (2 * n + 2 * k - m₁ * (n + e₁ + n) - m₂ * (k + e₂ + k)) *
        (invSumSummand n k i * sumSummand (n + e₁) (k + e₂) j) := by
  simp only [pentagonTerm, term_eq, invSumSummand, sumSummand, exponent, Nat.cast_sub hi,
    Nat.cast_sub hi']
  rw [show (n : ℤ) - i + (e₁ + (i - j)) = n + e₁ - j by ring,
    show (k : ℤ) - i + (e₂ + (i - j)) = k + e₂ - j by ring,
    show (j : ℤ) + (i - j) = i by ring]
  have hs : (-1 : LaurentSeries ℤ) ^ (n + k) = (-1) ^ (n - i) * (-1) ^ (k - i) := by
    rw [← pow_add, show n + k = n - i + (k - i) + 2 * i by omega, pow_add _ _ (2 * i), pow_mul,
      neg_one_sq, one_pow, mul_one]
  have e : varPow (2 * ((i : ℤ) - j)) *
      (varPow (((n : ℤ) - i) * (n - i + 1) - (2 * (n - i) + (e₁ + (i - j))) * m₁) *
        (varPow (((k : ℤ) - i) * (k - i + 1) - (2 * (k - i) + (e₂ + (i - j))) * m₂) *
          varPow ((j : ℤ) * (j + 1) - (2 * j + (i - j)) * (m₁ + m₂)))) =
      (varPow (2 * n + 2 * k - m₁ * (n + e₁ + n) - m₂ * (k + e₂ + k)) *
        (varPow (((n : ℤ) - i) * (n - i - 1) + (k - i) * (k - i - 1) - 2 * i) *
          varPow ((j : ℤ) * (j - 1))) : LaurentSeries ℤ) := by
    simp only [← varPow_add]; congr 1; ring
  rw [hs]
  linear_combination ((-1) ^ (n - i) * (-1) ^ (k - i) * (-1) ^ j * intInvPochhammer i *
    intInvPochhammer j * intInvPochhammer ((n : ℤ) - i) * intInvPochhammer ((k : ℤ) - i) *
    intInvPochhammer ((n : ℤ) + e₁ - j) * intInvPochhammer ((k : ℤ) + e₂ - j)) * e

/-- The product of summands on the left is the product of the two finite sums. -/
theorem term_mul_term_eq (m₁ m₂ e₁ e₂ : ℤ) (n k : ℕ) :
    term (m₁ - e₂) e₁ n * term (m₂ - e₁) e₂ k =
      (-1) ^ (n + k) *
        varPow (2 * n + 2 * k - m₁ * (n + e₁ + n) - m₂ * (k + e₂ + k)) *
        ((∑ i ∈ range (n + 1), invSumSummand n k i) *
          ∑ j ∈ range (((n : ℤ) + e₁).toNat + 1), sumSummand (n + e₁) (k + e₂) j) := by
  rcases lt_or_ge ((n : ℤ) + e₁) 0 with h | h
  · have : ∀ j : ℕ, sumSummand (n + e₁) (k + e₂) j = 0 := fun j => by
      simp [sumSummand, intInvPochhammer_of_neg (show (n : ℤ) + e₁ - j < 0 by omega)]
    simp [term_eq, intInvPochhammer_of_neg h, this]
  obtain ⟨A, hA⟩ : ∃ A : ℕ, (n : ℤ) + e₁ = A := ⟨_, (Int.toNat_of_nonneg h).symm⟩
  rw [term_eq, term_eq, sum_invSumSummand, hA, Int.toNat_natCast, sum_sumSummand, ← hA,
    pow_add]
  simp only [exponent]
  have e : varPow ((n : ℤ) * (n + 1) - (2 * n + e₁) * (m₁ - e₂)) *
      varPow ((k : ℤ) * (k + 1) - (2 * k + e₂) * (m₂ - e₁)) =
      (varPow (2 * n + 2 * k - m₁ * (n + e₁ + n) - m₂ * (k + e₂ + k)) *
        (varPow ((n : ℤ) * (n - 1) + k * (k - 1) - 2 * n * k) *
          varPow (2 * (n + e₁) * (k + e₂))) : LaurentSeries ℤ) := by
    simp only [← varPow_add]; congr 1; ring
  linear_combination ((-1) ^ n * (-1) ^ k * intInvPochhammer n * intInvPochhammer k *
    intInvPochhammer ((n : ℤ) + e₁) * intInvPochhammer ((k : ℤ) + e₂)) * e

/-- The pentagon identity for `m₁ + m₂ ≤ 0`. -/
theorem exists_family_pentagon_of_nonpos {m₁ m₂ : ℤ} (hM : m₁ + m₂ ≤ 0) (e₁ e₂ : ℤ) :
    ∃ t : SummableFamily ℤ ℤ ℤ,
      (∀ z, t z = varPow (2 * z) * (tetrahedronIndex m₁ (e₁ + z) *
        (tetrahedronIndex m₂ (e₂ + z) * tetrahedronIndex (m₁ + m₂) z))) ∧
      t.hsum = tetrahedronIndex (m₁ - e₂) e₁ * tetrahedronIndex (m₂ - e₁) e₂ := by
  classical
  obtain ⟨s, hs⟩ := exists_family_pentagonTerm hM e₁ e₂
  obtain ⟨t, ht, htsum⟩ := exists_fiberwise s Prod.fst
  obtain ⟨u, hu, husum⟩ := exists_fiberwise s fun p =>
    ((p.2.1 : ℤ) + (p.2.2.2 + p.1), (p.2.2.1 : ℤ) + (p.2.2.2 + p.1))
  refine ⟨t, fun z => ?_, ?_⟩
  · rw [eq_hsum_of_fiber ht z (varPow (2 * z) • (terms m₁ (e₁ + z)).mul
        ((terms m₂ (e₂ + z)).mul (terms (m₁ + m₂) z)))
      (fun q => (z, q)) (fun a b h => (Prod.ext_iff.1 h).2) (by ext; simp [Prod.ext_iff, eq_comm])
      (fun q => by rw [hs, SummableFamily.smul_apply]; rfl),
      SummableFamily.hsum_smul, SummableFamily.hsum_mul, SummableFamily.hsum_mul]
    rfl
  · rw [htsum, ← husum, show tetrahedronIndex (m₁ - e₂) e₁ * tetrahedronIndex (m₂ - e₁) e₂ =
      (((terms (m₁ - e₂) e₁).mul (terms (m₂ - e₁) e₂)).embDomain
        (Nat.castEmbedding.prodMap Nat.castEmbedding : ℕ × ℕ ↪ ℤ × ℤ)).hsum by
      rw [SummableFamily.hsum_embDomain, SummableFamily.hsum_mul]; rfl]
    refine congrArg SummableFamily.hsum (SummableFamily.ext ?_)
    rintro ⟨A, B⟩
    by_cases hAB : 0 ≤ A ∧ 0 ≤ B
    swap
    · rw [SummableFamily.embDomain_of_notMem_range,
        eq_sum_of_fiber hu (A, B) ∅ (by simp) ?_, sum_empty]
      · rintro ⟨z, n, k, l⟩ h -
        rw [hs, pentagonTerm]
        by_cases hl : 0 ≤ (l : ℤ) + z
        · simp only [Prod.mk.injEq] at h; omega
        · rw [show term (m₁ + m₂) z l = 0 from if_neg hl, mul_zero, mul_zero, mul_zero]
      · rintro ⟨⟨a, b⟩, h⟩
        simp only [Function.Embedding.coe_prodMap, Nat.castEmbedding_apply, Prod.map_apply,
          Prod.mk.injEq] at h
        omega
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, A = n := ⟨A.toNat, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, B = k := ⟨B.toNat, by omega⟩
    rw [show ((n : ℤ), (k : ℤ)) = (Nat.castEmbedding.prodMap Nat.castEmbedding :
        ℕ × ℕ ↪ ℤ × ℤ) (n, k) from rfl, SummableFamily.embDomain_image]
    show _ = term (m₁ - e₂) e₁ n * term (m₂ - e₁) e₂ k
    have hr : ∀ i ∈ range (n + 1), i ∉ (range (n + 1)).filter (· ≤ k) →
        invSumSummand n k i = 0 := fun i hi h => by
      simp only [mem_filter, hi, true_and, not_le] at h
      simp [invSumSummand, intInvPochhammer_of_neg (show (k : ℤ) - i < 0 by omega)]
    rw [term_mul_term_eq, ← sum_subset (filter_subset _ _) hr, sum_mul_sum, ← sum_product',
      mul_sum, eq_sum_of_fiber hu _ ((((range (n + 1)).filter (· ≤ k)) ×ˢ
        range (((n : ℤ) + e₁).toNat + 1)).image
          fun p => ((p.1 : ℤ) - p.2, n - p.1, k - p.1, p.2)) ?_ ?_, sum_image ?_]
    · refine sum_congr rfl ?_
      rintro ⟨i, j⟩ hp
      simp only [mem_product, mem_filter, mem_range] at hp
      rw [hs, pentagonTerm_eq m₁ m₂ e₁ e₂ n k i j (by omega) hp.1.2]
    · intro p _ q _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by omega) h.2.2.2
    · intro a ha
      obtain ⟨p, hp, rfl⟩ := mem_image.1 ha
      simp only [mem_product, mem_filter, mem_range] at hp
      simp only [Function.Embedding.coe_prodMap, Nat.castEmbedding_apply, Prod.map_apply,
        Prod.mk.injEq]
      omega
    · rintro ⟨z, a, b, l⟩ h hn
      rw [hs]
      by_contra hne
      obtain ⟨d, hd⟩ : ∃ d, (pentagonTerm m₁ m₂ e₁ e₂ (z, a, b, l)).coeff d ≠ 0 :=
        not_forall.1 fun h' => hne (HahnSeries.ext (funext h'))
      obtain ⟨h1, h2, h3, -⟩ := le_of_coeff_pentagonTerm_ne_zero hd
      simp only [Function.Embedding.coe_prodMap, Nat.castEmbedding_apply, Prod.map_apply,
        Prod.mk.injEq] at h
      refine hn (mem_image.2 ⟨(((l : ℤ) + z).toNat, l), ?_, ?_⟩)
      · simp only [mem_product, mem_filter, mem_range]
        omega
      · simp only [Prod.mk.injEq, and_true]
        omega

/-- The pentagon identity. -/
theorem exists_family_pentagon (m₁ m₂ e₁ e₂ : ℤ) :
    ∃ t : SummableFamily ℤ ℤ ℤ,
      (∀ z, t z = varPow (2 * z) * (tetrahedronIndex m₁ (e₁ + z) *
        (tetrahedronIndex m₂ (e₂ + z) * tetrahedronIndex (m₁ + m₂) z))) ∧
      t.hsum = tetrahedronIndex (m₁ - e₂) e₁ * tetrahedronIndex (m₂ - e₁) e₂ := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, m₁ + m₂ ≤ N := ⟨(m₁ + m₂).toNat, by omega⟩
  induction N generalizing m₁ m₂ e₁ e₂ with
  | zero => exact exists_family_pentagon_of_nonpos (by simpa using hN) e₁ e₂
  | succ N ih =>
    obtain ⟨u, hu, husum⟩ := ih (m₁ - 1) m₂ e₁ e₂ (by push_cast at hN; omega)
    obtain ⟨v, hv, hvsum⟩ := ih m₁ (m₂ - 1) (e₁ - 1) e₂ (by push_cast at hN; omega)
    set M := m₁ + m₂ with hMdef
    have hb : ∀ c (z d : ℤ), d < 0 →
        (tetrahedronIndex m₁ (e₁ + z + c) * tetrahedronIndex m₂ (e₂ + z + c)).coeff d = 0 :=
      fun c z d hd => coeff_mul_eq_zero (a := 0) (b := 0)
        (fun d' hd' => coeff_tetrahedronIndex_eq_zero (lt_max_of_lt_left hd'))
        (fun d' hd' => coeff_tetrahedronIndex_eq_zero (lt_max_of_lt_left hd')) (by omega)
    obtain ⟨full, hfull⟩ := exists_family_mul_tetrahedronIndex _ 0 (hb 0) M 0 0 2 (Or.inr rfl)
    obtain ⟨P, hP⟩ := exists_family_mul_tetrahedronIndex _ 0 (hb 0) (M - 1) 1 (-(M - 1)) 1
      (Or.inl rfl)
    set Q := SummableFamily.Equiv (Equiv.addRight (1 : ℤ)) P with hQdef
    refine ⟨full, fun z => ?_, ?_⟩
    · rw [hfull]; simp only [add_zero, mul_assoc]
    have key : varPow e₁ • u + varPow (-(m₁ - e₂)) • v = full + (P - Q) := by
      refine SummableFamily.ext fun z => ?_
      simp only [hQdef, SummableFamily.add_apply, SummableFamily.sub_apply,
        SummableFamily.smul_apply, SummableFamily.Equiv_toFun, hu, hv, hfull, hP,
        Equiv.addRight_symm, Equiv.coe_addRight]
      show varPow e₁ * _ + varPow (-(m₁ - e₂)) * _ = _
      rw [show e₁ - 1 + z = e₁ + z - 1 by ring, show e₁ + (z + -1) + 0 = e₁ + z - 1 by ring,
        show e₂ + (z + -1) + 0 = e₂ + z - 1 by ring, show z + -1 + 1 = z by ring,
        show m₁ - 1 + m₂ = M - 1 by rw [hMdef]; ring,
        show m₁ + (m₂ - 1) = M - 1 by rw [hMdef]; ring,
        add_zero, add_zero, add_zero]
      have r1 := tetrahedronIndex_recursion' m₁ (e₁ + z)
      have r2 := tetrahedronIndex_recursion' m₂ (e₂ + z)
      have r3 := tetrahedronIndex_recursion (M - 1) z
      rw [sub_add_cancel] at r3
      have k1 : varPow e₁ * varPow (2 * z) = (varPow z * varPow (e₁ + z) : LaurentSeries ℤ) := by
        rw [← varPow_add, ← varPow_add]; congr 1; ring
      have k2 : varPow (-(m₁ - e₂)) * varPow (2 * z) =
          (varPow z * (varPow (-m₁) * varPow (e₂ + z)) : LaurentSeries ℤ) := by
        simp only [← varPow_add]; congr 1; ring
      have k3 : varPow (1 * (z + -1) + -(M - 1)) =
          (varPow z * (varPow (-m₁) * varPow (-m₂)) : LaurentSeries ℤ) := by
        rw [hMdef]; simp only [← varPow_add]; congr 1; ring
      have k4 : varPow (1 * z + -(M - 1)) = (varPow z * varPow (-(M - 1)) : LaurentSeries ℤ) := by
        simp only [← varPow_add]; congr 1; ring
      have k5 : varPow (2 * z) = (varPow z * varPow z : LaurentSeries ℤ) := by
        simp only [← varPow_add]; congr 1; ring
      linear_combination (norm := ring_nf)
        tetrahedronIndex (m₁ - 1) (e₁ + z) * tetrahedronIndex m₂ (e₂ + z) *
            tetrahedronIndex (M - 1) z * k1 +
        tetrahedronIndex m₁ (e₁ + z - 1) * tetrahedronIndex (m₂ - 1) (e₂ + z) *
            tetrahedronIndex (M - 1) z * k2 +
        tetrahedronIndex m₁ (e₁ + z - 1) * tetrahedronIndex m₂ (e₂ + z - 1) *
            tetrahedronIndex (M - 1) z * k3 -
        tetrahedronIndex m₁ (e₁ + z) * tetrahedronIndex m₂ (e₂ + z) *
            tetrahedronIndex (M - 1) (z + 1) * k4 -
        tetrahedronIndex m₁ (e₁ + z) * tetrahedronIndex m₂ (e₂ + z) *
            tetrahedronIndex M z * k5 +
        varPow z * tetrahedronIndex (M - 1) z * tetrahedronIndex m₂ (e₂ + z) * r1 +
        varPow z * tetrahedronIndex (M - 1) z * varPow (-m₁) *
            tetrahedronIndex m₁ (e₁ + z - 1) * r2 -
        varPow z * tetrahedronIndex m₁ (e₁ + z) * tetrahedronIndex m₂ (e₂ + z) * r3
    have hsum := congrArg SummableFamily.hsum key
    rw [SummableFamily.hsum_add, SummableFamily.hsum_add, SummableFamily.hsum_sub,
      SummableFamily.hsum_smul, SummableFamily.hsum_smul, SummableFamily.hsum_equiv, sub_self,
      add_zero, husum, hvsum] at hsum
    rw [← hsum, ← tetrahedronIndex_recursion' (m₁ - e₂) e₁]
    rw [show m₁ - e₂ - 1 = m₁ - 1 - e₂ by ring, show m₂ - 1 - (e₁ - 1) = m₂ - e₁ by ring]
    ring

/-- The symmetric index is unchanged by rotating its arguments. -/
theorem symmetricIndex_rotate (a b c : ℤ) : symmetricIndex a b c = symmetricIndex b c a := by
  rw [symmetricIndex_rev, symmetricIndex_comm_left]

/-- The pentagon identity in symmetric form, as used for a 2–3 move: the turning numbers
`(a i, b i, c i)` of the three new tetrahedra and `(a₀, b₀, c₀)`, `(a₄, b₄, c₄)` of the two old
ones are tied by six linear relations, and the sum is over the weight `z` of the new edge. -/
theorem exists_family_symmetricIndex_pentagon
    {a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ a₀ b₀ c₀ a₄ b₄ c₄ : ℤ}
    (hB : c₁ + c₂ + c₃ = a₁ + a₂ + a₃)
    (h₁ : b₀ - c₀ = (c₁ - a₁) - (b₂ - c₂) - (a₃ - b₃))
    (h₂ : a₀ - b₀ = (b₁ - c₁) + (a₃ - b₃))
    (h₃ : c₄ - a₄ = (c₂ - a₂) - (b₁ - c₁) - (a₃ - b₃))
    (h₄ : b₄ - c₄ = (b₂ - c₂) + (a₃ - b₃))
    (h₅ : c₁ + c₂ + a₃ - 2 * (a₃ - b₃) = b₀ + c₄) :
    ∃ t : SummableFamily ℤ ℤ ℤ,
      (∀ z, t z = negVarPow (2 * z) * (symmetricIndex a₁ (b₁ + z) c₁ *
        (symmetricIndex a₂ (b₂ + z) c₂ * symmetricIndex a₃ (b₃ + z) c₃))) ∧
      t.hsum = symmetricIndex a₀ b₀ c₀ * symmetricIndex a₄ b₄ c₄ := by
  obtain ⟨t, ht, hsum⟩ := exists_family_pentagon (c₁ - a₁) (c₂ - a₂)
    ((b₁ - c₁) + (a₃ - b₃)) ((b₂ - c₂) + (a₃ - b₃))
  set x := -(a₃ - b₃) with hx
  refine ⟨(varPow (-2 * x) * negVarPow (-(c₁ + c₂ + a₃))) •
    SummableFamily.Equiv (Equiv.subRight x) t, fun z => ?_, ?_⟩
  · rw [SummableFamily.smul_apply, SummableFamily.Equiv_toFun, Equiv.subRight_symm_apply, ht,
      symmetricIndex_rotate a₁, symmetricIndex_rotate a₂, ← symmetricIndex_rotate c₃ a₃ (b₃ + z)]
    simp only [symmetricIndex]
    rw [← tetrahedronIndex_neg_swap (a₃ - (b₃ + z)) (c₃ - a₃),
      show -(c₃ - a₃) = c₁ - a₁ + (c₂ - a₂) by omega,
      show b₁ - c₁ + (a₃ - b₃) + (z + x) = b₁ + z - c₁ by rw [hx]; ring,
      show b₂ - c₂ + (a₃ - b₃) + (z + x) = b₂ + z - c₂ by rw [hx]; ring,
      show -(a₃ - (b₃ + z)) = z + x by rw [hx]; ring,
      show -(c₁ + c₂ + a₃) = -c₁ + (-c₂ + -a₃) by ring, negVarPow_add, negVarPow_add]
    show varPow (-2 * x) * _ * _ = _
    have e : negVarPow (2 * z) = (varPow (-2 * x) * varPow (2 * (z + x)) : LaurentSeries ℤ) := by
      rw [negVarPow, Int.negOnePow_even _ ⟨z, by ring⟩, Units.val_one, ← varPow_add]
      congr 1; ring_nf
    linear_combination (-(negVarPow (-c₁) * negVarPow (-c₂) * negVarPow (-a₃) *
      tetrahedronIndex (c₁ - a₁) (b₁ + z - c₁) * tetrahedronIndex (c₂ - a₂) (b₂ + z - c₂) *
      tetrahedronIndex (c₁ - a₁ + (c₂ - a₂)) (z + x))) * e
  · rw [SummableFamily.hsum_smul, SummableFamily.hsum_equiv, hsum,
      symmetricIndex_rotate a₄]
    simp only [symmetricIndex]
    rw [h₂, h₄, show c₁ - a₁ - (b₂ - c₂ + (a₃ - b₃)) = b₀ - c₀ by omega,
      show c₂ - a₂ - (b₁ - c₁ + (a₃ - b₃)) = c₄ - a₄ by omega]
    have e : varPow (-2 * x) * negVarPow (-(c₁ + c₂ + a₃)) =
        negVarPow (-b₀) * negVarPow (-c₄) := by
      rw [show varPow (-2 * x) = negVarPow (-2 * x) by
          rw [negVarPow, Int.negOnePow_even _ ⟨-x, by ring⟩, Units.val_one],
        ← negVarPow_add, ← negVarPow_add]
      congr 1; omega
    linear_combination (tetrahedronIndex (b₀ - c₀) (b₁ - c₁ + (a₃ - b₃)) *
      tetrahedronIndex (c₄ - a₄) (b₂ - c₂ + (a₃ - b₃))) * e

end ThreeDIndex

end
