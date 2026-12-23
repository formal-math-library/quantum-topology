import Canon.AlgebraicGeometry.GromovWitten.GopakumarVafa
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The multiple-cover formula coefficient by coefficient

The powers of `2 sin (kλ / 2)` are monomials times even power series with known constant term, so
the multiple-cover formula is triangular in genus and degree. Every family of numbers therefore
has exactly one family of Gopakumar–Vafa invariants.
-/

noncomputable section

namespace GromovWitten

open PowerSeries HahnSeries Finset

/-- The series `2 sin (kλ / 2) / λ`. -/
def sinRatio (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun i =>
    PowerSeries.coeff (i + 1) (PowerSeries.C 2 * rescale ((k : ℚ) / 2) (PowerSeries.sin ℚ))

/-- `2 sin (kλ / 2) / λ` has constant term `k`. -/
theorem constantCoeff_sinRatio (k : ℕ) : constantCoeff (sinRatio k) = k := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  simp [sinRatio, PowerSeries.sin]
  ring

/-- The coefficient of `λ²` in `2 sin (kλ / 2) / λ` is `-k³ / 24`. -/
theorem coeff_two_sinRatio (k : ℕ) :
    PowerSeries.coeff 2 (sinRatio k) = -(k : ℚ) ^ 3 / 24 := by
  simp [sinRatio, PowerSeries.sin, Nat.factorial, Nat.even_iff]
  ring

/-- `2 sin (kλ / 2) / λ` is an even series. -/
theorem rescale_neg_one_sinRatio (k : ℕ) : rescale (-1) (sinRatio k) = sinRatio k := by
  ext i
  rcases Nat.even_or_odd i with h | h
  · simp [coeff_rescale, h.neg_one_pow]
  · have h' : Even (i + 1) := h.add_one
    simp [coeff_rescale, sinRatio, PowerSeries.sin, h']

/-- `2 sin (kλ / 2)` is `λ` times its ratio series. -/
theorem twoSinHalf_eq (k : ℕ) :
    twoSinHalf k = HahnSeries.single 1 1 * ofPowerSeries ℤ ℚ (sinRatio k) := by
  rw [twoSinHalf, ← ofPowerSeries_X (Γ := ℤ), ← map_mul]
  congr 1
  ext (_ | i)
  · simp [PowerSeries.sin]
  · rw [PowerSeries.coeff_succ_X_mul]
    simp [sinRatio]

/-- A power of `2 sin (kλ / 2)` is a monomial times an even series with constant term `k ^ z`. -/
theorem exists_twoSinHalf_zpow (k : ℕ) (hk : k ≠ 0) (z : ℤ) :
    ∃ v : PowerSeries ℚ, constantCoeff v = (k : ℚ) ^ z ∧ rescale (-1) v = v ∧
      twoSinHalf k ^ z = HahnSeries.single z 1 * ofPowerSeries ℤ ℚ v := by
  have hk' : constantCoeff (sinRatio k) ≠ 0 := by
    rw [constantCoeff_sinRatio]; exact_mod_cast hk
  have hinv : rescale (-1) (sinRatio k)⁻¹ = (sinRatio k)⁻¹ := by
    rw [PowerSeries.eq_inv_iff_mul_eq_one hk']
    have h := congrArg (rescale (-1)) (PowerSeries.inv_mul_cancel _ hk')
    rwa [map_mul, map_one, rescale_neg_one_sinRatio] at h
  rcases z with n | n
  · refine ⟨sinRatio k ^ n, ?_, ?_, ?_⟩
    · simp [constantCoeff_sinRatio]
    · rw [map_pow, rescale_neg_one_sinRatio]
    · rw [twoSinHalf_eq, Int.ofNat_eq_natCast, zpow_natCast, mul_pow, map_pow,
        HahnSeries.single_pow, one_pow, nsmul_one]
  · refine ⟨(sinRatio k)⁻¹ ^ (n + 1), ?_, ?_, ?_⟩
    · simp [constantCoeff_sinRatio, zpow_negSucc]
    · rw [map_pow, hinv]
    · rw [zpow_negSucc]
      apply inv_eq_of_mul_eq_one_right
      rw [twoSinHalf_eq, mul_pow, mul_mul_mul_comm, map_pow, ← mul_pow (ofPowerSeries ℤ ℚ _),
        ← map_mul, PowerSeries.mul_inv_cancel _ hk', (ofPowerSeries ℤ ℚ).map_one, one_pow, mul_one,
        HahnSeries.single_pow, HahnSeries.single_mul_single, one_pow, one_mul]
      simp [Int.negSucc_eq]

/-- Below the leading exponent a power of `2 sin (kλ / 2)` has no terms. -/
theorem coeff_twoSinHalf_zpow_of_lt {k : ℕ} (hk : k ≠ 0) {z m : ℤ} (h : m < z) :
    (twoSinHalf k ^ z).coeff m = 0 := by
  obtain ⟨v, -, -, hv⟩ := exists_twoSinHalf_zpow k hk z
  rw [hv, HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe, if_pos (by omega)]

/-- The leading coefficient of a power of `2 sin (kλ / 2)`. -/
theorem coeff_twoSinHalf_zpow_self {k : ℕ} (hk : k ≠ 0) (z : ℤ) :
    (twoSinHalf k ^ z).coeff z = (k : ℚ) ^ z := by
  obtain ⟨v, h0, -, hv⟩ := exists_twoSinHalf_zpow k hk z
  rw [hv, HahnSeries.coeff_single_mul, one_mul, sub_self, PowerSeries.coeff_coe,
    if_neg (by omega), Int.natAbs_zero, PowerSeries.coeff_zero_eq_constantCoeff, h0]

/-- An even power of `2 sin (kλ / 2)` has only even powers of `λ`. -/
theorem coeff_twoSinHalf_zpow_of_odd {k : ℕ} (hk : k ≠ 0) {z m : ℤ} (hz : Even z)
    (hm : Odd m) : (twoSinHalf k ^ z).coeff m = 0 := by
  obtain ⟨v, -, hv', hv⟩ := exists_twoSinHalf_zpow k hk z
  rw [hv, HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
  split
  · rfl
  · have hodd : Odd (m - z).natAbs := Int.natAbs_odd.2 (hm.sub_even hz)
    have := congrArg (PowerSeries.coeff (m - z).natAbs) hv'
    simp only [coeff_rescale, hodd.neg_one_pow] at this
    linarith

/-- The coefficient `λ ^ (2g - 2)` of a genus series is the number of genus `g`. -/
theorem coeff_genusSeries (N : ℕ → ℚ) (g : ℕ) :
    (genusSeries N).coeff (2 * (g : ℤ) - 2) = N g := by
  rw [genusSeries, HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe,
    if_neg (by omega), show (2 * (g : ℤ) - 2 - -2).natAbs = 2 * g by omega]
  simp

/-- A genus series has no other powers of `λ`. -/
theorem coeff_genusSeries_of_ne (N : ℕ → ℚ) {m : ℤ} (h : ∀ g : ℕ, m ≠ 2 * (g : ℤ) - 2) :
    (genusSeries N).coeff m = 0 := by
  rw [genusSeries, HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
  split
  · rfl
  · rw [PowerSeries.coeff_mk, if_neg]
    rintro ⟨g, hg⟩
    exact h g (by omega)

/-- The coefficient of genus `g` in the contribution of genus `h` and covering degree `k`. -/
def coverCoeff (g h k : ℕ) : ℚ :=
  (twoSinHalf k ^ (2 * (h : ℤ) - 2)).coeff (2 * (g : ℤ) - 2)

/-- The leading cover coefficient is that of the primitive curve. -/
theorem coverCoeff_one (g : ℕ) : coverCoeff g g 1 = 1 := by
  simp [coverCoeff, coeff_twoSinHalf_zpow_self]

/-- Coefficients of a contribution of one genus. -/
theorem coeff_multipleCoverTerm (n : ℕ → ℕ → ℚ) (d h : ℕ) (m : ℤ) :
    (multipleCoverTerm n d h).coeff m =
      ∑ k ∈ d.divisors, n h (d / k) / k * (twoSinHalf k ^ (2 * (h : ℤ) - 2)).coeff m := by
  rw [multipleCoverTerm, HahnSeries.coeff_sum]
  exact sum_congr rfl fun k _ => by
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

/-- Only genera `h ≤ g` meet the power `λ ^ (2g - 2)`. -/
theorem finsum_coeff_multipleCoverTerm (n : ℕ → ℕ → ℚ) (d g : ℕ) :
    ∑ᶠ h, (multipleCoverTerm n d h).coeff (2 * (g : ℤ) - 2) =
      ∑ p ∈ range (g + 1) ×ˢ d.divisors, n p.1 (d / p.2) / p.2 * coverCoeff g p.1 p.2 := by
  rw [finsum_eq_sum_of_support_subset _ (s := range (g + 1)), sum_product]
  · exact sum_congr rfl fun h _ => coeff_multipleCoverTerm n d h _
  · intro h hh
    simp only [Function.mem_support, coeff_multipleCoverTerm] at hh
    rw [coe_range, Set.mem_Iio]
    by_contra hlt
    refine hh (sum_eq_zero fun k hk => ?_)
    rw [coeff_twoSinHalf_zpow_of_lt (Nat.pos_of_mem_divisors hk).ne' (by omega), mul_zero]

/-- The multiple-cover formula is one equation for each genus and degree. -/
theorem isGopakumarVafaFamily_iff (N n : ℕ → ℕ → ℚ) :
    IsGopakumarVafaFamily N n ↔ ∀ d, 0 < d → ∀ g, N g d =
      ∑ p ∈ range (g + 1) ×ˢ d.divisors, n p.1 (d / p.2) / p.2 * coverCoeff g p.1 p.2 := by
  constructor
  · intro h d hd g
    rw [← finsum_coeff_multipleCoverTerm, ← h d hd, coeff_genusSeries]
  · intro h d hd m
    by_cases hm : ∃ g : ℕ, m = 2 * (g : ℤ) - 2
    · obtain ⟨g, rfl⟩ := hm
      rw [finsum_coeff_multipleCoverTerm, coeff_genusSeries, h d hd]
    · simp only [not_exists] at hm
      rw [coeff_genusSeries_of_ne _ hm]
      refine (finsum_eq_zero_of_forall_eq_zero fun j => ?_).symm
      rw [coeff_multipleCoverTerm]
      refine sum_eq_zero fun k hk => ?_
      have hk' := (Nat.pos_of_mem_divisors hk).ne'
      rcases lt_or_ge m (2 * (j : ℤ) - 2) with hlt | hge
      · rw [coeff_twoSinHalf_zpow_of_lt hk' hlt, mul_zero]
      · have hodd : Odd m := by
          by_contra hev
          rw [Int.not_odd_iff_even] at hev
          obtain ⟨r, hr⟩ := hev
          exact hm (r + 1).toNat (by omega)
        rw [coeff_twoSinHalf_zpow_of_odd hk' ⟨(j : ℤ) - 1, by ring⟩ hodd, mul_zero]

/-- The Gopakumar–Vafa invariants of `N`, solved from the triangular system. -/
def gopakumarVafaSolution (N : ℕ → ℕ → ℚ) : ℕ → ℕ → ℚ
  | g, d => N g d - ∑ p ∈ ((range (g + 1) ×ˢ d.divisors).erase (g, 1)).attach,
      gopakumarVafaSolution N p.1.1 (d / p.1.2) / p.1.2 * coverCoeff g p.1.1 p.1.2
termination_by g d => (g, d)
decreasing_by
  obtain ⟨⟨h, k⟩, hp⟩ := p
  simp only [mem_erase, ne_eq, Prod.mk.injEq, mem_product, Finset.mem_range, Nat.mem_divisors] at hp
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hp.2.1) with hlt | rfl
  · exact Prod.Lex.left _ _ hlt
  · have hk0 : k ≠ 0 := by rintro rfl; exact hp.2.2.2 (Nat.eq_zero_of_zero_dvd hp.2.2.1)
    exact Prod.Lex.right _ (Nat.div_lt_self (Nat.pos_of_ne_zero hp.2.2.2)
      (Nat.one_lt_iff_ne_zero_and_ne_one.2 ⟨hk0, fun hk => hp.1 ⟨rfl, hk⟩⟩))

/-- Every family of numbers has Gopakumar–Vafa invariants. -/
theorem isGopakumarVafaFamily_solution (N : ℕ → ℕ → ℚ) :
    IsGopakumarVafaFamily N (gopakumarVafaSolution N) := by
  rw [isGopakumarVafaFamily_iff]
  intro d hd g
  rw [← add_sum_erase _ _ (show (g, 1) ∈ range (g + 1) ×ˢ d.divisors by simp [hd.ne'])]
  simp only [coverCoeff_one, Nat.div_one, Nat.cast_one, div_one, mul_one]
  rw [gopakumarVafaSolution]
  conv_rhs => enter [2]; rw [← sum_attach]
  exact (sub_add_cancel _ _).symm

/-- Gopakumar–Vafa invariants in positive degree are unique. -/
theorem IsGopakumarVafaFamily.eq {N n n' : ℕ → ℕ → ℚ} (hn : IsGopakumarVafaFamily N n)
    (hn' : IsGopakumarVafaFamily N n') : ∀ g d, 0 < d → n g d = n' g d := by
  rw [isGopakumarVafaFamily_iff] at hn hn'
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ihg =>
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ihd =>
      intro hd
      have hmem : (g, 1) ∈ range (g + 1) ×ˢ d.divisors := by simp [hd.ne']
      have hrest : ∀ p ∈ (range (g + 1) ×ˢ d.divisors).erase (g, 1),
          n p.1 (d / p.2) / p.2 * coverCoeff g p.1 p.2 =
            n' p.1 (d / p.2) / p.2 * coverCoeff g p.1 p.2 := by
        rintro ⟨h, k⟩ hp
        simp only [mem_erase, ne_eq, Prod.mk.injEq, mem_product, Finset.mem_range,
          Nat.mem_divisors] at hp
        have hk0 : 0 < k := Nat.pos_of_dvd_of_pos hp.2.2.1 hd
        have hpos : 0 < d / k := Nat.div_pos (Nat.le_of_dvd hd hp.2.2.1) hk0
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hp.2.1) with hlt | rfl
        · rw [ihg h hlt _ hpos]
        · rw [ihd _ (Nat.div_lt_self hd (by
            have : k ≠ 1 := fun hk => hp.1 ⟨rfl, hk⟩
            omega)) hpos]
      have h1 := hn d hd g
      rw [hn' d hd g, ← add_sum_erase _ _ hmem, ← add_sum_erase _ _ hmem,
        sum_congr rfl hrest] at h1
      simpa [coverCoeff_one] using h1.symm

end GromovWitten
