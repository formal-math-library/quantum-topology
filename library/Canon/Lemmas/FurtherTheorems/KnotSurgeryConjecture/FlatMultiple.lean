import Canon.Lemmas.GukovManolescu.Antisymmetrization
import Canon.Lemmas.GukovManolescu.FiniteSeries
import Canon.Lemmas.FurtherTheorems.KnotSurgeryConjecture.FlatSeries

/-!
# Changes of the series of a knot by a flat series

Let the coefficients of the series of a knot have finitely many terms.  Multiplying them by
`1 + r η`, where `η` is flat, or adding `η` to one of them changes the series, but not its expansion
at `q = 1`.

## Main results

* `FurtherTheorems.KnotSurgeryConjecture.hasExpExpansion_one_add_smul_flatSeries_mul`
* `FurtherTheorems.KnotSurgeryConjecture.exists_not_isTwoPowerIntegral`
* `FurtherTheorems.KnotSurgeryConjecture.exists_add_flat`
-/

open GukovManolescu

namespace FurtherTheorems.KnotSurgeryConjecture

/-- The antisymmetrization of series with finitely many terms has such coefficients. -/
theorem finite_support_antisymmetrization {f : ℤ → HahnSeries ℚ ℚ}
    (hf : ∀ m, (f m).support.Finite) {k : ℤ} : (antisymmetrization f k).support.Finite := by
  rw [antisymmetrization_eq_ite]
  split_ifs
  · exact (hf k).subset (HahnSeries.support_smul_subset _ _)
  · exact (hf (-k)).subset ((HahnSeries.support_neg ..).subset.trans
      (HahnSeries.support_smul_subset _ _))
  · simp

/-! ### Multiples -/

/-- The factor `1 + r η` keeps the expansion of a series with finitely many terms. -/
theorem hasExpExpansion_one_add_smul_flatSeries_mul (r : ℚ) {f : HahnSeries ℚ ℚ}
    (hf : f.support.Finite) {a : ℕ → ℝ} (h : HasExpExpansion f a) :
    HasExpExpansion ((1 + r • flatSeries) * f) a := by
  have key : ∀ s : Finset ℚ,
      HasExpExpansion (flatSeries * ∑ e ∈ s, HahnSeries.single e (r * f.coeff e)) 0 := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using hasExpExpansion_single_mul_flatSeries 0 0
    | insert e s he ih =>
      rw [Finset.sum_insert he, mul_add, mul_comm flatSeries]
      simpa using (hasExpExpansion_single_mul_flatSeries e (r * f.coeff e)).add ih
  have hsum : r • f = ∑ e ∈ hf.toFinset, HahnSeries.single e (r * f.coeff e) := by
    ext e
    rw [HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul]
    by_cases he : e ∈ hf.toFinset
    · rw [Finset.sum_eq_single e (fun i _ hi => HahnSeries.coeff_single_of_ne hi.symm)
        fun h => absurd he h, HahnSeries.coeff_single_same]
    · rw [Finset.sum_eq_zero fun i hi =>
        HahnSeries.coeff_single_of_ne (ne_of_mem_of_not_mem hi he).symm]
      simp [show f.coeff e = 0 by simpa using he]
  have h1 := h.add (key hf.toFinset)
  rwa [← hsum, add_zero, mul_smul_comm, ← smul_mul_assoc, ← one_add_mul] at h1

/-- The factor `1 + η` keeps the expansion of a series with finitely many terms. -/
theorem hasExpExpansion_one_add_flatSeries_mul {f : HahnSeries ℚ ℚ} (hf : f.support.Finite)
    {a : ℕ → ℝ} (h : HasExpExpansion f a) : HasExpExpansion ((1 + flatSeries) * f) a := by
  simpa using hasExpExpansion_one_add_smul_flatSeries_mul 1 hf h

/-- A common factor of the `f_m` comes out of the series. -/
theorem antisymmetrization_mul (g : HahnSeries ℚ ℚ) (f : ℤ → HahnSeries ℚ ℚ) (k : ℤ) :
    antisymmetrization (fun m => g * f m) k = g * antisymmetrization f k := by
  rw [antisymmetrization_eq_ite, antisymmetrization_eq_ite]
  split_ifs
  · exact (mul_smul_comm ..).symm
  · rw [mul_neg, mul_smul_comm]
  · rw [mul_zero]

/-- The sum of two integral series is integral. -/
theorem isTwoPowerIntegral_add {c : ℕ} {δ : ℚ} {f g : HahnSeries ℚ ℚ}
    (hf : IsTwoPowerIntegral c δ f) (hg : IsTwoPowerIntegral c δ g) :
    IsTwoPowerIntegral c δ (f + g) := by
  obtain ⟨φ, hφ, hf⟩ := hf
  obtain ⟨γ, hγ, hg⟩ := hg
  refine ⟨φ + γ, fun a => ?_, fun e he => ?_⟩
  · rw [HahnSeries.coeff_add, HahnSeries.coeff_add, hφ, hγ]
    push_cast
    ring
  · by_cases h : f.coeff e = 0
    · exact hg e fun h' => he (by rw [HahnSeries.coeff_add, h, h', add_zero])
    · exact hf e h

/-- A product of integral series is integral. -/
theorem isTwoPowerIntegral_mul {f g : HahnSeries ℚ ℚ} (hf : IsTwoPowerIntegral 0 0 f)
    (hg : IsTwoPowerIntegral 0 0 g) : IsTwoPowerIntegral 0 0 (f * g) := by
  have key {f : HahnSeries ℚ ℚ} (hf : IsTwoPowerIntegral 0 0 f) {e : ℚ} (he : f.coeff e ≠ 0) :
      ∃ a b : ℤ, e = a ∧ f.coeff e = b := by
    obtain ⟨g, hg, hz⟩ := hf
    obtain ⟨a, rfl⟩ := hz e he
    exact ⟨a, g.coeff a, zero_add _, by rw [hg, pow_zero, div_one]⟩
  refine isTwoPowerIntegral_of_forall fun e he => ?_
  rw [HahnSeries.coeff_mul] at he ⊢
  obtain ⟨ij, hij, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  simp only [Finset.mem_antidiagonal] at hij
  obtain ⟨a, -, ha, -⟩ := key hf hij.1
  obtain ⟨a', -, ha', -⟩ := key hg hij.2.1
  refine ⟨⟨a + a', by rw [← hij.2.2, ha, ha']; push_cast; ring⟩, ?_⟩
  rw [pow_zero, one_mul]
  refine Finset.sum_induction _ (fun x : ℚ => ∃ b : ℤ, x = b)
    (fun x y ⟨b, hb⟩ ⟨b', hb'⟩ => ⟨b + b', by rw [hb, hb', Int.cast_add]⟩) ⟨0, by simp⟩
    fun kl hkl => ?_
  simp only [Finset.mem_antidiagonal, HahnSeries.mem_support] at hkl
  obtain ⟨-, b, -, hb⟩ := key hf hkl.1
  obtain ⟨-, b', -, hb'⟩ := key hg hkl.2.1
  exact ⟨b * b', by rw [Int.cast_mul, hb, hb']⟩

/-- The factor `1 + η` keeps the integrality of a series. -/
theorem isTwoPowerIntegral_one_add_flatSeries_mul {f : HahnSeries ℚ ℚ}
    (hf : IsTwoPowerIntegral 0 0 f) : IsTwoPowerIntegral 0 0 ((1 + flatSeries) * f) := by
  rw [one_add_mul]
  exact isTwoPowerIntegral_add hf (isTwoPowerIntegral_mul isTwoPowerIntegral_flatSeries hf)

/-- The factor `1 + η` changes every series that is not zero. -/
theorem one_add_flatSeries_mul_ne {f : HahnSeries ℚ ℚ} (hf : f ≠ 0) : (1 + flatSeries) * f ≠ f := by
  rw [one_add_mul, ne_eq, add_eq_left]
  refine mul_ne_zero (fun h => ?_) hf
  simpa [coeff_flatSeries_zero] using congrArg (HahnSeries.coeff · 0) h

/-- The flat series begins with its constant term. -/
theorem order_flatSeries : flatSeries.order = 0 := by
  have h0 : flatSeries.coeff 0 ≠ 0 := by simp [coeff_flatSeries_zero]
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h0) ?_
  have h1 : flatSeries.coeff flatSeries.order ≠ 0 := fun h =>
    h0 (by rw [HahnSeries.coeff_order_eq_zero.1 h, HahnSeries.coeff_zero])
  obtain ⟨m, hm⟩ := isTwoPowerIntegral_flatSeries.choose_spec.2 _ h1
  rw [hm, zero_add] at h1 ⊢
  by_contra! hneg
  have hneg' : m < 0 := by exact_mod_cast hneg
  have h2 {a : ℤ} (ha : 0 < a) : IsEmpty {n : ℤ // a * n ^ 2 + 0 * n + 0 = m} :=
    ⟨fun n => by nlinarith [n.2, mul_nonneg ha.le (sq_nonneg n.1)]⟩
  have h3 := h2 four_pos
  have h4 := h2 one_pos
  exact h1 (by rw [coeff_flatSeries, Nat.card_of_isEmpty, Nat.card_of_isEmpty]; simp)

/-- For a series other than zero some factor `1 + r η` destroys integrality. -/
theorem exists_not_isTwoPowerIntegral {f : HahnSeries ℚ ℚ} (hf : f ≠ 0) :
    ∃ r : ℚ, ∀ c δ, ¬ IsTwoPowerIntegral c δ ((1 + r • flatSeries) * f) := by
  have h0 : f.leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_ne_zero.2 hf
  refine ⟨1 / (3 * f.leadingCoeff) - 1, fun c δ ⟨g, hg, hz⟩ => ?_⟩
  have h1 : ((1 + (1 / (3 * f.leadingCoeff) - 1) • flatSeries) * f).coeff f.order = 1 / 3 := by
    have h2 := HahnSeries.coeff_mul_order_add_order flatSeries f
    rw [order_flatSeries, zero_add, HahnSeries.leadingCoeff_eq, order_flatSeries,
      coeff_flatSeries_zero, one_mul] at h2
    rw [one_add_mul, smul_mul_assoc, HahnSeries.coeff_add, HahnSeries.coeff_smul, h2,
      ← HahnSeries.leadingCoeff_eq, smul_eq_mul]
    field_simp
    ring
  obtain ⟨a, ha⟩ := hz _ (by rw [h1]; norm_num)
  have h2 := hg a
  rw [← ha, h1, eq_div_iff (by positivity), div_mul_eq_mul_div, div_eq_iff three_ne_zero, one_mul]
    at h2
  have h3 : (2 ^ c : ℤ) = g.coeff a * 3 := by exact_mod_cast h2
  have h4 := Int.prime_three.dvd_of_dvd_pow (Dvd.intro_left _ h3.symm)
  norm_num at h4

/-! ### Sums -/

/-- The antisymmetrization with a series `η` added at one odd positive index. -/
theorem antisymmetrization_add_single (f : ℤ → HahnSeries ℚ ℚ) (η : HahnSeries ℚ ℚ) {n : ℕ}
    (hn : Odd n) (k : ℤ) : antisymmetrization (fun m => f m + if m = n then η else 0) k =
      antisymmetrization f k + HahnSeries.single 0
        (if k = n then 1 / 2 else if k = -n then -1 / 2 else 0) * η := by
  have hn0 := hn.pos
  have hn' : Odd (n : ℤ) := by exact_mod_cast hn
  have hC : ∀ r : ℚ, HahnSeries.single 0 r * η = r • η := fun r => by
    rw [← HahnSeries.C_apply, HahnSeries.C_mul_eq_smul]
  rw [antisymmetrization_eq_ite, antisymmetrization_eq_ite, hC]
  by_cases hk : Odd k
  · rw [if_pos hk, if_pos hk]
    by_cases hk0 : 0 < k
    · rw [if_pos hk0, if_pos hk0, smul_add, if_neg (show k ≠ -n by omega)]
      split_ifs <;> simp
    · rw [if_neg hk0, if_neg hk0, smul_add, neg_add, if_neg (show k ≠ n by omega)]
      by_cases h : k = -n
      · rw [if_pos (by omega), if_pos h, neg_div, neg_smul]
      · rw [if_neg (by omega), if_neg h, smul_zero, neg_zero, zero_smul]
  · rw [if_neg hk, if_neg hk, if_neg (by rintro rfl; exact hk hn'),
      if_neg (by rintro rfl; exact hk hn'.neg), zero_smul, add_zero]

/-- **The series plus a flat series** at `x^{n/2}` is integral, has the same expansion, and differs
from the series at `x^{n/2}`, but at no other positive power of `x`. -/
theorem exists_add_flat {f : ℤ → HahnSeries ℚ ℚ} (hf : ∀ m, IsTwoPowerIntegral 0 0 (f m)) {n : ℕ}
    (hn : Odd n) : ∃ g : ℤ → HahnSeries ℚ ℚ, (∀ m, IsTwoPowerIntegral 0 0 (g m)) ∧
      (∀ k a, HasExpExpansion (antisymmetrization f k) a →
        HasExpExpansion (antisymmetrization g k) a) ∧
      (∀ m : ℕ, m ≠ n → antisymmetrization g m = antisymmetrization f m) ∧
        antisymmetrization g n ≠ antisymmetrization f n := by
  have key := antisymmetrization_add_single f flatSeries hn
  refine ⟨fun m => f m + if m = n then flatSeries else 0, fun m => ?_, fun k a h => ?_,
    fun m hm => ?_, fun h => ?_⟩
  · by_cases h : m = n
    · simpa only [if_pos h] using isTwoPowerIntegral_add (hf m) isTwoPowerIntegral_flatSeries
    · simpa only [if_neg h, add_zero] using hf m
  · have h1 := h.add (hasExpExpansion_single_mul_flatSeries 0
      (if k = n then 1 / 2 else if k = -n then -1 / 2 else 0))
    rwa [add_zero, ← key] at h1
  · rw [key, if_neg (by exact_mod_cast hm), if_neg (by have := hn.pos; omega),
      HahnSeries.single_eq_zero, zero_mul, add_zero]
  · rw [key, if_pos rfl, add_eq_left] at h
    have h1 := congrArg (HahnSeries.coeff · 0) h
    simp only [HahnSeries.coeff_single_zero_mul, coeff_flatSeries_zero, HahnSeries.coeff_zero] at h1
    norm_num at h1

end FurtherTheorems.KnotSurgeryConjecture
