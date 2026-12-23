/-
The multiple-cover numbers of the resolved conifold.
-/
import Canon.Lemmas.GopakumarVafa.SinSeries
import Canon.Lemmas.GopakumarVafa.MultipleCover

/-!
# The multiple-cover numbers of the resolved conifold

The numbers `|B_2g| d ^ (2 g - 3) / (2 g (2 g - 2)!)`, with `1 / d ^ 3` in genus zero, are the
coefficients of `d⁻¹ (2 sin (d λ / 2)) ^ (-2)`.  Hence their Gopakumar–Vafa invariants are those
of one class of genus zero and degree one.

## Main results

* `GopakumarVafa.genusSeries_conifoldNumber`: the genus series of one degree.
* `GopakumarVafa.isGopakumarVafaFamily_conifoldNumber`: the invariants.
* `GopakumarVafa.eq_of_isGopakumarVafaFamily`: they are the only ones.
-/

noncomputable section

namespace GopakumarVafa

open GromovWitten Finset
open scoped Nat

/-- The genus `g` multiple-cover number of degree `d`. -/
def conifoldNumber (g d : ℕ) : ℚ := doubleSinCoeff g * (d : ℚ) ^ (2 * (g : ℤ) - 3)

/-- In genus zero the number of degree `d` is `1 / d ^ 3`. -/
theorem conifoldNumber_zero (d : ℕ) : conifoldNumber 0 d = 1 / (d : ℚ) ^ 3 := by
  simp [conifoldNumber, zpow_neg, zpow_ofNat]

/-- In positive genus the number of degree `d` is `|B_2g| d ^ (2 g - 3) / (2 g (2 g - 2)!)`. -/
theorem conifoldNumber_of_pos {g : ℕ} (hg : g ≠ 0) (d : ℕ) :
    conifoldNumber g d =
      |bernoulli (2 * g)| * (d : ℚ) ^ (2 * (g : ℤ) - 3) / (2 * g * (2 * g - 2)! : ℚ) := by
  rw [conifoldNumber, doubleSinCoeff_eq_abs hg]
  ring

/-- **The genus series of one degree** is `d⁻¹ (2 sin (d λ / 2)) ^ (-2)`. -/
theorem genusSeries_conifoldNumber {d : ℕ} (hd : d ≠ 0) :
    (genusSeries fun g => conifoldNumber g d) =
      HahnSeries.C ((d : ℚ)⁻¹) * twoSinHalf d ^ (-2 : ℤ) := by
  ext m
  rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  by_cases hm : ∃ g : ℕ, m = 2 * (g : ℤ) - 2
  · obtain ⟨g, rfl⟩ := hm
    rw [coeff_genusSeries, coeff_twoSinHalf_zpow_neg_two hd, conifoldNumber,
      show 2 * (g : ℤ) - 3 = 2 * (g : ℤ) - 2 - 1 by ring, zpow_sub_one₀ (by exact_mod_cast hd)]
    ring
  · simp only [not_exists] at hm
    rw [coeff_genusSeries_of_ne _ hm]
    rcases Int.even_or_odd m with ⟨r, hr⟩ | hodd
    · rw [coeff_twoSinHalf_zpow_of_lt hd, mul_zero]
      by_contra h
      exact hm (r + 1).toNat (by omega)
    · rw [coeff_twoSinHalf_zpow_of_odd hd (by decide) hodd, mul_zero]

/-- **The invariants of the resolved conifold**: numbers with the multiple-cover values in
positive degree come from one class of genus zero and degree one. -/
theorem isGopakumarVafaFamily_conifoldNumber {N : ℕ → ℕ → ℚ}
    (hN : ∀ g d, 0 < d → N g d = conifoldNumber g d) :
    IsGopakumarVafaFamily N fun h e => if h = 0 ∧ e = 1 then 1 else 0 := by
  intro d hd m
  have hz : ∀ h, h ≠ 0 → (multipleCoverTerm
      (fun h e => if h = 0 ∧ e = 1 then (1 : ℚ) else 0) d h).coeff m = 0 := fun h hh => by
    rw [coeff_multipleCoverTerm]
    exact sum_eq_zero fun k _ => by rw [if_neg fun e => hh e.1, zero_div, zero_mul]
  rw [funext fun g => hN g d hd, genusSeries_conifoldNumber hd.ne',
    finsum_eq_single _ 0 hz, coeff_multipleCoverTerm, sum_eq_single d]
  · rw [if_pos ⟨rfl, Nat.div_self hd⟩, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
      smul_eq_mul, one_div]
    norm_num
  · intro k hk hkd
    rw [if_neg, zero_div, zero_mul]
    rintro ⟨-, he⟩
    exact hkd (Nat.eq_of_dvd_of_div_eq_one (Nat.dvd_of_mem_divisors hk) he)
  · exact fun hd' => absurd (Nat.mem_divisors_self d hd.ne') hd'

/-- The invariants of the multiple-cover numbers are `1` at genus zero and degree one and `0`
elsewhere. -/
theorem eq_of_isGopakumarVafaFamily {N n : ℕ → ℕ → ℚ}
    (hN : ∀ g d, 0 < d → N g d = conifoldNumber g d) (hn : IsGopakumarVafaFamily N n) :
    ∀ h e, 0 < e → n h e = if h = 0 ∧ e = 1 then 1 else 0 :=
  hn.eq (isGopakumarVafaFamily_conifoldNumber hN)

/-- The invariants exist and are unique in positive degree. -/
theorem existsUnique_isGopakumarVafaFamily (N : ℕ → ℕ → ℚ) :
    ∃! n : ℕ → ℕ → ℚ, (∀ h, n h 0 = 0) ∧ IsGopakumarVafaFamily N n := by
  refine ⟨fun h e => if e = 0 then 0 else gopakumarVafaSolution N h e, ⟨fun h => if_pos rfl, ?_⟩,
    fun n ⟨hn0, hn⟩ => ?_⟩
  · rw [isGopakumarVafaFamily_iff]
    intro d hd g
    rw [(isGopakumarVafaFamily_iff N _).1 (isGopakumarVafaFamily_solution N) d hd g]
    refine sum_congr rfl fun p hp => ?_
    rw [if_neg (Nat.div_pos (Nat.divisor_le (mem_product.1 hp).2)
      (Nat.pos_of_mem_divisors (mem_product.1 hp).2)).ne']
  · funext h e
    rcases eq_or_ne e 0 with rfl | he
    · rw [hn0, if_pos rfl]
    · rw [if_neg he]
      exact hn.eq (isGopakumarVafaFamily_solution N) h e (Nat.pos_of_ne_zero he)

end GopakumarVafa
