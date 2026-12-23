/-
The series of the lens spaces L(f, 1).
-/
import Canon.Lemmas.NumberTheory.DedekindReciprocity
import Canon.Lemmas.WRT.OhtsukiCongruence.BoxSum

/-!
# The series of the lens spaces `L(f, 1)`

For a primitive root of unity `ζ` of odd prime order `p` the number
`ζ ^ (n (n² - 1) (1 - f) / 24) ∏ ((ζ ^ (-i / f) - 1) / (ζ ^ (-i) - 1)) ^ (n - i)`, the product over
`0 < i < n`, is congruent to a series in `ζ - 1` that does not depend on `p`.

## Main definitions

* `FurtherNotions.LensSeries.quotSeries r`: the series `((1 + X) ^ r - 1) / X`.
* `FurtherNotions.LensSeries.lensSeries n f`: the series of the product.

## Main results

* `FurtherNotions.LensSeries.mul_prod_eq_iff`: the series in terms of a Dedekind sum.
* `FurtherNotions.LensSeries.isCongr_lensSeries`: the congruence to the order `p - 2`.
-/

noncomputable section

open Finset CyclotomicAdic OhtsukiGauss OhtsukiLaplace

namespace FurtherNotions.LensSeries

/-- The series `((1 + X) ^ r - 1) / X`. -/
def quotSeries (r : ℚ) : PowerSeries ℚ := PowerSeries.mk fun n => Ring.choose r (n + 1)

/-- The series `((1 + X) ^ r - 1) / X` times `X` is `(1 + X) ^ r - 1`. -/
theorem X_mul_quotSeries (r : ℚ) : PowerSeries.X * quotSeries r = qPow r - 1 := by
  ext n
  rcases n with _ | n <;> simp [quotSeries, PowerSeries.coeff_succ_X_mul]

/-- The series `q ^ (n (n² - 1) (1 - f) / 24) ∏ ((q ^ (-i / f) - 1) / (q ^ (-i) - 1)) ^ (n - i)` in
`q - 1`, the product over `0 < i < n`: that of the lens space given by surgery on the unknot with
framing `f > 0`. -/
def lensSeries (n f : ℕ) : PowerSeries ℚ :=
  qPow (n * (n ^ 2 - 1) * (1 - f) / 24) *
    ∏ i ∈ Ico 1 n, (quotSeries (-i / f) * (quotSeries (-i))⁻¹) ^ (n - i)

/-- The series `((1 + X) ^ r - 1) / X` begins with `r`. -/
theorem constantCoeff_quotSeries (r : ℚ) : PowerSeries.constantCoeff (quotSeries r) = r := by
  simp [quotSeries, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- The sum of the numbers below `n`. -/
theorem sum_Ico_one (n : ℕ) : ∑ i ∈ Ico 1 n, i = n * (n - 1) / 2 := by
  rcases n with _ | n
  · rfl
  · rw [← sum_range_id, range_eq_Ico, sum_eq_sum_Ico_succ_bot n.succ_pos, Nat.zero_add,
      Nat.zero_add]

/-- The sum of `i (n - i)` over `0 < i < n` is `n (n² - 1) / 6`. -/
theorem six_mul_sum_Ico (n : ℕ) : 6 * ∑ i ∈ Ico 1 n, ((n - i : ℕ) : ℤ) * i = n * (n ^ 2 - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases n with _ | n
    · simp
    have h : ∑ i ∈ Ico 1 (n + 1), ((n + 1 + 1 - i : ℕ) : ℤ) * i =
        ∑ i ∈ Ico 1 (n + 1), ((n + 1 - i : ℕ) : ℤ) * i + (∑ i ∈ Ico 1 (n + 1), i : ℕ) := by
      rw [Nat.cast_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      rw [show n + 1 + 1 - i = n + 1 - i + 1 by have := (mem_Ico.1 hi).2; omega, Nat.cast_succ,
        add_one_mul]
    have h2 : 2 * (((n + 1) * n / 2 : ℕ) : ℤ) = (n + 1) * n := by
      exact_mod_cast Nat.mul_div_cancel' (mul_comm n (n + 1) ▸ (Nat.even_mul_succ_self n).two_dvd)
    rw [sum_Ico_succ_top (by omega), h, sum_Ico_one, Nat.add_sub_cancel_left, Nat.add_sub_cancel]
    push_cast at ih h2 ⊢
    linear_combination ih + 3 * h2

/-- The series `(1 + X) ^ r` begins with `1`. -/
theorem constantCoeff_qPow (r : ℚ) : PowerSeries.constantCoeff (qPow r) = 1 := by
  simp [qPow, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- The series of the lens space begins with `f ^ (-n (n - 1) / 2)`. -/
theorem constantCoeff_lensSeries (n f : ℕ) :
    PowerSeries.constantCoeff (lensSeries n f) = ((f : ℚ) ^ (n * (n - 1) / 2))⁻¹ := by
  have hsum : ∑ i ∈ Ico 1 n, (n - i) = n * (n - 1) / 2 := by
    rw [sum_Ico_reflect (fun i => i) _ (by omega), Nat.add_sub_cancel_left, Nat.add_sub_cancel,
      sum_Ico_one]
  rw [lensSeries, map_mul, map_prod, constantCoeff_qPow, one_mul, ← hsum, ← prod_pow_eq_pow_sum,
    ← prod_inv_distrib]
  refine prod_congr rfl fun i hi => ?_
  have : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by have := (mem_Ico.1 hi).1; omega)
  rw [map_pow, map_mul, PowerSeries.constantCoeff_inv, constantCoeff_quotSeries,
    constantCoeff_quotSeries, ← inv_pow]
  congr 1
  field_simp

/-- The coefficient of `X` in a product of powers, relative to the constant term. -/
theorem coeff_one_prod_pow {ι : Type*} (s : Finset ι) (F : ι → PowerSeries ℚ) (a : ι → ℚ)
    (e : ι → ℕ) (h : ∀ i ∈ s, PowerSeries.coeff 1 (F i) = a i * PowerSeries.constantCoeff (F i)) :
    PowerSeries.coeff 1 (∏ i ∈ s, F i ^ e i) =
      (∑ i ∈ s, e i * a i) * PowerSeries.constantCoeff (∏ i ∈ s, F i ^ e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hp : PowerSeries.coeff 1 (F i ^ e i) =
        e i * a i * PowerSeries.constantCoeff (F i ^ e i) := by
      rw [PowerSeries.coeff_one_pow, h i (mem_insert_self _ _), map_pow]
      rcases e i with _ | n
      · simp
      · rw [Nat.add_sub_cancel]
        ring
    rw [prod_insert hi, PowerSeries.coeff_one_mul, ih fun j hj => h j (mem_insert_of_mem hj), hp,
      sum_insert hi, map_mul]
    ring

/-- **The first coefficient.** The series of the lens space begins with
`f ^ (-n (n - 1) / 2) (1 - n (n² - 1) (f - 1) (f - 2) / (24 f) X)`. -/
theorem coeff_one_lensSeries (n : ℕ) {f : ℕ} (hf : f ≠ 0) :
    PowerSeries.coeff 1 (lensSeries n f) =
      -(n * (n ^ 2 - 1) * (f - 1) * (f - 2) / (24 * f)) * ((f : ℚ) ^ (n * (n - 1) / 2))⁻¹ := by
  have hq : ∀ r : ℚ, PowerSeries.coeff 1 (quotSeries r) =
      (r - 1) / 2 * PowerSeries.constantCoeff (quotSeries r) := fun r => by
    have h := Ring.choose_smul_choose r (show 1 ≤ 2 by norm_num)
    simp at h
    rw [constantCoeff_quotSeries, quotSeries, PowerSeries.coeff_mk]
    linarith
  have h0 : PowerSeries.coeff 1 (qPow (n * (n ^ 2 - 1) * (1 - f) / 24 : ℚ)) =
      n * (n ^ 2 - 1) * (1 - f) / 24 := by simp [qPow]
  have hi : ∀ i ∈ Ico 1 n, PowerSeries.coeff 1 (quotSeries (-i / f) * (quotSeries (-i))⁻¹) =
      (1 - (f : ℚ)⁻¹) / 2 * i *
        PowerSeries.constantCoeff (quotSeries (-i / f) * (quotSeries (-i))⁻¹) := fun i hi => by
    have h1 : PowerSeries.constantCoeff (quotSeries (-i)) ≠ 0 := by
      rw [constantCoeff_quotSeries, neg_ne_zero, Nat.cast_ne_zero]
      have := (mem_Ico.1 hi).1
      omega
    have h2 := PowerSeries.mul_inv_cancel _ h1
    have h3 := congrArg PowerSeries.constantCoeff h2
    have h4 := congrArg (PowerSeries.coeff 1) h2
    rw [PowerSeries.coeff_one_mul, hq, PowerSeries.coeff_one, if_neg one_ne_zero] at h4
    rw [map_mul, map_one] at h3
    rw [PowerSeries.coeff_one_mul, hq, map_mul]
    generalize PowerSeries.constantCoeff (quotSeries (-i / f)) = a,
      PowerSeries.constantCoeff (quotSeries (-i))⁻¹ = b at *
    linear_combination a * b * h4 -
      a * (PowerSeries.coeff 1 (quotSeries (-i))⁻¹ - (i + 1) / 2 * b) * h3
  have h5 : 6 * ∑ i ∈ Ico 1 n, ((n - i : ℕ) : ℚ) * i = n * (n ^ 2 - 1) := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℚ) (six_mul_sum_Ico n)
  have h6 := constantCoeff_lensSeries n f
  rw [lensSeries, map_mul, constantCoeff_qPow, one_mul] at h6
  have hf' : (f : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hf
  rw [lensSeries, PowerSeries.coeff_one_mul, h0, coeff_one_prod_pow _ _ _ _ hi, constantCoeff_qPow,
    h6]
  simp_rw [mul_left_comm _ ((1 - (f : ℚ)⁻¹) / 2), ← mul_sum]
  generalize ((f : ℚ) ^ (n * (n - 1) / 2))⁻¹ = c at *
  field_simp
  linear_combination 4 * (f - 1) * c * h5

/-- The Dedekind sum of `1` and `f`. -/
theorem dedekindSum_one {f : ℕ} (hf : f ≠ 0) :
    dedekindSum 1 f = (f - 1) * (f - 2) / (12 * f) := by
  have h := dedekindSum_reciprocity one_pos (Nat.pos_of_ne_zero hf) (Nat.coprime_one_left f)
  have h1 : dedekindSum f 1 = 0 := by simp [dedekindSum]
  have hf' : (f : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hf
  rw [h1] at h
  push_cast at h
  field_simp at h ⊢
  linear_combination h

/-- The powers of `q = 1 + X` in a product. -/
theorem prod_qPow (n : ℕ) (c : ℚ) :
    ∏ i ∈ Ico 1 n, qPow (c * i) ^ (n - i) = qPow (c * (n * (n ^ 2 - 1) / 6)) := by
  let χ : AddChar ℚ (PowerSeries ℚ) :=
    ⟨qPow, PowerSeries.binomialSeries_zero, PowerSeries.binomialSeries_add⟩
  have h6 : 6 * ∑ i ∈ Ico 1 n, ((n - i : ℕ) : ℚ) * i = n * (n ^ 2 - 1) := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℚ) (six_mul_sum_Ico n)
  have h := map_prod_eq_prod_of_addChar χ (Ico 1 n) fun i : ℕ => (n - i) • (c * i)
  simp only [AddChar.map_nsmul_eq_pow] at h
  refine h.trans (congrArg qPow ?_)
  rw [← h6, mul_div_cancel_left₀ _ (by norm_num), mul_sum]
  exact sum_congr rfl fun i _ => by rw [nsmul_eq_mul]; ring

/-- The difference `q ^ (r / 2) - q ^ (-r / 2)`. -/
theorem qPow_sub_qPow (r : ℚ) : qPow (r / 2) - qPow (-r / 2) =
    -(PowerSeries.X * quotSeries (-r)) * qPow (1 / 2 * r) := by
  rw [X_mul_quotSeries, neg_sub, sub_mul, one_mul, ← PowerSeries.binomialSeries_add]
  congr 2 <;> ring

/-- The series of the lens space is `q ^ (-n (n² - 1) s(1, f) / 2) ∏ ([i / f] / [i]) ^ (n - i)`, the
product over `0 < i < n`, with `[r] = (q ^ (r / 2) - q ^ (-r / 2)) / (q ^ (1 / 2) - q ^ (-1 / 2))`:
here with the denominators multiplied out. -/
theorem mul_prod_eq_iff (n : ℕ) {f : ℕ} (hf : f ≠ 0) {x : PowerSeries ℚ} :
    x * ∏ i ∈ Ico 1 n, (qPow (i / 2) - qPow (-i / 2)) ^ (n - i) =
        qPow (-(n * (n ^ 2 - 1) * dedekindSum 1 f / 2)) *
          ∏ i ∈ Ico 1 n, (qPow (i / f / 2) - qPow (-i / f / 2)) ^ (n - i) ↔
      x = lensSeries n f := by
  have hf' : (f : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hf
  have h0 : ∀ i ∈ Ico 1 n, PowerSeries.constantCoeff (quotSeries (-i)) ≠ 0 := fun i hi => by
    rw [constantCoeff_quotSeries, neg_ne_zero, Nat.cast_ne_zero]
    exact Nat.one_le_iff_ne_zero.1 (mem_Ico.1 hi).1
  have hD : ∏ i ∈ Ico 1 n, (qPow (i / 2) - qPow (-i / 2)) ^ (n - i) ≠ 0 :=
    prod_ne_zero_iff.2 fun i hi => pow_ne_zero _ <| by
      rw [qPow_sub_qPow]
      refine mul_ne_zero (neg_ne_zero.2 (mul_ne_zero PowerSeries.X_ne_zero fun h => ?_)) fun h => ?_
      · exact h0 i hi (by rw [h, map_zero])
      · simpa using congrArg PowerSeries.constantCoeff h
  have h1 : ∀ c : ℚ, ∏ i ∈ Ico 1 n, (qPow (c * i / 2) - qPow (-(c * i) / 2)) ^ (n - i) =
      (∏ i ∈ Ico 1 n, (-(PowerSeries.X * quotSeries (-(c * i)))) ^ (n - i)) *
        qPow (c / 2 * (n * (n ^ 2 - 1) / 6)) := fun c => by
    rw [← prod_qPow, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by rw [qPow_sub_qPow, mul_pow, ← mul_assoc, one_div_mul_eq_div]
  have h2 : (∏ i ∈ Ico 1 n, (quotSeries (-i / f) * (quotSeries (-i))⁻¹) ^ (n - i)) *
      ∏ i ∈ Ico 1 n, (-(PowerSeries.X * quotSeries (-i))) ^ (n - i) =
        ∏ i ∈ Ico 1 n, (-(PowerSeries.X * quotSeries (-i / f))) ^ (n - i) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i hi => ?_
    have h := PowerSeries.inv_mul_cancel (quotSeries (-i)) (h0 i hi)
    rw [← mul_pow]
    congr 1
    linear_combination -(PowerSeries.X * quotSeries (-i / f)) * h
  have h3 := h1 1
  have h4 := h1 (f : ℚ)⁻¹
  simp only [one_mul, inv_mul_eq_div, ← neg_div] at h3 h4
  have h5 : qPow (n * (n ^ 2 - 1) * (1 - f) / 24) * qPow (1 / 2 * (n * (n ^ 2 - 1) / 6)) =
      qPow (-(n * (n ^ 2 - 1) * dedekindSum 1 f / 2)) *
        qPow ((f : ℚ)⁻¹ / 2 * (n * (n ^ 2 - 1) / 6)) := by
    rw [← PowerSeries.binomialSeries_add, ← PowerSeries.binomialSeries_add, dedekindSum_one hf]
    congr 1
    field_simp
    ring
  refine Iff.trans (Eq.congr_right ?_) (mul_left_inj' hD)
  rw [h3, h4, ← h2, lensSeries]
  generalize ∏ i ∈ Ico 1 n, (quotSeries (-i / f) * (quotSeries (-i))⁻¹) ^ (n - i) = a,
    ∏ i ∈ Ico 1 n, (-(PowerSeries.X * quotSeries (-i))) ^ (n - i) = b
  linear_combination -a * b * h5

variable {p : ℕ} [hp : Fact p.Prime] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p)

/-- The character at an integer is that power of `ζ`. -/
theorem character_zpow (a : ℤ) : character hζ (a : ZMod p) = ζ ^ a := by
  have h1 : character hζ 1 = ζ := by
    rw [character_apply, ZMod.val_one, pow_one]
  rw [← zsmul_one a, AddChar.map_zsmul_eq_zpow, h1]

/-- A quotient of integers with denominator prime to `p` is `p`-integral, and its residue is the
quotient of the residues. -/
theorem isPIntegral_div {a b : ℤ} (hb : (b : ZMod p) ≠ 0) :
    IsPIntegral p ((a : ℚ) / b) ∧ (((a : ℚ) / b : ℚ) : ZMod p) = (a : ZMod p) / b := by
  have h : IsPIntegral p ((a : ℚ) / b) := fun hd => hb
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ((Int.natCast_dvd_natCast.2 hd).trans (by
      rw [← Rat.divInt_eq_div]; exact Rat.den_dvd a b)))
  refine ⟨h, ?_⟩
  have hb0 : (b : ℚ) ≠ 0 := fun h0 => hb (by rw [Int.cast_eq_zero.1 h0, Int.cast_zero])
  have hmul : ((a : ℚ) / b).num * b = a * ((a : ℚ) / b).den := by
    have := ((a : ℚ) / b).num_div_den
    have hd : (((a : ℚ) / b).den : ℚ) ≠ 0 := by exact_mod_cast ((a : ℚ) / b).den_nz
    rw [div_eq_div_iff hd hb0] at this
    exact_mod_cast this
  rw [Rat.cast_def, div_eq_div_iff (natCast_den_ne_zero h) hb]
  exact_mod_cast congrArg (Int.cast : ℤ → ZMod p) hmul

/-- The quotient `(ζ ^ r - 1) / (ζ - 1)` is congruent to its series. -/
theorem isCongr_quotSeries {r : ℚ} (hr : IsPIntegral p r) :
    IsCongr p ζ (p - 2) (quotSeries r) ((character hζ (r : ZMod p) - 1) / (ζ - 1)) := by
  have hz : ζ - 1 ≠ 0 := sub_ne_zero.2 (hζ.ne_one hp.out.one_lt)
  have := hp.out.two_le
  refine (isCongr_X_pow_mul_iff hz (m := 1)).1 ?_
  rw [pow_one, pow_one, X_mul_quotSeries, mul_div_cancel₀ _ hz, show p - 2 + 1 = p - 1 by omega]
  exact (isCongr_addChar hζ hr).sub isCongr_one

/-- **The series of the lens spaces.** -/
theorem isCongr_lensSeries (hp2 : p ≠ 2) {n f : ℕ} (hn : n ≤ p) (hf : ¬ p ∣ f) {R : ℤ}
    (hR : 6 * R = n * (n ^ 2 - 1)) :
    IsCongr p ζ (p - 2) (lensSeries n f)
      (character hζ ((1 - f) * R / 4) *
        ∏ i ∈ Ico 1 n,
          ((character hζ (-(i / f)) - 1) / (character hζ (-i) - 1)) ^ (n - i)) := by
  have hp3 := hp.out.odd_of_ne_two hp2
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (ringChar_ne_two hp2)
  have hz : ζ - 1 ≠ 0 := sub_ne_zero.2 (hζ.ne_one hp.out.one_lt)
  have hfz : ((f : ℤ) : ZMod p) ≠ 0 := by rwa [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
  obtain ⟨i1, e1⟩ := isPIntegral_div (p := p) (a := (1 - f) * R) (b := 4) (by
    rw [show ((4 : ℤ) : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2)
  have hr : (n * (n ^ 2 - 1) * (1 - f) / 24 : ℚ) = (((1 - f) * R : ℤ) : ℚ) / (4 : ℤ) := by
    have : (6 : ℚ) * R = n * (n ^ 2 - 1) := by exact_mod_cast hR
    rw [← this]
    push_cast
    ring
  rw [lensSeries, hr]
  refine IsCongr.mul ?_ (isCongr_prod _ _ _ fun i hi => IsCongr.pow ?_ _)
  · have h := (isCongr_addChar hζ i1).mono (show p - 2 ≤ p - 1 by omega)
    rw [e1] at h
    simpa using h
  · obtain ⟨hi1, hi2⟩ := mem_Ico.1 hi
    obtain ⟨i2, e2⟩ := isPIntegral_div (p := p) (a := -i) hfz
    have h1 := isCongr_quotSeries hζ i2
    have h2 := (isCongr_quotSeries hζ (isPIntegral_intCast (-i))).inv_of_constantCoeff hζ
      (by have := hp.out.two_le; omega) (by
        rw [constantCoeff_quotSeries, Rat.num_intCast, dvd_neg, Int.natCast_dvd_natCast]
        exact fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega))
    have h3 := h1.mul h2.2
    rw [e2, ← div_eq_mul_inv, div_div_div_cancel_right₀ hz] at h3
    simpa [neg_div] using h3

end FurtherNotions.LensSeries

end
