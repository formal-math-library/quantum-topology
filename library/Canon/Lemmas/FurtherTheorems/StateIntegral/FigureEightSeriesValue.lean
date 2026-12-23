/-
The values of the q-series of the figure-eight knot at complex numbers.
-/
import Canon.Lemmas.KnotResurgence.FigureEightDescendantOne
import Canon.Lemmas.FurtherTheorems.StateIntegral.FigureEightSeries
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal

/-!
# The values of the q-series of the figure-eight knot

The Laurent series `G⁰` and `G¹` of the figure-eight knot converge for `0 < |q| < 1`, and their sums
are the analytic functions of the same name.

## Main results

* `FurtherTheorems.StateIntegral.FigureEight.hasSum_seriesZero`: the values of `G⁰`.
* `FurtherTheorems.StateIntegral.FigureEight.hasSum_seriesOne`: the values of `G¹`.
-/

noncomputable section

open Filter

namespace FurtherTheorems.StateIntegral.FigureEight

variable {q v w : ℂ} {f g : PowerSeries ℂ} {B C : ℝ}

/-- The power series `f` converges at `q` to `v`, and the absolute values of its terms have a sum of
at most `B`. -/
structure ConvergesAt (q : ℂ) (f : PowerSeries ℂ) (v : ℂ) (B : ℝ) : Prop where
  /-- The series converges. -/
  hasSum : HasSum (fun n => PowerSeries.coeff n f * q ^ n) v
  /-- The bound on the absolute values. -/
  le : ∑' n, ‖PowerSeries.coeff n f * q ^ n‖ ≤ B

namespace ConvergesAt

theorem nonneg (h : ConvergesAt q f v B) : 0 ≤ B :=
  (tsum_nonneg fun _ => norm_nonneg _).trans h.le

theorem add (hf : ConvergesAt q f v B) (hg : ConvergesAt q g w C) :
    ConvergesAt q (f + g) (v + w) (B + C) where
  hasSum := by simpa [add_mul] using hf.hasSum.add hg.hasSum
  le := by
    refine le_trans ?_ (add_le_add hf.le hg.le)
    rw [← hf.hasSum.summable.norm.tsum_add hg.hasSum.summable.norm]
    refine Summable.tsum_le_tsum (fun n => ?_) ?_
      (hf.hasSum.summable.norm.add hg.hasSum.summable.norm)
    · rw [map_add, add_mul]
      exact norm_add_le _ _
    · simpa [add_mul] using (hf.hasSum.add hg.hasSum).summable.norm

theorem mul (hf : ConvergesAt q f v B) (hg : ConvergesAt q g w C) :
    ConvergesAt q (f * g) (v * w) (B * C) := by
  have h (n : ℕ) : PowerSeries.coeff n (f * g) * q ^ n =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        PowerSeries.coeff p.1 f * q ^ p.1 * (PowerSeries.coeff p.2 g * q ^ p.2) := by
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, pow_add]
    ring
  have hf' := hf.hasSum.summable.norm
  have hg' := hg.hasSum.summable.norm
  constructor
  · simp only [h]
    rw [← hf.hasSum.tsum_eq, ← hg.hasSum.tsum_eq,
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf' hg']
    exact (summable_norm_sum_mul_antidiagonal_of_summable_norm hf' hg').of_norm.hasSum
  · refine le_trans ?_ (mul_le_mul hf.le hg.le (tsum_nonneg fun _ => norm_nonneg _) hf.nonneg)
    have hf'' : Summable fun n => ‖‖PowerSeries.coeff n f * q ^ n‖‖ := by simpa using hf'
    have hg'' : Summable fun n => ‖‖PowerSeries.coeff n g * q ^ n‖‖ := by simpa using hg'
    have hs := (summable_norm_sum_mul_antidiagonal_of_summable_norm hf'' hg'').of_norm
    have hs' := summable_norm_sum_mul_antidiagonal_of_summable_norm hf' hg'
    simp only [h]
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf'' hg'']
    exact hs'.tsum_le_tsum (fun n => (norm_sum_le _ _).trans_eq
      (Finset.sum_congr rfl fun p _ => norm_mul _ _)) hs

theorem mono (h : ConvergesAt q f v B) (hB : B ≤ C) : ConvergesAt q f v C :=
  ⟨h.hasSum, h.le.trans hB⟩

/-- The value at `q` is unique. -/
theorem unique (hf : ConvergesAt q f v B) (hf' : ConvergesAt q f w C) : v = w :=
  hf.hasSum.unique hf'.hasSum

end ConvergesAt

theorem convergesAt_C (q a : ℂ) : ConvergesAt q (PowerSeries.C a) a ‖a‖ := by
  have h (n : ℕ) (hn : n ≠ 0) : PowerSeries.coeff n (PowerSeries.C a) * q ^ n = 0 := by
    rw [PowerSeries.coeff_C, if_neg hn, zero_mul]
  constructor
  · simpa using hasSum_single 0 h
  · rw [tsum_eq_single 0 fun n hn => by rw [h n hn, norm_zero]]
    simp

theorem convergesAt_X_pow (q : ℂ) (k : ℕ) :
    ConvergesAt q (PowerSeries.X ^ k) (q ^ k) (‖q‖ ^ k) := by
  have h (n : ℕ) (hn : n ≠ k) : PowerSeries.coeff n (PowerSeries.X ^ k) * q ^ n = 0 := by
    rw [PowerSeries.coeff_X_pow, if_neg hn, zero_mul]
  constructor
  · simpa using hasSum_single k h
  · rw [tsum_eq_single k fun n hn => by rw [h n hn, norm_zero]]
    simp

/-- The inverse of `1 - q ^ k` for `k ≥ 1` has coefficients of absolute value at most `1`. -/
theorem norm_coeff_inv_le {k : ℕ} (hk : k ≠ 0) (n : ℕ) :
    ‖PowerSeries.coeff n (1 - PowerSeries.X ^ k : PowerSeries ℂ)⁻¹‖ ≤ 1 := by
  have h : (1 - PowerSeries.X ^ k : PowerSeries ℂ)⁻¹ =
      1 + PowerSeries.X ^ k * (1 - PowerSeries.X ^ k)⁻¹ := by
    have := PowerSeries.mul_inv_cancel (1 - PowerSeries.X ^ k : PowerSeries ℂ) (by simp [hk])
    linear_combination this
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [h, map_add, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
    split_ifs with h0 hkn hkn
    · lia
    · simp
    · simpa using ih (n - k) (by lia)
    · simp

/-- The inverse of `1 - q ^ k` for `k ≥ 1` converges in the unit disc. -/
theorem convergesAt_inv (hq : ‖q‖ < 1) {k : ℕ} (hk : k ≠ 0) :
    ConvergesAt q (1 - PowerSeries.X ^ k)⁻¹ (1 - q ^ k)⁻¹ (1 - ‖q‖)⁻¹ := by
  have hle (n : ℕ) : ‖PowerSeries.coeff n (1 - PowerSeries.X ^ k : PowerSeries ℂ)⁻¹ * q ^ n‖ ≤
      ‖q‖ ^ n := by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (by positivity) (norm_coeff_inv_le hk n)
  have hgeo := summable_geometric_of_lt_one (norm_nonneg q) hq
  have hs := Summable.of_norm_bounded hgeo hle
  obtain ⟨v, hv⟩ := hs
  have hv' : ConvergesAt q (1 - PowerSeries.X ^ k)⁻¹ v (1 - ‖q‖)⁻¹ :=
    ⟨hv, by
      rw [← tsum_geometric_of_lt_one (norm_nonneg q) hq]
      exact Summable.tsum_le_tsum hle hv.summable.norm hgeo⟩
  have h := ((convergesAt_C q 1).add ((convergesAt_C q (-1)).mul (convergesAt_X_pow q k))).mul hv'
  have h1 : (PowerSeries.C 1 + PowerSeries.C (-1) * PowerSeries.X ^ k : PowerSeries ℂ) *
      (1 - PowerSeries.X ^ k)⁻¹ = PowerSeries.C 1 := by
    have := PowerSeries.mul_inv_cancel (1 - PowerSeries.X ^ k : PowerSeries ℂ) (by simp [hk])
    rw [map_neg, map_one]
    linear_combination this
  rw [h1] at h
  have := h.unique (convergesAt_C q 1)
  rwa [eq_inv_of_mul_eq_one_right (a := 1 - q ^ k) (b := v) (by linear_combination this)] at hv'

theorem convergesAt_pochhammer_inv (hq : ‖q‖ < 1) (n : ℕ) : ConvergesAt q (pochhammer n)⁻¹
    (∏ i ∈ Finset.range n, (1 - q ^ (i + 1)))⁻¹ ((1 - ‖q‖)⁻¹ ^ n) := by
  induction n with
  | zero =>
    have h : (pochhammer 0)⁻¹ = PowerSeries.C 1 := by
      have := PowerSeries.mul_inv_cancel (1 : PowerSeries ℂ) (by simp)
      rwa [one_mul, ← map_one PowerSeries.C] at this
    rw [h, Finset.prod_range_zero, inv_one, pow_zero]
    simpa only [norm_one] using convergesAt_C q 1
  | succ n ih =>
    rw [pochhammer_succ_inv, Finset.prod_range_succ, mul_inv, pow_succ]
    have h := convergesAt_inv hq (k := n + 1) (by lia)
    exact ih.mul h

/-- The Eisenstein series converges in the unit disc. -/
theorem exists_convergesAt_eisenstein (hq : ‖q‖ < 1) :
    ∃ B, ConvergesAt q eisenstein (FigureEightDescendant.eisensteinOne q) B := by
  have hs : Summable fun k : ℕ => (k.divisors.card : ℂ) * q ^ k := by
    refine .of_norm_bounded (summable_norm_pow_mul_geometric_of_norm_lt_one 1 hq) fun k => ?_
    rw [norm_mul, norm_mul, pow_one, Complex.norm_natCast, Complex.norm_natCast]
    gcongr
    exact Nat.card_divisors_le_self k
  have hv : ∑' k : ℕ, (k.divisors.card : ℂ) * q ^ k =
      ∑' n : ℕ, q ^ (n + 1) / (1 - q ^ (n + 1)) := by
    have h := tsum_pow_div_one_sub_eq_tsum_sigma hq 0
    rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ => (n : ℂ) ^ 0 * q ^ n / (1 - q ^ n)),
      tsum_pnat_eq_tsum_succ (f := fun n : ℕ => (ArithmeticFunction.sigma 0 n : ℂ) * q ^ n)] at h
    rw [hs.tsum_eq_zero_add]
    simp only [pow_zero, one_mul, ArithmeticFunction.sigma_zero_apply] at h
    rw [h]
    simp
  have hD : ConvergesAt q (PowerSeries.mk fun k => (k.divisors.card : ℂ))
      (∑' n : ℕ, q ^ (n + 1) / (1 - q ^ (n + 1))) _ :=
    ⟨by simpa only [PowerSeries.coeff_mk, ← hv] using hs.hasSum, le_rfl⟩
  have h := (convergesAt_C q 1).add ((convergesAt_C q (-4)).mul hD)
  have e : eisenstein = PowerSeries.C 1 + PowerSeries.C (-4) *
      PowerSeries.mk fun k => (k.divisors.card : ℂ) := by
    rw [eisenstein, map_one, map_neg, map_ofNat, neg_mul, sub_eq_add_neg]
  have e' : FigureEightDescendant.eisensteinOne q =
      1 + -4 * ∑' n : ℕ, q ^ (n + 1) / (1 - q ^ (n + 1)) := by
    rw [FigureEightDescendant.eisensteinOne]
    ring
  exact ⟨_, by rw [e, e']; exact h⟩

/-- The factors of the terms of `G¹` converge, with bounds that grow linearly. -/
theorem exists_convergesAt_derivativeFactor (hq : ‖q‖ < 1) : ∃ B, ∀ n : ℕ,
    ConvergesAt q (derivativeFactor n) (FigureEightDescendant.bracket q n)
      (B + 4 * (1 - ‖q‖)⁻¹ * n) := by
  obtain ⟨B, hB⟩ := exists_convergesAt_eisenstein hq
  refine ⟨B, fun n => ?_⟩
  induction n with
  | zero =>
    rw [derivativeFactor, FigureEightDescendant.bracket]
    simpa only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero, Nat.cast_zero] using hB
  | succ n ih =>
    have h := (convergesAt_C q 2).mul (((convergesAt_C q 1).add (convergesAt_X_pow q (n + 1))).mul
      (convergesAt_inv hq (k := n + 1) (by lia)))
    have e : FigureEightDescendant.bracket q (n + 1) = FigureEightDescendant.bracket q n +
        2 * ((1 + q ^ (n + 1)) * (1 - q ^ (n + 1))⁻¹) := by
      rw [FigureEightDescendant.bracket, FigureEightDescendant.bracket, Finset.sum_range_succ]
      ring
    rw [map_one, map_ofNat] at h
    rw [derivativeFactor_succ, e]
    refine (ih.add h).mono ?_
    have h0 : 0 ≤ (1 - ‖q‖)⁻¹ := inv_nonneg.2 (sub_nonneg.2 hq.le)
    have h1 : ‖q‖ ^ (n + 1) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
    rw [norm_one, Complex.norm_ofNat]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right h1 h0]

/-- A power series times `q ^ e` as a sum over the integers. -/
theorem ConvergesAt.hasSum_shift (hq0 : q ≠ 0) (h : ConvergesAt q f v B) (e : ℤ) :
    HasSum (fun k : ℤ => (HahnSeries.single e 1 * HahnSeries.ofPowerSeries ℤ ℂ f :
        LaurentSeries ℂ).coeff k * q ^ k) (q ^ e * v) ∧
      ∑' k : ℤ, ‖(HahnSeries.single e 1 * HahnSeries.ofPowerSeries ℤ ℂ f :
        LaurentSeries ℂ).coeff k * q ^ k‖ ≤ ‖q‖ ^ e * B := by
  have hi : Function.Injective fun n : ℕ => e + n := fun a b h => by simpa using h
  have h0 (k : ℤ) (hk : k ∉ Set.range fun n : ℕ => e + n) :
      (HahnSeries.single e 1 * HahnSeries.ofPowerSeries ℤ ℂ f : LaurentSeries ℂ).coeff k = 0 := by
    by_contra! h
    exact hk ⟨(k - e).toNat, by
      have := le_of_coeff_single_mul_ne_zero h
      simp [this]⟩
  have h1 (n : ℕ) : (HahnSeries.single e 1 * HahnSeries.ofPowerSeries ℤ ℂ f :
      LaurentSeries ℂ).coeff (e + n) * q ^ (e + n : ℤ) =
        q ^ e * (PowerSeries.coeff n f * q ^ n) := by
    rw [HahnSeries.coeff_single_mul, PowerSeries.coeff_coe, if_neg (by simp), zpow_add₀ hq0]
    simp
    ring
  constructor
  · rw [← hi.hasSum_iff fun k hk => by rw [h0 k hk, zero_mul]]
    simpa only [Function.comp_def, h1] using h.hasSum.mul_left (q ^ e)
  · rw [← hi.tsum_eq]
    · simp only [h1, norm_mul (q ^ e), norm_zpow, tsum_mul_left]
      exact mul_le_mul_of_nonneg_left h.le (by positivity)
    · intro k hk
      by_contra h
      exact hk (by simp only [h0 k h, zero_mul, norm_zero])

/-- The values of the sum of a summable family. -/
theorem hasSum_hsum_shiftedFamily (hq0 : q ≠ 0) {e : ℕ → ℤ} (he : Tendsto e atTop atTop)
    {c : ℕ → PowerSeries ℂ} {v : ℕ → ℂ} {B : ℕ → ℝ} (h : ∀ n, ConvergesAt q (c n) (v n) (B n))
    (hs : Summable fun n => ‖q‖ ^ e n * B n) :
    HasSum (fun k : ℤ => (shiftedFamily e he c).hsum.coeff k * q ^ k) (∑' n, q ^ e n * v n) := by
  have hF : Summable fun p : ℕ × ℤ => (shiftedFamily e he c p.1).coeff p.2 * q ^ p.2 :=
    .of_norm ((summable_prod_of_nonneg fun _ => norm_nonneg _).2
      ⟨fun n => ((h n).hasSum_shift hq0 (e n)).1.summable.norm,
        hs.of_nonneg_of_le (fun n => tsum_nonneg fun _ => norm_nonneg _)
          fun n => ((h n).hasSum_shift hq0 (e n)).2⟩)
  have h1 := hF.hasSum.prod_fiberwise fun n => ((h n).hasSum_shift hq0 (e n)).1
  rw [h1.tsum_eq]
  refine ((Equiv.prodComm ℤ ℕ).hasSum_iff.2 hF.hasSum).prod_fiberwise fun k => ?_
  rw [HahnSeries.SummableFamily.coeff_hsum_eq_sum, Finset.sum_mul]
  refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
  rw [Finsupp.notMem_support_iff, HahnSeries.SummableFamily.coeff_def] at hn
  simp [hn]

/-- The powers with exponents `n (n + 1) / 2 + m n` decay faster than any geometric sequence. -/
theorem summable_pow_exponent {r : ℝ} (hr0 : 0 < r) (hr : r < 1) (K : ℝ) (m : ℤ) :
    Summable fun n => r ^ exponent m n * K ^ n := by
  have h : Tendsto (fun n : ℕ => r ^ (1 + m) * |K| * r ^ n) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr).const_mul (r ^ (1 + m) * |K|)
  refine summable_of_ratio_norm_eventually_le one_half_lt_one ?_
  filter_upwards [h.eventually (ge_mem_nhds (one_half_pos (α := ℝ)))] with n hn
  rw [exponent_succ, zpow_add₀ hr0.ne', show (n : ℤ) + 1 + m = 1 + m + n by ring,
    zpow_add₀ hr0.ne', zpow_natCast, pow_succ]
  simp only [norm_mul, Real.norm_eq_abs] at hn ⊢
  have h1 : |r ^ (1 + m)| = r ^ (1 + m) := abs_of_pos (by positivity)
  have h2 : |r ^ n| = r ^ n := abs_of_pos (by positivity)
  rw [h1, h2]
  calc _ = r ^ (1 + m) * |K| * r ^ n * (|r ^ exponent m n| * |K ^ n|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hn (by positivity)

/-- The terms of the analytic series. -/
theorem term_eq (q : ℂ) (m : ℤ) (n : ℕ) : FigureEightDescendant.term q m n =
    q ^ exponent m n * ((-1) ^ n * (∏ i ∈ Finset.range n, (1 - q ^ (i + 1)))⁻¹ ^ 2) := by
  rw [FigureEightDescendant.term, exponent, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm n,
    inv_pow]
  ring

theorem convergesAt_weight (hq : ‖q‖ < 1) (n : ℕ) : ConvergesAt q ((-1) ^ n * (pochhammer n)⁻¹ ^ 2)
    ((-1) ^ n * (∏ i ∈ Finset.range n, (1 - q ^ (i + 1)))⁻¹ ^ 2) (((1 - ‖q‖)⁻¹ ^ 2) ^ n) := by
  have := (convergesAt_C q ((-1) ^ n)).mul
    ((convergesAt_pochhammer_inv hq n).mul (convergesAt_pochhammer_inv hq n))
  rwa [map_pow, map_neg, map_one, norm_pow, norm_neg, norm_one, one_pow, one_mul, ← sq, ← sq, ← sq,
    ← pow_mul, mul_comm n, pow_mul] at this

/-- The Laurent series `G⁰` converges to the function `G⁰`. -/
theorem hasSum_seriesZero (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (m : ℤ) :
    HasSum (fun k : ℤ => (seriesZero m).coeff k * q ^ k) (FigureEightDescendant.gZero q m) := by
  have := hasSum_hsum_shiftedFamily hq0 (tendsto_exponent m) (convergesAt_weight hq)
    (summable_pow_exponent (norm_pos_iff.2 hq0) hq _ m)
  simpa only [← term_eq] using! this

/-- The Laurent series `G¹` converges to the function `G¹`. -/
theorem hasSum_seriesOne (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (m : ℤ) :
    HasSum (fun k : ℤ => (seriesOne m).coeff k * q ^ k) (FigureEightDescendant.gOne q m) := by
  obtain ⟨B, hB⟩ := exists_convergesAt_derivativeFactor hq
  have h (n : ℕ) := (convergesAt_weight hq n).mul ((convergesAt_C q (2 * m)).add (hB n))
  have hs : Summable fun n : ℕ => ‖q‖ ^ exponent m n * (((1 - ‖q‖)⁻¹ ^ 2) ^ n *
      (‖(2 * m : ℂ)‖ + (B + 4 * (1 - ‖q‖)⁻¹ * n))) := by
    have hL : 0 ≤ (1 - ‖q‖)⁻¹ := inv_nonneg.2 (sub_nonneg.2 hq.le)
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (h n).nonneg) (fun n => ?_)
      ((summable_pow_exponent (norm_pos_iff.2 hq0) hq ((1 - ‖q‖)⁻¹ ^ 2 * 2) m).mul_left
        (‖(2 * m : ℂ)‖ + (|B| + 4 * (1 - ‖q‖)⁻¹)))
    have h2 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
    have h3 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
    calc _ = ‖q‖ ^ exponent m n * ((1 - ‖q‖)⁻¹ ^ 2) ^ n *
          (‖(2 * m : ℂ)‖ * 1 + (B * 1 + 4 * (1 - ‖q‖)⁻¹ * n)) := by ring
      _ ≤ ‖q‖ ^ exponent m n * ((1 - ‖q‖)⁻¹ ^ 2) ^ n *
          (‖(2 * m : ℂ)‖ * 2 ^ n + (|B| * 2 ^ n + 4 * (1 - ‖q‖)⁻¹ * 2 ^ n)) := by
        gcongr
        exact le_abs_self B
      _ = _ := by
        rw [mul_pow]
        ring
  have := hasSum_hsum_shiftedFamily hq0 (tendsto_exponent m) h hs
  have e (n : ℕ) : q ^ exponent m n * ((-1) ^ n *
      (∏ i ∈ Finset.range n, (1 - q ^ (i + 1)))⁻¹ ^ 2 *
        (2 * m + FigureEightDescendant.bracket q n)) =
      FigureEightDescendant.term q m n * (2 * m + FigureEightDescendant.bracket q n) := by
    rw [term_eq]
    ring
  simp only [e, map_mul, map_ofNat, map_intCast] at this
  exact this

end FurtherTheorems.StateIntegral.FigureEight

end
