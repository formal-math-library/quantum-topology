/-
The first two coefficients of the q-series of the knot 5₂ at the exponent 0.
-/
import Canon.Lemmas.FurtherTheory.KnotResurgence.FiveTwoMatrix
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Expansions of `H⁺ j` and `H⁻ j` at the exponent `0`

Modulo `q²` the series `H⁺ j` are `1`, `1 - 3q`, `5/6 - 5q` and the series `H⁻ j` are `1 - q`,
`1/2 - 9/2 q`, `1/6 - 37/6 q`.  The summands with `n ≥ 2` are `O(q²)`, and the Lambert sums enter
through `E_l⁽ⁿ⁾(q) = q^(n+1) + O(q^(n+2))`.

## Main results

* `FurtherTheory.FiveTwoExpansion.isBigO_hPlus`, `FurtherTheory.FiveTwoExpansion.isBigO_hMinus`.
-/

noncomputable section

open Complex Filter Asymptotics StateIntegralDescendant

open scoped Topology

namespace FurtherTheory.FiveTwoExpansion

/-- The polynomials in `n` and the Lambert sums that the three series insert, with the constants
`(a, b, c, d)` of either sign. -/
def insertion (a b c d : ℂ) (q : ℂ) (n : ℕ) (j : Fin 3) : ℂ :=
  let p := a + b * n - 3 * lambertOne q n
  ![1, p, p ^ 2 - c - 3 * lambertTwo q n + d * lambertTwo q 0] j

variable {q : ℂ}

/-- Within the radius `1 / 100` a power of the nome is at most `1 / 100` in absolute value. -/
theorem norm_pow_succ_le (hq : ‖q‖ ≤ 1 / 100) (i : ℕ) : ‖q ^ (i + 1)‖ ≤ 1 / 100 := by
  rw [norm_pow]
  exact (pow_le_of_le_one (norm_nonneg q) (by linarith) i.succ_ne_zero).trans hq

/-- The factors of the Pochhammer symbols stay away from zero. -/
theorem half_le_norm_one_sub (hq : ‖q‖ ≤ 1 / 100) (i : ℕ) : 1 / 2 ≤ ‖1 - q ^ (i + 1)‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (q ^ (i + 1))
  have h' := norm_pow_succ_le hq i
  rw [norm_one] at h
  linarith

/-- The summands of a Lambert sum decrease geometrically. -/
theorem norm_lambert_summand_le (hq : ‖q‖ ≤ 1 / 100) (n i l : ℕ) :
    ‖q ^ (n + 1 + i) / (1 - q ^ (n + 1 + i)) ^ l‖ ≤ ‖q‖ ^ (n + 1) * 2 ^ l * (1 / 2) ^ i := by
  have h : 1 / 2 ≤ ‖1 - q ^ (n + 1 + i)‖ := by
    rw [show n + 1 + i = n + i + 1 by ring]; exact half_le_norm_one_sub hq _
  rw [norm_div, norm_pow, norm_pow, div_le_iff₀ (by positivity), pow_add]
  calc ‖q‖ ^ (n + 1) * ‖q‖ ^ i ≤ ‖q‖ ^ (n + 1) * (1 / 2) ^ i := by
        have hq2 : ‖q‖ ≤ 1 / 2 := by linarith
        gcongr
    _ = ‖q‖ ^ (n + 1) * 2 ^ l * (1 / 2) ^ i * (1 / 2) ^ l := by
        rw [div_pow 1 2 l, one_pow]; field_simp
    _ ≤ _ := by gcongr

/-- A Lambert sum is `O(q^(n+1))`, uniformly in `n`. -/
theorem norm_lambert_le (hq : ‖q‖ ≤ 1 / 100) (n l : ℕ) :
    ‖∑' i : ℕ, q ^ (n + 1 + i) / (1 - q ^ (n + 1 + i)) ^ l‖ ≤ ‖q‖ ^ (n + 1) * 2 ^ l * 2 :=
  tsum_of_norm_bounded (hasSum_geometric_two.mul_left _) fun i => norm_lambert_summand_le hq n i l

/-- The bound for `E₁⁽ⁿ⁾`. -/
theorem norm_lambertOne_le (hq : ‖q‖ ≤ 1 / 100) (n : ℕ) :
    ‖lambertOne q n‖ ≤ 4 * ‖q‖ ^ (n + 1) := by
  have h := norm_lambert_le hq n 1
  simp only [pow_one] at h
  exact h.trans_eq (by ring)

/-- The bound for `E₂⁽ⁿ⁾`. -/
theorem norm_lambertTwo_le (hq : ‖q‖ ≤ 1 / 100) (n : ℕ) :
    ‖lambertTwo q n‖ ≤ 8 * ‖q‖ ^ (n + 1) :=
  (norm_lambert_le hq n 2).trans_eq (by ring)

/-- Taking off the first summand of `E_l⁽⁰⁾`. -/
theorem lambert_split (hq : ‖q‖ ≤ 1 / 100) (l : ℕ) :
    ∑' i : ℕ, q ^ (0 + 1 + i) / (1 - q ^ (0 + 1 + i)) ^ l =
      q / (1 - q) ^ l + ∑' i : ℕ, q ^ (1 + 1 + i) / (1 - q ^ (1 + 1 + i)) ^ l := by
  have hs : Summable fun i : ℕ => q ^ (0 + 1 + i) / (1 - q ^ (0 + 1 + i)) ^ l :=
    Summable.of_norm_bounded (summable_geometric_two.mul_left _)
      fun i => norm_lambert_summand_le hq 0 i l
  rw [hs.tsum_eq_zero_add]
  simp [add_comm, add_left_comm]

/-- Near `0` in the punctured plane. -/
theorem eventually_small : ∀ᶠ q : ℂ in 𝓝[≠] 0, q ≠ 0 ∧ ‖q‖ ≤ 1 / 100 :=
  (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds
    (Metric.closedBall_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 100 by norm_num)))).mono
      fun q h => ⟨h.1, by simpa using h.2⟩

/-- The function is `O(q²)` at the nome `0`. -/
abbrev IsOrderTwo (f : ℂ → ℂ) : Prop := f =O[𝓝[≠] (0 : ℂ)] fun q : ℂ => q ^ 2

/-- A product of `q²` with a function continuous at `0` is `O(q²)`. -/
theorem isBigO_sq_mul {g : ℂ → ℂ} (hg : ContinuousAt g 0) : IsOrderTwo fun q => q ^ 2 * g q := by
  simpa using (isBigO_refl (fun q : ℂ => q ^ 2) (𝓝[≠] 0)).mul
    ((hg.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℂ)

/-- `E_l⁽¹⁾` is `O(q²)`. -/
theorem isBigO_lambert_one_index :
    IsOrderTwo (fun q => lambertOne q 1) ∧ IsOrderTwo (fun q => lambertTwo q 1) := by
  refine ⟨IsBigO.of_bound 4 ?_, IsBigO.of_bound 8 ?_⟩ <;>
    filter_upwards [eventually_small] with q ⟨_, hq⟩ <;> rw [norm_pow]
  exacts [norm_lambertOne_le hq 1, norm_lambertTwo_le hq 1]

/-- `E_l⁽⁰⁾ = q + O(q²)`. -/
theorem isBigO_lambert_zero_index :
    IsOrderTwo (fun q => lambertOne q 0 - q) ∧ IsOrderTwo (fun q => lambertTwo q 0 - q) := by
  have hc : ∀ l : ℕ, ContinuousAt (fun q : ℂ => ((1 : ℂ) - q) ^ l) 0 := fun l => by fun_prop
  refine ⟨?_, ?_⟩
  · refine ((isBigO_sq_mul (g := fun q => ((1 : ℂ) - q)⁻¹)
      (ContinuousAt.inv₀ (by fun_prop) (by simp))).add isBigO_lambert_one_index.1).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_small] with q ⟨_, hq⟩
    have h := lambert_split hq 1
    simp only [pow_one] at h
    have hd : (1 : ℂ) - q ≠ 0 := norm_pos_iff.1
      (by have := half_le_norm_one_sub hq 0; simp at this; linarith)
    rw [lambertOne, lambertOne, h]
    field_simp
    ring
  · refine ((isBigO_sq_mul (g := fun q => (2 - q) * (((1 : ℂ) - q) ^ 2)⁻¹) (by
      exact ContinuousAt.mul (by fun_prop) ((hc 2).inv₀ (by simp)))).add
        isBigO_lambert_one_index.2).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_small] with q ⟨_, hq⟩
    have hd : (1 : ℂ) - q ≠ 0 := norm_pos_iff.1
      (by have := half_le_norm_one_sub hq 0; simp at this; linarith)
    rw [lambertTwo, lambertTwo, lambert_split hq 2]
    field_simp
    ring

/-- The Pochhammer symbols are bounded below. -/
theorem half_pow_le_norm_prod (hq : ‖q‖ ≤ 1 / 100) (n : ℕ) :
    (1 / 2 : ℝ) ^ n ≤ ‖∏ i ∈ Finset.range n, (1 - q ^ (i + 1))‖ := by
  rw [norm_prod]
  exact le_of_eq_of_le (by simp) (Finset.prod_le_prod (f := fun _ => (1 / 2 : ℝ))
    (fun _ _ => by norm_num) fun i _ => half_le_norm_one_sub hq i)

/-- The insertions grow polynomially in `n`. -/
theorem norm_insertion_le (hq : ‖q‖ ≤ 1 / 100) {a b c d : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 2)
    (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 4) (n : ℕ) (j : Fin 3) :
    ‖insertion a b c d q n j‖ ≤ (2 * n + 4) ^ 2 := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hpow : ∀ m : ℕ, ‖q‖ ^ (m + 1) ≤ 1 / 100 := fun m => by
    rw [← norm_pow]; exact norm_pow_succ_le hq m
  have e1 : ‖lambertOne q n‖ ≤ 1 / 25 := (norm_lambertOne_le hq n).trans (by linarith [hpow n])
  have e2 : ∀ m, ‖lambertTwo q m‖ ≤ 2 / 25 := fun m =>
    (norm_lambertTwo_le hq m).trans (by linarith [hpow m])
  set p := a + b * n - 3 * lambertOne q n with hp
  have hpn : ‖p‖ ≤ 2 * n + 2 := by
    refine ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_natCast, show ‖(3 : ℂ)‖ = 3 by norm_num]
    nlinarith [mul_le_mul_of_nonneg_right hb hn]
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  · simp only [insertion, Matrix.cons_val_zero, norm_one]; nlinarith
  · simp only [insertion, Matrix.cons_val, ← hp]; nlinarith
  · simp only [insertion, Matrix.cons_val, ← hp]
    refine ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)).trans ?_
    rw [norm_pow, norm_mul, norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num]
    have := pow_le_pow_left₀ (norm_nonneg p) hpn 2
    nlinarith [e2 n, mul_le_mul hd (e2 0) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)]

/-- A majorant, summable in `n`, for the summands from `n = 2` on. -/
theorem exists_tail_majorant :
    ∃ (u : ℕ → ℝ) (C : ℝ), HasSum u C ∧ ∀ (q : ℂ), q ≠ 0 → ‖q‖ ≤ 1 / 100 →
      ∀ (n e : ℕ) (a b c d : ℂ) (j : Fin 3), n + 3 ≤ e → ‖a‖ ≤ 1 → ‖b‖ ≤ 2 → ‖c‖ ≤ 1 → ‖d‖ ≤ 4 →
        ‖q ^ e / (∏ i ∈ Finset.range (n + 2), (1 - q ^ (i + 1))) ^ 3 *
          insertion a b c d q (n + 2) j‖ ≤ u n * ‖q ^ 2‖ := by
  refine ⟨fun n => 41 * (8 / 25 : ℝ) ^ n, _, (hasSum_geometric_of_lt_one (by norm_num)
    (by norm_num)).mul_left 41, fun q _ hq n e a b c d j he ha hb hc hd => ?_⟩
  have hlin : (2 * ((n + 2 : ℕ) : ℝ) + 4) ≤ 8 * (2 : ℝ) ^ n := by
    have h : (n : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
    push_cast
    linarith [n.cast_nonneg (α := ℝ)]
  have hi : ‖insertion a b c d q (n + 2) j‖ ≤ 64 * (4 : ℝ) ^ n :=
    (norm_insertion_le hq ha hb hc hd _ j).trans
      ((pow_le_pow_left₀ (by positivity) hlin 2).trans_eq (by
        rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num))
  have hp : ‖q ^ e‖ ≤ ‖q ^ 2‖ * (1 / 100) ^ (n + 1) := by
    rw [norm_pow, norm_pow]
    calc ‖q‖ ^ e ≤ ‖q‖ ^ (2 + (n + 1)) :=
          pow_le_pow_of_le_one (norm_nonneg q) (by linarith) (by omega)
      _ ≤ _ := by rw [pow_add]; gcongr
  have hP : (1 / 2 : ℝ) ^ ((n + 2) * 3) ≤
      ‖(∏ i ∈ Finset.range (n + 2), (1 - q ^ (i + 1))) ^ 3‖ := by
    rw [norm_pow, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (half_pow_le_norm_prod hq _) 3
  rw [norm_mul, norm_div]
  refine (mul_le_mul (div_le_div₀ (by positivity) hp (by positivity) hP) hi (norm_nonneg _)
    (by positivity)).trans ?_
  have e8 : (8 / 25 : ℝ) ^ n = (1 / 100) ^ n * ((1 / 2) ^ (n * 3))⁻¹ * 4 ^ n := by
    rw [pow_mul', ← inv_pow, ← mul_pow, ← mul_pow]; norm_num
  simp only [e8]
  rw [show (n + 2) * 3 = n * 3 + 6 by ring, pow_add _ (n * 3) 6, pow_succ]
  field_simp
  rw [pow_succ (1 / 100 : ℝ) n]
  nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 100 by norm_num) n]

/-- The summand of `H⁺ j` at the exponent `0`. -/
def plusSummand (j : Fin 3) (q : ℂ) (n : ℕ) : ℂ :=
  q ^ (n * (n + 1)) / (∏ i ∈ Finset.range n, (1 - q ^ (i + 1))) ^ 3 *
    insertion 1 2 (1 / 6) 4 q n j

/-- The summand of `H⁻ j` at the exponent `0`. -/
def minusSummand (j : Fin 3) (q : ℂ) (n : ℕ) : ℂ :=
  (-1) ^ n * (q ^ (n * (n + 1) / 2) / (∏ i ∈ Finset.range n, (1 - q ^ (i + 1))) ^ 3 *
    insertion (1 / 2) 1 (1 / 12) 2 q n j)

/-- `H⁺ j` at `0` is the sum of its summands. -/
theorem hPlus_zero_eq (j : Fin 3) (q : ℂ) :
    FiveTwoMatrix.hPlus j q 0 = ∑' n, plusSummand j q n := by
  rw [FiveTwoMatrix.hPlus]
  refine tsum_congr fun n => ?_
  have e : (n : ℤ) * (n + 1) + 0 * n = ((n * (n + 1) : ℕ) : ℤ) := by push_cast; ring
  rw [plusSummand, FiveTwoDescendant.term, e, zpow_natCast]
  simp [insertion]

/-- `H⁻ j` at `0` is the sum of its summands. -/
theorem hMinus_zero_eq (j : Fin 3) (q : ℂ) :
    FiveTwoMatrix.hMinus j q 0 = ∑' n, minusSummand j q n := by
  rw [FiveTwoMatrix.hMinus]
  refine tsum_congr fun n => ?_
  have e : (n : ℤ) * (n + 1) / 2 + 0 * n = ((n * (n + 1) / 2 : ℕ) : ℤ) := by push_cast; ring_nf
  rw [minusSummand, FiveTwoMatrix.minusTerm, e, zpow_natCast]
  simp [insertion, mul_div_assoc, mul_assoc]

/-- The summands from `n = 2` on are `O(q²)`, and the series converge. -/
theorem isBigO_tsum_sub {f : ℂ → ℕ → ℂ} {u : ℕ → ℝ} {C : ℝ} (hu : HasSum u C)
    (hf : ∀ q : ℂ, q ≠ 0 → ‖q‖ ≤ 1 / 100 → ∀ n, ‖f q (n + 2)‖ ≤ u n * ‖q ^ 2‖) :
    IsOrderTwo fun q => (∑' n, f q n) - (f q 0 + f q 1) := by
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_small] with q ⟨hq0, hq⟩
  have h2 := hu.mul_right ‖q ^ 2‖
  have hs : Summable (f q) :=
    (summable_nat_add_iff 2).1 (Summable.of_norm_bounded h2.summable (hf q hq0 hq))
  rw [← hs.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one,
    add_sub_cancel_left]
  exact tsum_of_norm_bounded h2 (hf q hq0 hq)

/-- Multiplying by a function continuous at `0` keeps `O(q²)`. -/
theorem isBigO_mul_continuous {f g : ℂ → ℂ} (hf : IsOrderTwo f) (hg : g =O[𝓝[≠] (0 : ℂ)] (fun _ => (1 : ℂ))) :
    IsOrderTwo fun q => f q * g q := by
  simpa using hf.mul hg

/-- The insertion at `n = 0`, modulo `q²`. -/
theorem isBigO_insertion_zero (a b c d : ℂ) (j : Fin 3) :
    IsOrderTwo fun q => insertion a b c d q 0 j -
      (![1, a, a ^ 2 - c] j + ![0, -3, -6 * a - 3 + d] j * q) := by
  obtain ⟨h1, h2⟩ := isBigO_lambert_zero_index
  have hone : (fun q : ℂ => a + a - 3 * (lambertOne q 0 - q) - 6 * q) =O[𝓝[≠] (0 : ℂ)]
      (fun _ => (1 : ℂ)) := by
    have hl : (fun q : ℂ => lambertOne q 0 - q) =O[𝓝[≠] (0 : ℂ)] (fun _ => (1 : ℂ)) := by
      refine h1.trans ?_
      exact ((by fun_prop : ContinuousAt (fun q : ℂ => q ^ 2) 0).tendsto.mono_left
        nhdsWithin_le_nhds).isBigO_one ℂ
    exact ((isBigO_const_one ℂ (a + a) _).sub (hl.const_mul_left 3)).sub
      (((continuous_id.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds).isBigO_one ℂ
        |>.const_mul_left 6)
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  · simpa [insertion] using isBigO_zero (fun q : ℂ => q ^ 2) (𝓝[≠] (0 : ℂ))
  · refine (h1.const_mul_left (-3)).congr_left fun q => ?_
    simp [insertion]; ring
  · refine ((((isBigO_mul_continuous h1 hone).const_mul_left (-3)).add
      (h2.const_mul_left (d - 3))).add (isBigO_sq_mul (g := fun _ => (9 : ℂ))
        continuousAt_const)).congr_left fun q => ?_
    simp [insertion]; ring

/-- Modulo `q²` the series `H⁺ j` at `0` are `1`, `1 - 3q`, `5/6 - 5q`. -/
theorem isBigO_hPlus (j : Fin 3) :
    IsOrderTwo fun q => FiveTwoMatrix.hPlus j q 0 - (![1, 1, 5 / 6] j + ![0, -3, -5] j * q) := by
  obtain ⟨u, C, hu, hle⟩ := exists_tail_majorant
  have ht : IsOrderTwo fun q => (∑' n, plusSummand j q n) - (plusSummand j q 0 + plusSummand j q 1) :=
    isBigO_tsum_sub hu fun q hq0 hq n => hle q hq0 hq n _ 1 2 (1 / 6) 4 j (by nlinarith)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hone : IsOrderTwo fun q => plusSummand j q 1 := by
    refine IsBigO.of_bound (8 * 36) ?_
    filter_upwards [eventually_small] with q ⟨_, hq⟩
    have h := norm_insertion_le hq (a := 1) (b := 2) (c := 1 / 6) (d := 4) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) 1 j
    have hP : (1 / 8 : ℝ) ≤ ‖(∏ i ∈ Finset.range 1, (1 - q ^ (i + 1))) ^ 3‖ := by
      rw [norm_pow]
      calc (1 / 8 : ℝ) = ((1 / 2) ^ 1) ^ 3 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) (half_pow_le_norm_prod hq 1) 3
    rw [plusSummand, norm_mul, norm_div]
    refine (mul_le_mul (div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hP) h (norm_nonneg _)
      (by positivity)).trans_eq ?_
    norm_num
    ring
  refine ((ht.add hone).add (isBigO_insertion_zero 1 2 (1 / 6) 4 j)).congr_left fun q => ?_
  rw [hPlus_zero_eq]
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  all_goals simp [plusSummand]; ring

/-- The insertion of `H⁻` at `n = 1` is its constant modulo `O(q)`. -/
theorem isBigO_minus_one (j : Fin 3) :
    IsOrderTwo fun q => minusSummand j q 1 + q * ![1, 3 / 2, 13 / 6] j := by
  obtain ⟨h1, h2⟩ := isBigO_lambert_one_index
  obtain ⟨-, h0⟩ := isBigO_lambert_zero_index
  have hc : ContinuousAt (fun q : ℂ => ((1 : ℂ) - q) ^ 3) 0 := by fun_prop
  have hinv : (fun q : ℂ => q / (1 - q) ^ 3) =O[𝓝[≠] (0 : ℂ)] (fun _ => (1 : ℂ)) :=
    ((continuousAt_id.div hc (by simp)).tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℂ
  have hlead : ∀ v : ℂ, IsOrderTwo fun q => v * (q - q / (1 - q) ^ 3) := fun v => by
    refine ((isBigO_sq_mul (g := fun q => -(q ^ 2 - 3 * q + 3) / (1 - q) ^ 3)
      (ContinuousAt.div (by fun_prop) hc (by simp))).const_mul_left v).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_small] with q ⟨_, hq⟩
    have hd : (1 : ℂ) - q ≠ 0 := norm_pos_iff.1
      (by have := half_le_norm_one_sub hq 0; simp at this; linarith)
    field_simp
    ring
  have hl1 : (fun q : ℂ => 3 * lambertOne q 1 - 3) =O[𝓝[≠] (0 : ℂ)] (fun _ => (1 : ℂ)) := by
    refine ((h1.trans ?_).const_mul_left 3).sub (isBigO_const_one ℂ (3 : ℂ) _)
    exact ((by fun_prop : ContinuousAt (fun q : ℂ => q ^ 2) 0).tendsto.mono_left
      nhdsWithin_le_nhds).isBigO_one ℂ
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  · refine (hlead 1).congr_left fun q => ?_
    simp [minusSummand, insertion]; ring
  · refine ((hlead (3 / 2)).add ((isBigO_mul_continuous h1 hinv).const_mul_left 3)).congr_left
      fun q => ?_
    simp [minusSummand, insertion]; ring
  · have hA : IsOrderTwo fun q => (3 * lambertOne q 1 * (3 * lambertOne q 1 - 3) - 3 * lambertTwo q 1 +
        2 * (lambertTwo q 0 - q)) * (q / (1 - q) ^ 3) :=
      isBigO_mul_continuous ((((isBigO_mul_continuous h1 hl1).const_mul_left 3).congr_left
        fun q => (mul_assoc _ _ _).symm).sub (h2.const_mul_left 3) |>.add (h0.const_mul_left 2)) hinv
    have hB : IsOrderTwo fun q => 2 * q * (q / (1 - q) ^ 3) :=
      ((isBigO_sq_mul (g := fun q => (((1 : ℂ) - q) ^ 3)⁻¹) (hc.inv₀ (by simp))).const_mul_left
        2).congr_left fun q => by ring
    refine ((hlead (13 / 6)).sub (hA.add hB)).congr_left fun q => ?_
    simp [minusSummand, insertion]; ring

/-- Modulo `q²` the series `H⁻ j` at `0` are `1 - q`, `1/2 - 9/2 q`, `1/6 - 37/6 q`. -/
theorem isBigO_hMinus (j : Fin 3) :
    IsOrderTwo fun q => FiveTwoMatrix.hMinus j q 0 -
      (![1, 1 / 2, 1 / 6] j + ![-1, -9 / 2, -37 / 6] j * q) := by
  obtain ⟨u, C, hu, hle⟩ := exists_tail_majorant
  have ht : IsOrderTwo fun q => (∑' n, minusSummand j q n) - (minusSummand j q 0 + minusSummand j q 1) :=
    isBigO_tsum_sub hu fun q hq0 hq n => by
      rw [minusSummand, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      refine hle q hq0 hq n _ (1 / 2) 1 (1 / 12) 2 j ((Nat.le_div_iff_mul_le two_pos).2 ?_)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      nlinarith
  refine ((ht.add (isBigO_insertion_zero (1 / 2) 1 (1 / 12) 2 j)).add
    (isBigO_minus_one j)).congr_left fun q => ?_
  rw [hMinus_zero_eq]
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  all_goals simp [minusSummand]; ring

end FurtherTheory.FiveTwoExpansion

end
