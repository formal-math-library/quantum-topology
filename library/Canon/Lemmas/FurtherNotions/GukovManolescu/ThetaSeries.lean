import Canon.Lemmas.GukovManolescu.FiniteSeries
import Canon.Lemmas.FurtherNotions.GukovManolescu.HalfPowers
import Canon.Lemmas.FurtherNotions.GukovManolescu.ThetaExpansion
import Mathlib.Algebra.Polynomial.Roots

/-!
# Theta series at `q = 1`

The theta series `∑ q^{a n² + b n + c}`, `n ∈ ℤ`, as a series in powers of `q`, has at
`q = e^{-s²}` an expansion in odd powers of `s` only, and none in powers of `h = -s²`.  Such series
occur in the two-variable series of the sum of two positive trefoils, at `x^{1/2}` and `x^{3/2}`.

## Main definitions

* `FurtherNotions.GukovManolescu.thetaSeries`

## Main results

* `FurtherNotions.GukovManolescu.evalExp_thetaSeries_isBigO`
* `FurtherNotions.GukovManolescu.not_hasExpExpansion_thetaSeries`
* `FurtherNotions.GukovManolescu.exists_isBigO_trefoilSum_one`
* `FurtherNotions.GukovManolescu.exists_isBigO_trefoilSum_three`
-/

open Filter Asymptotics GukovManolescu HurwitzZeta
open scoped Topology

noncomputable section

namespace FurtherNotions.GukovManolescu

/-- The exponents of a theta series are bounded below. -/
theorem le_quadratic {a : ℤ} (ha : 0 < a) (b c n : ℤ) : c - b ^ 2 ≤ a * n ^ 2 + b * n + c := by
  nlinarith [sq_nonneg (2 * n + b), sq_nonneg b, sq_nonneg n, mul_nonneg (Int.le_sub_one_of_lt ha)
    (sq_nonneg n)]

/-- Every exponent of a theta series comes from finitely many integers. -/
theorem finite_quadratic {a : ℤ} (ha : 0 < a) (b c m : ℤ) :
    Finite {n : ℤ // a * n ^ 2 + b * n + c = m} := by
  let p : Polynomial ℤ := Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
    Polynomial.C (c - m)
  have hp : p ≠ 0 := fun h => ha.ne' (by
    simpa only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero, if_true, mul_one, reduceCtorEq,
      OfNat.one_ne_ofNat, OfNat.ofNat_ne_zero, if_false, mul_zero, add_zero] using
      congrArg (Polynomial.coeff · 2) h)
  refine ((Polynomial.finite_setOfPred_isRoot hp).subset fun n (hn : _ = m) => ?_).to_subtype
  simp [p, ← hn]

/-- The theta series `∑ q^{a n² + b n + c}`, `n` over the integers, for `a > 0`. -/
def thetaSeries {a : ℤ} (ha : 0 < a) (b c : ℤ) : HahnSeries ℚ ℚ :=
  HahnSeries.embDomain (OrderEmbedding.ofStrictMono _ Int.cast_strictMono)
    (HahnSeries.ofSuppBddBelow (fun m : ℤ => (Nat.card {n : ℤ // a * n ^ 2 + b * n + c = m} : ℚ))
      ⟨c - b ^ 2, fun m hm => by
        by_contra hlt
        refine hm ?_
        have : IsEmpty {n : ℤ // a * n ^ 2 + b * n + c = m} :=
          ⟨fun n => hlt (n.2 ▸ le_quadratic ha b c n)⟩
        simp⟩)

/-- The coefficients of a theta series at the integers. -/
theorem coeff_thetaSeries {a : ℤ} (ha : 0 < a) (b c m : ℤ) :
    (thetaSeries ha b c).coeff m = Nat.card {n : ℤ // a * n ^ 2 + b * n + c = m} := by
  rw [thetaSeries]
  exact (HahnSeries.embDomain_coeff (f := OrderEmbedding.ofStrictMono _ Int.cast_strictMono)
    (a := m)).trans (congrFun HahnSeries.coeff_ofSuppBddBelow m)

/-- The sum of a theta series at `q = e^{-t}`. -/
theorem hasSum_thetaSeries {a : ℤ} (ha : 0 < a) (b c : ℤ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun e : ℚ => ((thetaSeries ha b c).coeff e : ℝ) * Real.exp ((e : ℝ) * -t))
      (Real.exp (-(c - b ^ 2 / (4 * a)) * t) *
        evenKernel ((b : ℝ) / (2 * a) : ℝ) (a * t / Real.pi)) := by
  set g : ℤ → ℤ := fun n => a * n ^ 2 + b * n + c with hg
  have h1 := (Equiv.sigmaFiberEquiv g).hasSum_iff.2 (hasSum_theta (Int.cast_pos.2 ha) b c ht)
  have h2 := h1.sigma (g := fun m : ℤ => (Nat.card {n // g n = m} : ℝ) * Real.exp (m * -t))
    fun m => ?_
  · refine (Function.Injective.hasSum_iff (Int.cast_injective (α := ℚ)) fun e he => ?_).1
      (h2.congr_fun fun m => ?_)
    · rw [thetaSeries, HahnSeries.embDomain_of_notMem_range he, Rat.cast_zero, zero_mul]
    · simp [coeff_thetaSeries, hg]
  · have := finite_quadratic ha b c m
    have := Fintype.ofFinite {n // g n = m}
    have h3 : ∀ n : {n // g n = m}, Real.exp (-(a * (n : ℤ) ^ 2 + b * (n : ℤ) + c : ℝ) * t) =
        Real.exp (m * -t) := fun n => by
      have h4 : (a * (n : ℤ) ^ 2 + b * (n : ℤ) + c : ℝ) = m := by exact_mod_cast n.2
      rw [h4, neg_mul_comm]
    convert hasSum_fintype fun n : {n // g n = m} => Real.exp (m * -t) using 1
    · exact funext h3
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]

/-- **The expansion of a theta series at `q = e^{-s²}`** has odd powers of `s` only: its even part
is `0`. -/
theorem evalExp_thetaSeries_isBigO {a : ℤ} (ha : 0 < a) (b c : ℤ) (n : ℕ) :
    (fun s : ℝ => evalExp (thetaSeries ha b c) (-s ^ 2) -
      ∑ j ∈ Finset.range n, (0 : ℕ → ℝ) j * (-s ^ 2) ^ j -
        ∑ j ∈ Finset.range (n + 1), √(Real.pi / a) * (-(c - b ^ 2 / (4 * a))) ^ j / j.factorial *
          s ^ (2 * (j - (1 : ℕ) : ℤ) + 1)) =O[𝓝[>] 0] fun s => s ^ (2 * n) := by
  set κ : ℝ := c - b ^ 2 / (4 * a) with hκ
  have ha' : (0 : ℝ) < a := Int.cast_pos.2 ha
  have h1 := (tsum_theta_sub_isBigO ha' b c n).comp_tendsto tendsto_neg_sq
  have h2 := (Real.exp_sub_sum_range_isBigO_pow (n + 1)).comp_tendsto
    (show Tendsto (fun s : ℝ => κ * -s ^ 2) (𝓝[>] 0) (𝓝 0) from
      (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds)
  have h3 := h2.mul (isBigO_refl (fun s : ℝ => √(Real.pi / a) * s⁻¹) (𝓝[>] 0))
  have h4 : (fun s : ℝ => (-s ^ 2) ^ n) =O[𝓝[>] 0] fun s => s ^ (2 * n) :=
    .of_bound 1 (.of_forall fun s => by simp [pow_mul])
  have h5 : (fun s : ℝ => (κ * -s ^ 2) ^ (n + 1) * (√(Real.pi / a) * s⁻¹)) =O[𝓝[>] 0]
      fun s => s ^ (2 * n) := by
    have h6 : Tendsto (fun s : ℝ => (κ * -1) ^ (n + 1) * √(Real.pi / a) * s) (𝓝[>] 0) (𝓝 0) :=
      (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
    refine ((h6.isBigO_one ℝ).mul (isBigO_refl (fun s : ℝ => s ^ (2 * n)) _)).congr' ?_
      (.of_eq (funext fun s => one_mul _))
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [show κ * -s ^ 2 = κ * -1 * s ^ 2 by ring, mul_pow _ (s ^ 2), ← pow_mul, mul_add, pow_add]
    field_simp
    ring
  refine ((h1.trans h4).add (h3.trans h5)).congr' ?_ .rfl
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  have h6 : evalExp (thetaSeries ha b c) (-s ^ 2) =
      ∑' n : ℤ, Real.exp ((a * n ^ 2 + b * n + c) * -s ^ 2) := by
    rw [evalExp_eq_tsum_exp, (hasSum_thetaSeries ha b c (pow_pos hs 2)).tsum_eq,
      ← (hasSum_theta ha' b c (pow_pos hs 2)).tsum_eq]
    simp only [neg_mul_comm]
  have h7 : √(Real.pi / (a * - -s ^ 2)) = √(Real.pi / a) * s⁻¹ := by
    rw [neg_neg, ← div_div, Real.sqrt_div' _ (sq_nonneg s), Real.sqrt_sq hs.le, div_eq_mul_inv]
  have h8 : ∀ j : ℕ, s ^ (2 * (j - (1 : ℕ) : ℤ) + 1) = s⁻¹ * (s ^ 2) ^ j := fun j => by
    rw [← pow_mul, ← zpow_natCast, ← zpow_neg_one, ← zpow_add₀ hs.ne']
    congr 1
    push_cast
    ring
  simp only [Function.comp_apply, h6, h7, h8, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    sub_zero]
  rw [sub_mul _ _ (√(Real.pi / a) * s⁻¹), mul_comm (√(Real.pi / a) * s⁻¹), sub_add_sub_cancel,
    Finset.sum_mul]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [show κ * -s ^ 2 = -κ * s ^ 2 by ring, mul_pow]
  ring

/-- The value of a multiple of a series. -/
theorem evalExp_smul (r : ℚ) (φ : HahnSeries ℚ ℚ) (h : ℝ) :
    evalExp (r • φ) h = r * evalExp φ h := by
  rw [evalExp_eq_tsum_exp, evalExp_eq_tsum_exp, ← tsum_mul_left]
  exact tsum_congr fun e => by rw [HahnSeries.coeff_smul, smul_eq_mul, Rat.cast_mul, mul_assoc]

/-- **A theta series has no expansion in powers of `h`**: at `q = e^{-s²}` it grows like `1 / s`. -/
theorem not_hasExpExpansion_thetaSeries {a : ℤ} (ha : 0 < a) (b c : ℤ) {r : ℚ} (hr : r ≠ 0)
    (α : ℕ → ℝ) : ¬ HasExpExpansion (r • thetaSeries ha b c) α := by
  intro h
  have h1 := (h.2 0).comp_tendsto tendsto_neg_sq
  have h2 := (evalExp_thetaSeries_isBigO ha b c 0).const_mul_left (r : ℝ)
  simp only [Function.comp_def, Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_zero,
    zero_add, Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, div_one,
    mul_one, evalExp_smul] at h1 h2
  have hr' : (r : ℝ) * √(Real.pi / a) ≠ 0 :=
    mul_ne_zero (Rat.cast_ne_zero.2 hr) (Real.sqrt_pos.2 (by positivity)).ne'
  have h3 : (fun s : ℝ => s⁻¹) =O[𝓝[>] 0] fun _ => (1 : ℝ) := by
    refine ((h1.sub h2).const_mul_left ((r : ℝ) * √(Real.pi / a))⁻¹).congr_left fun s => ?_
    rw [← mul_sub, sub_sub_cancel, ← mul_assoc (r : ℝ), inv_mul_cancel_left₀ hr']
    exact zpow_neg_one s
  exact not_isBoundedUnder_of_tendsto_atTop tendsto_inv_nhdsGT_zero
    (((isBigO_one_iff ℝ).1 h3).mono_le (.of_forall fun s => le_abs_self _))

/-- The expansions of two series add up, part by part. -/
theorem isBigO_add {φ φ' : HahnSeries ℚ ℚ} {a a' b b' : ℕ → ℝ} {l : ℕ}
    (hφ : ∀ᶠ h in 𝓝[<] (0 : ℝ), Summable fun e : ℚ => (φ.coeff e : ℝ) * Real.exp ((e : ℝ) * h))
    (hφ' : ∀ᶠ h in 𝓝[<] (0 : ℝ), Summable fun e : ℚ => (φ'.coeff e : ℝ) * Real.exp ((e : ℝ) * h))
    (h : ∀ n : ℕ, (fun s : ℝ => evalExp φ (-s ^ 2) - ∑ j ∈ Finset.range n, a j * (-s ^ 2) ^ j -
      ∑ j ∈ Finset.range (n + l), b j * s ^ (2 * (j - l : ℤ) + 1)) =O[𝓝[>] 0] fun s => s ^ (2 * n))
    (h' : ∀ n : ℕ, (fun s : ℝ => evalExp φ' (-s ^ 2) - ∑ j ∈ Finset.range n, a' j * (-s ^ 2) ^ j -
      ∑ j ∈ Finset.range (n + l), b' j * s ^ (2 * (j - l : ℤ) + 1)) =O[𝓝[>] 0] fun s => s ^ (2 * n))
    (n : ℕ) : (fun s : ℝ => evalExp (φ + φ') (-s ^ 2) -
      ∑ j ∈ Finset.range n, (a + a') j * (-s ^ 2) ^ j -
        ∑ j ∈ Finset.range (n + l), (b + b') j * s ^ (2 * (j - l : ℤ) + 1))
          =O[𝓝[>] 0] fun s => s ^ (2 * n) := by
  refine ((h n).add (h' n)).congr' ?_ .rfl
  filter_upwards [tendsto_neg_sq.eventually hφ, tendsto_neg_sq.eventually hφ'] with s h1 h2
  have h3 : evalExp (φ + φ') (-s ^ 2) = evalExp φ (-s ^ 2) + evalExp φ' (-s ^ 2) := by
    rw [evalExp_eq_tsum_exp, evalExp_eq_tsum_exp, evalExp_eq_tsum_exp, ← h1.tsum_add h2]
    exact tsum_congr fun e => by rw [HahnSeries.coeff_add, Rat.cast_add, add_mul]
  simp only [h3, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

/-- The expansion of a multiple of a theta series, with even part `0`. -/
theorem evalExp_smul_thetaSeries_isBigO {a : ℤ} (ha : 0 < a) (b c : ℤ) (r : ℚ) (n : ℕ) :
    (fun s : ℝ => evalExp (r • thetaSeries ha b c) (-s ^ 2) -
      ∑ j ∈ Finset.range n, (0 : ℕ → ℝ) j * (-s ^ 2) ^ j -
        ∑ j ∈ Finset.range (n + 1), r * (√(Real.pi / a) * (-(c - b ^ 2 / (4 * a))) ^ j /
          j.factorial) * s ^ (2 * (j - (1 : ℕ) : ℤ) + 1)) =O[𝓝[>] 0] fun s => s ^ (2 * n) := by
  refine ((evalExp_thetaSeries_isBigO ha b c n).const_mul_left (r : ℝ)).congr_left fun s => ?_
  simp only [evalExp_smul, Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero, mul_sub,
    Finset.mul_sum, mul_assoc]

/-- **The series of the sum of two positive trefoils** at `x^{1/2}`, that is `¼ ∑ q^{3n²+n+2}`,
has an expansion at `q = e^{-s²}` with even part `0`, and none in powers of `h = -s²`. -/
theorem exists_isBigO_trefoilSum_one :
    (∃ (l : ℕ) (b : ℕ → ℝ), ∀ n : ℕ, (fun s : ℝ =>
      evalExp ((1 / 4 : ℚ) • thetaSeries three_pos 1 2) (-s ^ 2) -
        ∑ j ∈ Finset.range n, (0 : ℕ → ℝ) j * (-s ^ 2) ^ j -
          ∑ j ∈ Finset.range (n + l), b j * s ^ (2 * (j - l : ℤ) + 1))
            =O[𝓝[>] 0] fun s => s ^ (2 * n)) ∧
      ∀ a : ℕ → ℝ, ¬ HasExpExpansion ((1 / 4 : ℚ) • thetaSeries three_pos 1 2) a :=
  ⟨⟨1, _, evalExp_smul_thetaSeries_isBigO three_pos 1 2 (1 / 4)⟩,
    not_hasExpExpansion_thetaSeries _ _ _ (by norm_num)⟩

/-- A multiple of a theta series converges at `q = e^h` for `h < 0`. -/
theorem eventually_summable_thetaSeries {a : ℤ} (ha : 0 < a) (b c : ℤ) (r : ℚ) :
    ∀ᶠ h in 𝓝[<] (0 : ℝ), Summable fun e : ℚ =>
      ((r • thetaSeries ha b c).coeff e : ℝ) * Real.exp ((e : ℝ) * h) := by
  filter_upwards [self_mem_nhdsWithin] with h (hh : h < 0)
  refine ((hasSum_thetaSeries ha b c (neg_pos.2 hh)).summable.mul_left (r : ℝ)).congr fun e => ?_
  rw [neg_neg, HahnSeries.coeff_smul, smul_eq_mul, Rat.cast_mul, mul_assoc]

/-- The series of the sum of two positive trefoils at `x^{3/2}`, that is
`-½ q² + ¼ ∑ q^{3n²+2} + ¼ ∑ q^{3n²+n+2}`, has an expansion at `q = e^{-s²}` whose even part is the
expansion of `-½ q²`. -/
theorem exists_isBigO_trefoilSum_three :
    ∃ (l : ℕ) (b : ℕ → ℝ), ∀ n : ℕ, (fun s : ℝ =>
      evalExp (HahnSeries.single 2 (-1 / 2) + ((1 / 4 : ℚ) • thetaSeries three_pos 0 2 +
        (1 / 4 : ℚ) • thetaSeries three_pos 1 2)) (-s ^ 2) -
          ∑ j ∈ Finset.range n, (-2 ^ j / (2 * j.factorial)) * (-s ^ 2) ^ j -
            ∑ j ∈ Finset.range (n + l), b j * s ^ (2 * (j - l : ℤ) + 1))
              =O[𝓝[>] 0] fun s => s ^ (2 * n) := by
  have h1 := hasExpExpansion_monomial 2 (-1 / 2)
  have h2 := eventually_summable_thetaSeries three_pos 0 2 (1 / 4)
  have h3 := eventually_summable_thetaSeries three_pos 1 2 (1 / 4)
  have h4 := isBigO_add h2 h3 (evalExp_smul_thetaSeries_isBigO three_pos 0 2 (1 / 4))
    (evalExp_smul_thetaSeries_isBigO three_pos 1 2 (1 / 4))
  have h5 := isBigO_add h1.1 (by
    filter_upwards [h2, h3] with h h6 h7
    simpa [add_mul] using h6.add h7) ((hasExpExpansion_iff_isBigO 1 h1.1).1 h1) h4
  have h6 : (fun k : ℕ => ((-1 / 2 * 2 ^ k / k.factorial : ℚ) : ℝ)) + (0 + 0) =
      fun j => (-2 ^ j / (2 * j.factorial) : ℝ) := funext fun j => by
    simp only [Pi.add_apply, Pi.zero_apply, add_zero]
    push_cast
    field_simp
  rw [h6] at h5
  exact ⟨1, _, h5⟩

end FurtherNotions.GukovManolescu

end
