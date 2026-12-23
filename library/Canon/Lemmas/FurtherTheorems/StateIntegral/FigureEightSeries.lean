/-
The q-series of the figure-eight knot as Laurent series.
-/
import Mathlib.Data.Complex.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.RingTheory.LaurentSeries

/-!
# The q-series of the figure-eight knot

Garoufalidis, Gu and Mariño attach to the figure-eight knot two series `G⁰` and `G¹` in `q` that
depend on an integer `m`.  They solve the equation `y (m + 1) - (2 - q ^ m) y m + y (m - 1) = 0`.
-/

noncomputable section

open Filter HahnSeries

namespace FurtherTheorems.StateIntegral.FigureEight

/-- A power series times `q ^ e` has no terms of degree below `e`. -/
theorem le_of_coeff_single_mul_ne_zero {e g : ℤ} {c : PowerSeries ℂ}
    (h : (single e 1 * ofPowerSeries ℤ ℂ c : LaurentSeries ℂ).coeff g ≠ 0) : e ≤ g := by
  by_contra! hg
  rw [coeff_single_mul, PowerSeries.coeff_coe, if_pos (by lia), mul_zero] at h
  exact h rfl

/-- The summable family of the power series `c n` times `q ^ e n`, where `e n` tends to infinity. -/
def shiftedFamily (e : ℕ → ℤ) (he : Tendsto e atTop atTop) (c : ℕ → PowerSeries ℂ) :
    SummableFamily ℤ ℂ ℕ where
  toFun n := single (e n) 1 * ofPowerSeries ℤ ℂ (c n)
  isPWO_iUnion_support' := by
    obtain ⟨B, hB⟩ := (Nat.cofinite_eq_atTop ▸ he).exists_forall_le
    refine Set.IsWF.isPWO (BddBelow.isWF ⟨e B, ?_⟩)
    rintro g hg
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hg
    exact (hB n).trans (le_of_coeff_single_mul_ne_zero hn)
  finite_co_support' g := by
    have := (he.eventually_gt_atTop g)
    rw [← Nat.cofinite_eq_atTop] at this
    refine this.subset fun n hn => ?_
    exact not_lt.2 (le_of_coeff_single_mul_ne_zero hn)

theorem shiftedFamily_apply (e : ℕ → ℤ) (he : Tendsto e atTop atTop) (c : ℕ → PowerSeries ℂ)
    (n : ℕ) : shiftedFamily e he c n = single (e n) 1 * ofPowerSeries ℤ ℂ (c n) := rfl

/-- Summation of a three-term relation between the terms of three families. -/
theorem hsum_sub_mul_add {s₁ s s₂ : SummableFamily ℤ ℂ ℕ} {x : LaurentSeries ℂ}
    (h₀ : s₁ 0 - 2 * s 0 + s₂ 0 = 0)
    (h : ∀ n, s₁ (n + 1) - 2 * s (n + 1) + s₂ (n + 1) = -(x * s n)) :
    s₁.hsum - (2 - x) * s.hsum + s₂.hsum = 0 := by
  have key : s₁ - (2 : LaurentSeries ℂ) • s + s₂ =
      -(x • s).embDomain ⟨Nat.succ, Nat.succ_injective⟩ := by
    refine SummableFamily.ext fun n => ?_
    cases n with
    | zero => simpa [of_symm_smul_of_eq_mul, -smul_eq_mul] using h₀
    | succ n =>
      rw [SummableFamily.neg_apply]
      have := (x • s).embDomain_image ⟨Nat.succ, Nat.succ_injective⟩ (a := n)
      simp only [Function.Embedding.coeFn_mk, Nat.succ_eq_add_one] at this
      rw [this]
      simpa [of_symm_smul_of_eq_mul, -smul_eq_mul] using h n
  have := congrArg (SummableFamily.lsum (Γ := ℤ) (R := ℂ)) key
  rw [map_add, map_sub, map_neg] at this
  simp only [SummableFamily.lsum_apply, SummableFamily.hsum_embDomain,
    SummableFamily.hsum_smul] at this
  linear_combination this

/-- The exponent `n (n + 1) / 2 + m n`. -/
def exponent (m : ℤ) (n : ℕ) : ℤ := (n + 1).choose 2 + m * n

theorem exponent_zero (m : ℤ) : exponent m 0 = 0 := by simp [exponent]

theorem exponent_succ (m : ℤ) (n : ℕ) : exponent m (n + 1) = exponent m n + (n + 1 + m) := by
  rw [exponent, exponent, Nat.choose_succ_succ' (n + 1) 1]
  push_cast
  simp
  ring

theorem exponent_add (m k : ℤ) (n : ℕ) : exponent (m + k) n = exponent m n + k * n := by
  rw [exponent, exponent]
  ring

theorem tendsto_exponent (m : ℤ) : Tendsto (exponent m) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_natCast_atTop_atTop (R := ℤ))
  filter_upwards [eventually_ge_atTop (1 - 2 * m).toNat] with n hn
  have h : ((n + 1).choose 2 : ℤ) * 2 = (n + 1) * n := by
    have := Nat.add_one_mul_choose_eq n 1
    rw [Nat.choose_one_right] at this
    exact_mod_cast this.symm
  have hn' : 1 - 2 * m ≤ n := by lia
  rw [exponent]
  nlinarith

/-- The product of the `1 - q ^ j` for `1 ≤ j ≤ n`. -/
def pochhammer (n : ℕ) : PowerSeries ℂ :=
  ∏ j ∈ Finset.range n, (1 - PowerSeries.X ^ (j + 1))

theorem constantCoeff_pochhammer (n : ℕ) : (pochhammer n).constantCoeff = 1 := by
  simp [pochhammer]

/-- The Eisenstein series `1 - 4 ∑ q ^ n / (1 - q ^ n)`. -/
def eisenstein : PowerSeries ℂ :=
  1 - 4 * PowerSeries.mk fun k => (k.divisors.card : ℂ)

/-- The factor of the `n`-th term of `G¹`, without `2 m`. -/
def derivativeFactor (n : ℕ) : PowerSeries ℂ :=
  eisenstein + 2 * ∑ j ∈ Finset.range n,
    (1 + PowerSeries.X ^ (j + 1)) * (1 - PowerSeries.X ^ (j + 1))⁻¹

/-- The series `G⁰ₘ(q)`. -/
def seriesZero (m : ℤ) : LaurentSeries ℂ :=
  (shiftedFamily (exponent m) (tendsto_exponent m) fun n => (-1) ^ n * ((pochhammer n)⁻¹) ^ 2).hsum

/-- The series `G¹ₘ(q)`. -/
def seriesOne (m : ℤ) : LaurentSeries ℂ :=
  (shiftedFamily (exponent m) (tendsto_exponent m) fun n =>
    (-1) ^ n * ((pochhammer n)⁻¹) ^ 2 * (2 * (m : PowerSeries ℂ) + derivativeFactor n)).hsum

/-- The fundamental matrix `Wₘ(q)`, whose columns are the two solutions. -/
def fundamentalMatrix (m : ℤ) : Matrix (Fin 2) (Fin 2) (LaurentSeries ℂ) :=
  !![seriesZero m, seriesOne m; seriesZero (m + 1), seriesOne (m + 1)]

theorem pochhammer_succ_inv (n : ℕ) :
    (pochhammer (n + 1))⁻¹ = (pochhammer n)⁻¹ * (1 - PowerSeries.X ^ (n + 1))⁻¹ := by
  rw [pochhammer, pochhammer, Finset.prod_range_succ, PowerSeries.mul_inv_rev, mul_comm]

theorem derivativeFactor_succ (n : ℕ) : derivativeFactor (n + 1) =
    derivativeFactor n + 2 * ((1 + PowerSeries.X ^ (n + 1)) * (1 - PowerSeries.X ^ (n + 1))⁻¹) := by
  rw [derivativeFactor, derivativeFactor, Finset.sum_range_succ]
  ring

/-- `q ^ (n + 1)` and the inverse of `1 - q ^ (n + 1)` as Laurent series. -/
theorem one_sub_single_mul_inv (n : ℕ) : (1 - single ((n : ℤ) + 1) (1 : ℂ)) *
    ofPowerSeries ℤ ℂ (1 - PowerSeries.X ^ (n + 1))⁻¹ = 1 := by
  have h : (1 - PowerSeries.X ^ (n + 1) : PowerSeries ℂ) * (1 - PowerSeries.X ^ (n + 1))⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  have := congrArg (ofPowerSeries ℤ ℂ) h
  rw [map_mul, map_sub, map_one, ofPowerSeries_X_pow] at this
  exact_mod_cast this

/-- The terms of both series satisfy the q-difference equation up to a shift. -/
theorem hsum_recursion {a : PowerSeries ℂ} {d : ℕ → PowerSeries ℂ} (hd : ∀ n, d (n + 1) =
      d n + 2 * a * ((1 + PowerSeries.X ^ (n + 1)) * (1 - PowerSeries.X ^ (n + 1))⁻¹))
    {F : ℤ → LaurentSeries ℂ}
    (hF : ∀ m, F m = (shiftedFamily (exponent m) (tendsto_exponent m) fun n =>
      (-1) ^ n * (pochhammer n)⁻¹ ^ 2 * (2 * a * (m : PowerSeries ℂ) + d n)).hsum) (m : ℤ) :
    F (m + 1) - (2 - single m 1) * F m + F (m - 1) = 0 := by
  rw [hF, hF, hF]
  refine hsum_sub_mul_add ?_ fun n => ?_
  · simp only [shiftedFamily_apply, exponent_zero]
    push_cast
    ring
  · simp only [shiftedFamily_apply]
    have e₁ : exponent (m + 1) (n + 1) = exponent m n + m + (n + 1) + (n + 1) := by
      rw [exponent_add, exponent_succ]
      push_cast
      ring
    have e₀ : exponent m (n + 1) = exponent m n + m + (n + 1) := by
      rw [exponent_succ]
      ring
    have e₂ : exponent (m - 1) (n + 1) = exponent m n + m := by
      rw [sub_eq_add_neg, exponent_add, exponent_succ]
      push_cast
      ring
    have hu := one_sub_single_mul_inv n
    rw [e₀, e₁, e₂, hd, pochhammer_succ_inv]
    have hs (i j : ℤ) : (single (i + j) 1 : LaurentSeries ℂ) = single i 1 * single j 1 := by simp
    have hX : ofPowerSeries ℤ ℂ PowerSeries.X ^ (n + 1) = single ((n : ℤ) + 1) 1 := by
      rw [← map_pow, ofPowerSeries_X_pow]
      push_cast
      rfl
    rw [hs _ (n + 1), hs _ (n + 1), hs]
    push_cast
    rw [hX, map_ofNat, pow_succ (-1 : LaurentSeries ℂ)]
    generalize ofPowerSeries ℤ ℂ (1 - PowerSeries.X ^ (n + 1))⁻¹ = u at *
    generalize (single ((n : ℤ) + 1) 1 : LaurentSeries ℂ) = x at *
    generalize ofPowerSeries ℤ ℂ a = A
    generalize ofPowerSeries ℤ ℂ (m : PowerSeries ℂ) = M
    generalize ofPowerSeries ℤ ℂ (d n) = D
    linear_combination (-single (exponent m n) 1 * single m 1 * (-1) ^ n *
      ofPowerSeries ℤ ℂ (pochhammer n)⁻¹ ^ 2 *
      ((2 * A * M + D) * (u * (1 - x) + 1) + 2 * A * (1 + x) * u * (u * (1 - x)))) * hu

/-- `G⁰` solves the q-difference equation of the figure-eight knot. -/
theorem seriesZero_recursion (m : ℤ) :
    seriesZero (m + 1) - (2 - single m 1) * seriesZero m + seriesZero (m - 1) = 0 :=
  hsum_recursion (a := 0) (d := 1) (by simp) (fun m => by simp [seriesZero]) m

/-- `G¹` solves the q-difference equation of the figure-eight knot. -/
theorem seriesOne_recursion (m : ℤ) :
    seriesOne (m + 1) - (2 - single m 1) * seriesOne m + seriesOne (m - 1) = 0 :=
  hsum_recursion (a := 1) (by simpa using derivativeFactor_succ) (fun m => by simp [seriesOne]) m

/-- For `m ≥ -1` only the first two terms have coefficients of degree at most `0`. -/
theorem coeff_hsum_shiftedFamily {m : ℤ} (hm : -1 ≤ m) (c : ℕ → PowerSeries ℂ) {g : ℤ}
    (hg : g ≤ 0) : (shiftedFamily (exponent m) (tendsto_exponent m) c).hsum.coeff g =
      (ofPowerSeries ℤ ℂ (c 0)).coeff g + (ofPowerSeries ℤ ℂ (c 1)).coeff (g - (1 + m)) := by
  rw [SummableFamily.coeff_hsum_eq_sum_of_subset (t := Finset.range 2), Finset.sum_range_succ,
    Finset.sum_range_one, shiftedFamily_apply, shiftedFamily_apply, exponent_zero,
    coeff_single_mul, coeff_single_mul]
  · simp [exponent]
  · intro n hn
    have h := le_of_coeff_single_mul_ne_zero hn
    by_contra! h2
    rw [Finset.mem_coe, Finset.mem_range, not_lt] at h2
    have h3 := Nat.choose_pos h2
    rw [exponent, Nat.choose_succ_succ', Nat.choose_one_right] at h
    push_cast at h
    nlinarith

/-- For `m ≥ -1` the series have no terms of negative degree, and their constant terms come from the
first two summands. -/
theorem exists_ofPowerSeries_eq_hsum {m : ℤ} (hm : -1 ≤ m) (c : ℕ → PowerSeries ℂ) :
    ∃ f : PowerSeries ℂ, ofPowerSeries ℤ ℂ f =
        (shiftedFamily (exponent m) (tendsto_exponent m) c).hsum ∧
      f.constantCoeff = (c 0).constantCoeff + if m = -1 then (c 1).constantCoeff else 0 := by
  refine ⟨PowerSeries.mk fun n =>
    (shiftedFamily (exponent m) (tendsto_exponent m) c).hsum.coeff n, ?_, ?_⟩
  · ext g
    rw [PowerSeries.coeff_coe]
    split_ifs with hg
    · rw [coeff_hsum_shiftedFamily hm c hg.le, PowerSeries.coeff_coe, PowerSeries.coeff_coe,
        if_pos hg, if_pos (by lia), add_zero]
    · rw [PowerSeries.coeff_mk, Int.natAbs_of_nonneg (not_lt.1 hg)]
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, Nat.cast_zero,
      coeff_hsum_shiftedFamily hm c le_rfl, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
    split_ifs <;> first | lia | simp [*]

theorem constantCoeff_derivativeFactor (n : ℕ) :
    (derivativeFactor n).constantCoeff = 1 + 2 * n := by
  simp [derivativeFactor, eisenstein, PowerSeries.constantCoeff_mk, map_ofNat]

/-- The matrix `W₋₁(q)` consists of power series, and this is its value at `q = 0`. -/
theorem exists_map_eq_fundamentalMatrix : ∃ w : Matrix (Fin 2) (Fin 2) (PowerSeries ℂ),
    w.map (ofPowerSeries ℤ ℂ) = fundamentalMatrix (-1) ∧
      w.map PowerSeries.constantCoeff = !![0, -2; 1, 1] := by
  obtain ⟨a, ha, ha'⟩ := exists_ofPowerSeries_eq_hsum (m := -1) le_rfl
    fun n => (-1) ^ n * ((pochhammer n)⁻¹) ^ 2
  obtain ⟨b, hb, hb'⟩ := exists_ofPowerSeries_eq_hsum (m := -1) le_rfl fun n =>
    (-1) ^ n * ((pochhammer n)⁻¹) ^ 2 * (2 * ((-1 : ℤ) : PowerSeries ℂ) + derivativeFactor n)
  obtain ⟨c, hc, hc'⟩ := exists_ofPowerSeries_eq_hsum (m := 0) (by simp)
    fun n => (-1) ^ n * ((pochhammer n)⁻¹) ^ 2
  obtain ⟨d, hd, hd'⟩ := exists_ofPowerSeries_eq_hsum (m := 0) (by simp) fun n =>
    (-1) ^ n * ((pochhammer n)⁻¹) ^ 2 * (2 * ((0 : ℤ) : PowerSeries ℂ) + derivativeFactor n)
  refine ⟨!![a, b; c, d], ?_, ?_⟩
  · refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j
    exacts [ha, hb, hc, hd]
  · ext i j
    fin_cases i <;> fin_cases j
    · simpa [constantCoeff_pochhammer] using ha'
    · norm_num [constantCoeff_pochhammer, constantCoeff_derivativeFactor, map_ofNat] at hb'
      exact hb'
    · simpa [constantCoeff_pochhammer] using hc'
    · simpa [constantCoeff_pochhammer, constantCoeff_derivativeFactor] using hd'

end FurtherTheorems.StateIntegral.FigureEight

end
