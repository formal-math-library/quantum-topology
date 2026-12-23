/-
The free energies of the resolved conifold.
-/
import Canon.Lemmas.GopakumarVafa.ConifoldNumbers
import Canon.Lemmas.GopakumarVafa.LargeNExpansion
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# The free energies of the resolved conifold

For numbers with the multiple-cover values in positive degree the series `∑_d N g d e ^ (-d t)`
converge for `0 < re t` and are multiples of `Li_{3 - 2 g}(e ^ (-t))`.  With the constant-map
values in degree zero they are the coefficients of `log Z_N (t / N)`.

## Main results

* `GopakumarVafa.hasSum_conifoldNumber_zero`, `GopakumarVafa.hasSum_conifoldNumber_one`,
  `GopakumarVafa.hasSum_conifoldNumber_of_pos`: the free energies at complex parameter.
* `GopakumarVafa.exists_isBigO_log_partition_of_numbers`: the large-`N` expansion.
-/

noncomputable section

open Finset Filter Asymptotics ChernSimons
open scoped Nat

namespace GopakumarVafa

/-- The terms of `∑ d ^ k e ^ (-d t)` are summable for `0 < re t`. -/
theorem summable_zpow_mul_cexp (k : ℤ) {t : ℂ} (ht : 0 < t.re) :
    Summable fun n : ℕ => ((n : ℂ) + 1) ^ k * Complex.exp (-((n : ℂ) + 1) * t) := by
  refine Summable.of_norm ((summable_expSum k ht).congr fun n => ?_)
  rw [norm_mul, norm_zpow, Complex.norm_exp]
  congr 1
  · norm_cast
  · simp [Complex.mul_re]

/-- `∑ d⁻¹ e ^ (-d t) = -log (1 - e ^ (-t))` for `0 < re t`. -/
theorem tsum_cexp_div {t : ℂ} (ht : 0 < t.re) :
    ∑' n : ℕ, ((n : ℂ) + 1) ^ (-1 : ℤ) * Complex.exp (-((n : ℂ) + 1) * t) =
      -Complex.log (1 - Complex.exp (-t)) := by
  have hz : ‖Complex.exp (-t)‖ < 1 := by
    rw [Complex.norm_exp, Complex.neg_re]
    exact Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht)
  have h := (hasSum_nat_add_iff' 1).2 (Complex.hasSum_taylorSeries_neg_log hz)
  simp only [sum_range_one, pow_zero, Nat.cast_zero, div_zero, sub_zero] at h
  rw [← h.tsum_eq]
  refine tsum_congr fun n => ?_
  rw [← Complex.exp_nat_mul, zpow_neg_one, div_eq_inv_mul]
  push_cast
  ring_nf

variable {N : ℕ → ℕ → ℚ} (hN : ∀ g d, 0 < d → N g d = conifoldNumber g d)
include hN

/-- The terms of the free energies. -/
theorem conifoldNumber_mul_cexp (g n : ℕ) (t : ℂ) :
    (N g (n + 1) : ℂ) * Complex.exp (-((n : ℂ) + 1) * t) = (doubleSinCoeff g : ℂ) *
      (((n : ℂ) + 1) ^ (2 * (g : ℤ) - 3) * Complex.exp (-((n : ℂ) + 1) * t)) := by
  rw [hN g (n + 1) n.succ_pos, conifoldNumber]
  push_cast
  ring

/-- The free energies are multiples of `∑ d ^ (2 g - 3) e ^ (-d t)`. -/
theorem hasSum_conifoldNumber (g : ℕ) {t : ℂ} (ht : 0 < t.re) :
    HasSum (fun n : ℕ => (N g (n + 1) : ℂ) * Complex.exp (-((n : ℂ) + 1) * t))
      ((doubleSinCoeff g : ℂ) *
        ∑' n : ℕ, ((n : ℂ) + 1) ^ (2 * (g : ℤ) - 3) * Complex.exp (-((n : ℂ) + 1) * t)) := by
  simp only [conifoldNumber_mul_cexp hN]
  exact (summable_zpow_mul_cexp _ ht).hasSum.mul_left _

/-- **The genus-zero free energy** is `∑ e ^ (-d t) / d ^ 3`. -/
theorem hasSum_conifoldNumber_zero {t : ℂ} (ht : 0 < t.re) :
    HasSum (fun n : ℕ => (N 0 (n + 1) : ℂ) * Complex.exp (-((n : ℂ) + 1) * t))
      (∑' n : ℕ, Complex.exp (-((n : ℂ) + 1) * t) / ((n : ℂ) + 1) ^ 3) := by
  have h := hasSum_conifoldNumber hN 0 ht
  rwa [doubleSinCoeff_zero, Rat.cast_one, one_mul, tsum_congr fun n : ℕ =>
    show ((n : ℂ) + 1) ^ (2 * ((0 : ℕ) : ℤ) - 3) * Complex.exp (-((n : ℂ) + 1) * t) =
      Complex.exp (-((n : ℂ) + 1) * t) / ((n : ℂ) + 1) ^ 3 by
    norm_num [zpow_neg, zpow_ofNat, div_eq_inv_mul]] at h

/-- **The free energy of genus `g ≥ 1`**. -/
theorem hasSum_conifoldNumber_of_pos {g : ℕ} (hg : g ≠ 0) {t : ℂ} (ht : 0 < t.re) :
    HasSum (fun n : ℕ => (N g (n + 1) : ℂ) * Complex.exp (-((n : ℂ) + 1) * t))
      ((|bernoulli (2 * g)| / (2 * g * (2 * g - 2)! : ℚ) : ℚ) *
        ∑' n : ℕ, ((n : ℂ) + 1) ^ (2 * (g : ℤ) - 3) * Complex.exp (-((n : ℂ) + 1) * t)) := by
  rw [← doubleSinCoeff_eq_abs hg]
  exact hasSum_conifoldNumber hN g ht

/-- **The genus-one free energy** is `-log (1 - e ^ (-t)) / 12`. -/
theorem hasSum_conifoldNumber_one {t : ℂ} (ht : 0 < t.re) :
    HasSum (fun n : ℕ => (N 1 (n + 1) : ℂ) * Complex.exp (-((n : ℂ) + 1) * t))
      (-(1 / 12 : ℂ) * Complex.log (1 - Complex.exp (-t))) := by
  have h := hasSum_conifoldNumber hN 1 ht
  rw [show 2 * ((1 : ℕ) : ℤ) - 3 = -1 by norm_num, tsum_cexp_div ht] at h
  convert h using 1
  norm_num [doubleSinCoeff, bernoulli_two]

/-- The series at a real parameter. -/
theorem hasSum_conifoldNumber_real (g : ℕ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => (N g (n + 1) : ℝ) * Real.exp (-((n : ℝ) + 1) * t))
      ((doubleSinCoeff g : ℝ) * expSum (2 * (g : ℤ) - 3) t) := by
  refine ((summable_expSum (2 * (g : ℤ) - 3) ht).hasSum.mul_left _).congr_fun fun n => ?_
  rw [hN g (n + 1) n.succ_pos, conifoldNumber]
  push_cast
  ring

/-- With the constant-map value in degree zero the series starts one degree lower. -/
theorem hasSum_conifoldNumber_nat (g : ℕ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun d : ℕ => (N g d : ℝ) * Real.exp (-(d : ℝ) * t))
      ((N g 0 : ℝ) + (doubleSinCoeff g : ℝ) * expSum (2 * (g : ℤ) - 3) t) := by
  rw [← hasSum_nat_add_iff' 1]
  simpa using hasSum_conifoldNumber_real hN g ht

/-- **Large-`N` duality for numbers with the multiple-cover and constant-map values**: up to a
cubic at genus zero and a linear term and a multiple of `log gₛ` at genus one, the coefficients
of `log Z_N (t / N)` are the free energies with the sign `(-1) ^ (g - 1)`. -/
theorem exists_isBigO_log_partition_of_numbers
    (h0 : ∀ g, 2 ≤ g → N g 0 = (-1) ^ g * (|bernoulli (2 * g)| * |bernoulli (2 * g - 2)|) /
      (2 * g * (2 * g - 2 : ℕ) * (2 * g - 2)! : ℚ)) :
    ∃ a₀ a₁ a₂ a₃ b₀ b₁ c : ℝ, ∀ t : ℝ, 0 < t → ∀ G : ℕ, 2 ≤ G →
      (fun n : ℕ => Real.log (unitaryThreeSpherePartition n (t / n)) -
        ((t / n) ^ (-2 : ℤ) *
            (-(∑' d : ℕ, (N 0 (d + 1) : ℝ) * Real.exp (-((d : ℝ) + 1) * t))
              + a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3) +
          (∑' d : ℕ, (N 1 (d + 1) : ℝ) * Real.exp (-((d : ℝ) + 1) * t))
            + b₀ + b₁ * t + c * Real.log (t / n) +
          ∑ g ∈ Icc 2 G, (-1 : ℝ) ^ (g - 1) * (t / n) ^ (2 * g - 2) *
            ∑' d : ℕ, (N g d : ℝ) * Real.exp (-(d : ℝ) * t)))
        =O[atTop] fun n : ℕ => (t / n) ^ (2 * G) := by
  obtain ⟨a₀, a₁, a₂, a₃, b₀, b₁, c, h⟩ := exists_isBigO_log_partition_closedForm
  refine ⟨a₀, a₁, a₂, a₃, b₀, b₁, c, fun t ht G hG => ?_⟩
  have hh : ∀ g ∈ Icc 2 G, (∑' d : ℕ, (N g d : ℝ) * Real.exp (-(d : ℝ) * t)) =
      |(bernoulli (2 * g) : ℝ)| / (2 * g * (2 * g - 2)!) * expSum (2 * (g : ℤ) - 3) t +
        (-1 : ℝ) ^ g * (|(bernoulli (2 * g) : ℝ)| * |(bernoulli (2 * g - 2) : ℝ)|) /
          (2 * g * (2 * g - 2 : ℕ) * (2 * g - 2)!) := fun g hg => by
    have hg2 := (mem_Icc.1 hg).1
    rw [(hasSum_conifoldNumber_nat hN g ht).tsum_eq, h0 g hg2,
      doubleSinCoeff_eq_abs (by omega)]
    push_cast
    ring
  refine (h t ht G hG).congr_left fun n => ?_
  rw [(hasSum_conifoldNumber_real hN 0 ht).tsum_eq, (hasSum_conifoldNumber_real hN 1 ht).tsum_eq,
    sum_congr rfl fun g hg => congrArg
      (fun s => (-1 : ℝ) ^ (g - 1) * (t / (n : ℝ)) ^ (2 * g - 2) * s) (hh g hg)]
  norm_num [doubleSinCoeff, bernoulli_two]

end GopakumarVafa
