/-
The asymptotic series of the Kashaev invariants of the figure-eight knot.
-/
import Canon.Lemmas.Hyperbolic.Lobachevsky
import Canon.Lemmas.VolumeConjecture.FigureEightExpansion.Expansion
import Canon.Lemmas.VolumeConjecture.FigureEightValue
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The asymptotic series of the figure-eight knot

The values at `q = exp (2πi/N)` of the coloured Jones polynomials `J_N` of the figure-eight knot are
`N ^ (3/2) exp (N V / (2πi))` times a power series in `1/N`, to all orders, where `V` is `i` times
the volume `6 Λ(π/3)` and the constant term is `3 ^ (-1/4)`.

## Main results

* `FurtherNotions.FigureEight.exists_powerSeries_kashaev`
-/

noncomputable section

open Asymptotics Complex Filter LaurentPolynomial VolumeConjecture
open scoped Manifold Real

namespace FurtherNotions.FigureEight

/-- Habiro's sum at `a = 1` is the sum of the products of the numbers `|1 - q ^ k| ^ 2`. -/
theorem figureEightSum_one (N : ℕ) :
    figureEightSum 1 N = ∑ n ∈ Finset.range N, ∏ k ∈ Finset.range n,
      ‖1 - exp (2 * π * I / N) ^ (k + 1)‖ ^ 2 := by
  refine Finset.sum_congr rfl fun n _ => Finset.prod_congr rfl fun k _ => ?_
  rw [figureEightFactor, ← exp_nat_mul, show ((k + 1 : ℕ) : ℂ) * (2 * π * I / N) =
      ((2 * π * ((k + 1 : ℕ) : ℝ) / N : ℝ) : ℂ) * I by push_cast; ring, ← normSq_eq_norm_sq,
    normSq_apply, sub_re, sub_im, one_re, one_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
  simp only [mul_one, Real.cos_two_pi]
  linear_combination -Real.sin_sq_add_cos_sq (2 * π * ((k + 1 : ℕ) : ℝ) / N)

/-- **The asymptotic series of the figure-eight knot.** The values of the coloured Jones polynomials
`J_N` at `T = exp (2πi / (4N))` are `N ^ (3/2) exp (N V / (2πi)) f (1/N)` to all orders, with `V` the
volume times `i` and a power series `f` with constant term `3 ^ (-1/4)`. -/
theorem exists_powerSeries_kashaev :
    ∃ f : PowerSeries ℂ, PowerSeries.coeff 0 f = ((3 : ℝ) ^ (-(1 / 4) : ℝ) : ℝ) ∧
      ∀ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        K.IsotopicB Knot.figureEight.toSphere → ∀ M : ℕ,
          (fun N : ℕ => eval₂ (Int.castRingHom ℂ)
              (Units.mk0 (exp (2 * π * I / N / 4)) (exp_ne_zero _)) (ColoredJones.ofLink K N) /
                ((N : ℂ) ^ (3 / 2 : ℂ) *
                  exp (N * ((6 * Hyperbolic.lobachevsky (π / 3) : ℝ) * I) / (2 * π * I))) -
              ∑ k ∈ Finset.range M, PowerSeries.coeff k f * ((N : ℂ)⁻¹) ^ k)
            =O[atTop] fun N : ℕ => ((N : ℝ)⁻¹) ^ M := by
  obtain ⟨κ, hκ0, hκ⟩ := FigureEightExpansion.exists_asymptotic_expansion
  set w := (3 : ℝ) ^ (-(1 / 4) : ℝ) with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨PowerSeries.mk fun k => w * κ k * (2 * π * I) ^ k, by simp [hκ0], fun K hK M => ?_⟩
  obtain ⟨C, hC⟩ := hκ M
  refine IsBigO.of_bound (w * C) ?_
  filter_upwards [hC, eventually_ge_atTop 1] with N hN hN1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hv := eval₂_ofLink_figureEight hK one_ne_zero (N := N) (by omega)
  rw [div_one, ofReal_natCast, figureEightSum_one, ofReal_sum] at hv
  have hrate : exp (N * ((6 * Hyperbolic.lobachevsky (π / 3) : ℝ) * I) / (2 * π * I)) =
      (Real.exp (N * (2 * Hyperbolic.lobachevsky (π / 6) / π)) : ℝ) := by
    rw [ofReal_exp, Hyperbolic.lobachevsky_pi_div_six]
    congr 1
    have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast
    field_simp
    ring
  have hpow : (N : ℂ) ^ (3 / 2 : ℂ) = ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) := by
    rw [ofReal_cpow hN0.le]
    push_cast
    rfl
  have hsum : ∑ k ∈ Finset.range M, PowerSeries.coeff k (PowerSeries.mk fun k =>
      w * κ k * (2 * π * I) ^ k) * ((N : ℂ)⁻¹) ^ k =
        w * ∑ i ∈ Finset.range M, κ i * (2 * π * I / N) ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [PowerSeries.coeff_mk, div_pow, inv_pow]
    ring
  have key : ∀ S : ℂ, S / ((N : ℂ) ^ (3 / 2 : ℂ) *
      exp (N * ((6 * Hyperbolic.lobachevsky (π / 3) : ℝ) * I) / (2 * π * I))) =
        w * (S / ((Real.exp (N * (2 * Hyperbolic.lobachevsky (π / 6) / π)) *
          (N : ℝ) ^ (3 / 2 : ℝ) * w : ℝ) : ℂ)) := by
    intro S
    have h1 : (w : ℂ) ≠ 0 := ofReal_ne_zero.2 hw0.ne'
    rw [hrate, hpow, ofReal_mul, ofReal_mul]
    field_simp
  rw [hv, key, hsum, ← mul_sub, norm_mul, norm_real, Real.norm_of_nonneg hw0.le,
    Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left hN hw0.le).trans_eq (mul_assoc _ _ _).symm

end FurtherNotions.FigureEight
