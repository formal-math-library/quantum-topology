/-
A knot has one asymptotic series of its Kashaev invariant.
-/
import Canon.KnotResurgence.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The asymptotic series of the Kashaev invariant

The Kashaev invariant of a knot has at most one asymptotic series, and the exponent of its growth is
determined up to multiples of `4π²`, which do not change `exp (N V / (2πi))` for integers `N`.

## Main results

* `Kashaev.HasAsymptoticSeries.unique`
-/

open Filter Asymptotics Topology
open scoped Manifold Real

namespace Kashaev

/-- The quotient of two exponential growths is a geometric sequence. -/
theorem growth_eq_mul_pow (V W : ℂ) (N : ℕ) :
    (N : ℂ) ^ (3 / 2 : ℂ) * Complex.exp (N * W / (2 * π * Complex.I)) =
      (N : ℂ) ^ (3 / 2 : ℂ) * Complex.exp (N * V / (2 * π * Complex.I)) *
        Complex.exp ((W - V) / (2 * π * Complex.I)) ^ N := by
  rw [mul_assoc ((N : ℂ) ^ (3 / 2 : ℂ)), ← Complex.exp_nat_mul, ← Complex.exp_add]
  ring_nf

/-- A sequence with an exponential expansion, divided by its growth, tends to the constant term. -/
theorem HasExponentialExpansion.tendsto {a : ℕ → ℂ} {V : ℂ} {f : PowerSeries ℂ}
    (h : HasExponentialExpansion a V f) :
    Tendsto (fun N : ℕ => a N / ((N : ℂ) ^ (3 / 2 : ℂ) *
      Complex.exp (N * V / (2 * π * Complex.I)))) atTop (𝓝 (PowerSeries.coeff 0 f)) := by
  refine tendsto_sub_nhds_zero_iff.1 (((h.2 1).congr_left fun N => ?_).trans_tendsto ?_)
  · simp
  · simpa using tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)

/-- **The asymptotic series of the Kashaev invariant is unique**: a knot has at most one, and its
exponent is determined up to multiples of `4π²`. -/
theorem HasAsymptoticSeries.unique
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {V W : ℂ}
    {f g : PowerSeries ℂ} (hf : HasAsymptoticSeries K V f) (hg : HasAsymptoticSeries K W g) :
    f = g ∧ ∃ m : ℤ, W = V + m * (4 * π ^ 2) := by
  set w := Complex.exp ((W - V) / (2 * π * Complex.I)) with hw
  have hg0 := hg.1
  have hlim : Tendsto (fun N : ℕ => w ^ N) atTop
      (𝓝 (PowerSeries.coeff 0 f / PowerSeries.coeff 0 g)) := by
    refine (hf.tendsto.div hg.tendsto hg0).congr' ?_
    filter_upwards [hg.tendsto.eventually_ne hg0] with N hN
    obtain ⟨ha, hc⟩ := div_ne_zero_iff.1 hN
    rw [growth_eq_mul_pow V W] at hc
    have hc' := left_ne_zero_of_mul hc
    rw [Pi.div_apply, growth_eq_mul_pow V W, ← hw, div_div_div_cancel_left' _ _ ha,
      mul_div_cancel_left₀ _ hc']
  have hw1 : w = 1 := by
    have h := tendsto_nhds_unique ((hlim.comp (tendsto_add_atTop_nat 1)).congr fun N =>
      pow_succ w N) (hlim.mul_const w)
    exact (mul_eq_left₀ (div_ne_zero hf.1 hg0)).1 h.symm
  refine ⟨?_, ?_⟩
  · by_contra hne
    classical
    have hex : ∃ k, PowerSeries.coeff k f ≠ PowerSeries.coeff k g := by
      simpa [PowerSeries.ext_iff] using hne
    set k := Nat.find hex with hk
    have hlt : ∀ j < k, PowerSeries.coeff j f = PowerSeries.coeff j g := fun j hj =>
      not_not.1 (Nat.find_min hex hj)
    have hO := (hg.2 (k + 1)).sub (hf.2 (k + 1))
    have h0 : Tendsto (fun _ : ℕ => PowerSeries.coeff k f - PowerSeries.coeff k g) atTop (𝓝 0) := by
      have hO' : (fun _ : ℕ => PowerSeries.coeff k f - PowerSeries.coeff k g) =O[atTop]
          fun N : ℕ => (N : ℝ)⁻¹ := by
        have h1 := hO.mul (IsBigO.of_norm_eventuallyLE (l := atTop) (f := fun N : ℕ => (N : ℂ) ^ k)
          (g := fun N : ℕ => (N : ℝ) ^ k) (by simp [EventuallyLE]))
        refine (h1.congr' ?_ EventuallyEq.rfl).trans (IsBigO.of_bound 1 ?_)
        · filter_upwards [eventually_ne_atTop 0] with N hN
          have hN' : ((N : ℂ)⁻¹) ^ k * (N : ℂ) ^ k = 1 := by
            rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero k (Nat.cast_ne_zero.2 hN))]
          rw [growth_eq_mul_pow V W, ← hw, hw1, one_pow, mul_one, Finset.sum_range_succ,
            Finset.sum_range_succ, Finset.sum_congr rfl fun j hj => by
              rw [← hlt j (Finset.mem_range.1 hj)]]
          linear_combination (PowerSeries.coeff k f - PowerSeries.coeff k g) * hN'
        · filter_upwards [eventually_ne_atTop 0] with N hN
          rw [pow_succ, mul_right_comm, inv_pow, inv_mul_cancel₀ (pow_ne_zero k
            (Nat.cast_ne_zero.2 hN)), one_mul, one_mul]
      exact hO'.trans_tendsto (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact Nat.find_spec hex (sub_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds h0))
  · obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 hw1
    refine ⟨-m, ?_⟩
    have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    field_simp at hm
    push_cast
    linear_combination hm + 4 * (m : ℂ) * (π : ℂ) ^ 2 * Complex.I_sq

end Kashaev
