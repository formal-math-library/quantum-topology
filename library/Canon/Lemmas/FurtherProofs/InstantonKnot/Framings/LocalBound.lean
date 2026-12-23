/-
The size of a solution at one time by its mean over a time near by.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.DiagonalGreen
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Solutions at one time

Let `v` solve `v' + D v = f` for a diagonal operator `D` on a Hilbert space, with eigenvalues of
both signs, in the coefficients of the basis.  The norm of `v` at a time is bounded by the mean
squares of `v` and `f` over the times at distance one.

## Main result

* `FurtherProofs.InstantonKnot.norm_sq_le_integral`: the bound.
-/

open MeasureTheory Set
open FarTopology.InstantonClosed.Cylinder
open scoped RealInnerProductSpace

namespace FurtherProofs.InstantonKnot

/-- A solution of a scalar equation at the time zero. -/
private theorem sq_le_integral {u h : ℝ → ℝ} {l : ℝ} (hl : 0 ≤ l) (hh : Continuous h)
    (hu : ∀ t, HasDerivAt u (h t - l * u t) t) :
    u 0 ^ 2 ≤ ∫ t in (-1 : ℝ)..0, (2 * u t ^ 2 + h t ^ 2) := by
  have hc : Continuous u := continuous_iff_continuousAt.2 fun t => (hu t).continuousAt
  have h1 (t : ℝ) : HasDerivAt (fun t => (t + 1) * u t ^ 2)
      (u t ^ 2 + (t + 1) * (2 * u t * (h t - l * u t))) t :=
    (((hasDerivAt_id t).add_const 1).mul ((hu t).pow 2)).congr_deriv (by simp)
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -1) (b := 0) (fun t _ => h1 t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  simp only [zero_add, one_mul, neg_add_cancel, zero_mul, sub_zero] at h2
  rw [← h2]
  refine intervalIntegral.integral_mono_on (by norm_num)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_
  have h3 : 0 ≤ t + 1 := by linarith [ht.1]
  have h4 : t + 1 ≤ 1 := by linarith [ht.2]
  have h5 : 2 * u t * (h t - l * u t) ≤ u t ^ 2 + h t ^ 2 := by
    nlinarith [sq_nonneg (u t - h t), mul_nonneg hl (sq_nonneg (u t))]
  have h6 := mul_le_mul_of_nonneg_left h5 h3
  have h7 := mul_le_of_le_one_left (show 0 ≤ u t ^ 2 + h t ^ 2 by positivity) h4
  linarith

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : HilbertBasis ι ℝ H}
  {lam : ι → ℝ} {f v : ℝ → H}

/-- **The size at one time** of a solution. -/
theorem norm_sq_le_integral (hs : IsSolution b lam f v) (hf : Continuous f) (hv : Continuous v)
    (t₀ : ℝ) : ‖v t₀‖ ^ 2 ≤ ∫ t in (t₀ - 1)..(t₀ + 1), (2 * ‖v t‖ ^ 2 + ‖f t‖ ^ 2) := by
  have hle : t₀ - 1 ≤ t₀ + 1 := by linarith
  have hi {g : ℝ → ℝ} (hg : Continuous g) (r s : ℝ) : IntervalIntegrable g volume r s :=
    hg.intervalIntegrable r s
  have h1 (k : ι) : ⟪b k, v t₀⟫ ^ 2 ≤
      ∫ t in (t₀ - 1)..(t₀ + 1), (2 * ⟪b k, v t⟫ ^ 2 + ⟪b k, f t⟫ ^ 2) := by
    have hg : Continuous fun t => 2 * ⟪b k, v t⟫ ^ 2 + ⟪b k, f t⟫ ^ 2 := by fun_prop
    have h0 (t : ℝ) : 0 ≤ 2 * ⟪b k, v t⟫ ^ 2 + ⟪b k, f t⟫ ^ 2 := by positivity
    obtain hk | hk := le_total 0 (lam k)
    · have h2 := sq_le_integral (u := fun t => ⟪b k, v (t₀ + t)⟫) hk
        (h := fun t => ⟪b k, f (t₀ + t)⟫) (by fun_prop) fun t => (hs k (t₀ + t)).comp_const_add t₀ t
      rw [add_zero] at h2
      rw [intervalIntegral.integral_comp_add_left (fun t => 2 * ⟪b k, v t⟫ ^ 2 + ⟪b k, f t⟫ ^ 2),
        add_zero, ← sub_eq_add_neg] at h2
      exact h2.trans (intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
        (ae_of_all _ h0) (hi hg _ _))
    · have h2 := sq_le_integral (u := fun t => ⟪b k, v (t₀ - t)⟫) (neg_nonneg.2 hk)
        (h := fun t => -⟪b k, f (t₀ - t)⟫) (by fun_prop) fun t =>
          ((hs k (t₀ - t)).comp_const_sub t₀ t).congr_deriv (by ring)
      simp only [neg_sq, sub_zero] at h2
      rw [intervalIntegral.integral_comp_sub_left (fun t => 2 * ⟪b k, v t⟫ ^ 2 + ⟪b k, f t⟫ ^ 2),
        sub_zero, sub_neg_eq_add] at h2
      exact h2.trans (intervalIntegral.integral_mono_interval (by linarith) (by linarith) le_rfl
        (ae_of_all _ h0) (hi hg _ _))
  have h3 : 0 ≤ ∫ t in (t₀ - 1)..(t₀ + 1), (2 * ‖v t‖ ^ 2 + ‖f t‖ ^ 2) :=
    intervalIntegral.integral_nonneg hle fun t _ => by positivity
  rw [← Real.sqrt_le_sqrt_iff h3, Real.sqrt_sq (norm_nonneg _)]
  refine norm_le_of_sum_sq_le (b := b) (Real.sqrt_nonneg _) fun F => ?_
  rw [Real.sq_sqrt h3]
  refine (Finset.sum_le_sum fun k _ => h1 k).trans ?_
  rw [← intervalIntegral.integral_finsetSum fun k _ => hi (by fun_prop) _ _]
  refine intervalIntegral.integral_mono_on hle (hi (by fun_prop) _ _) (hi (by fun_prop) _ _)
    fun t _ => ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (sum_inner_sq_le F _) zero_le_two)
    (sum_inner_sq_le F _)

end FurtherProofs.InstantonKnot
