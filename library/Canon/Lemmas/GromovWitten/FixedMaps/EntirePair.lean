/-
Pairs of entire functions that are the two coefficients of a section over the sphere.
-/
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Sections of line bundles on the sphere

The coefficients of a section of the line bundle `O(l)` on the sphere are two entire functions `F`
and `G` with `F(z) = z ^ l G(1 / z)`.  Vector fields are the case `l = 2` and quadratic
differentials the case `l = -4`.

## Main results

* `GromovWitten.FixedMaps.eq_zero_of_entire_pair`: there are none for `l < 0`.
* `GromovWitten.FixedMaps.exists_polynomial_of_entire_pair`: `F` is a polynomial of degree at most
  `l`.
-/

open Filter Set Polynomial Bornology
open scoped Topology

noncomputable section

namespace GromovWitten.FixedMaps

/-- A line bundle of negative degree on the sphere has no sections. -/
theorem eq_zero_of_entire_pair {l : ℤ} (hl : l < 0) {F G : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hG : ContinuousAt G 0) (h : ∀ z ≠ 0, F z = z ^ l * G z⁻¹) : F = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, l = -(n + 1 : ℕ) := ⟨(-l - 1).toNat, by omega⟩
  funext z
  refine hF.apply_eq_of_tendsto_cocompact z ?_
  rw [← Metric.cobounded_eq_cocompact]
  have h1 : Tendsto (fun z : ℂ => z⁻¹ ^ (n + 1) * G z⁻¹) (cobounded ℂ) (𝓝 (0 ^ (n + 1) * G 0)) :=
    (tendsto_inv₀_cobounded.pow (n + 1)).mul (hG.tendsto.comp tendsto_inv₀_cobounded)
  rw [zero_pow n.succ_ne_zero, zero_mul] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ne_cobounded (0 : ℂ)] with z hz
  rw [h z hz, zpow_neg, zpow_natCast, inv_pow]

/-- **The sections of a line bundle on the sphere** are the polynomials up to its degree `l`. -/
theorem exists_polynomial_of_entire_pair {l : ℤ} {F G : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hG : Differentiable ℂ G) (h : ∀ z ≠ 0, F z = z ^ l * G z⁻¹) :
    ∃ p : ℂ[X], (∀ z, F z = p.eval z) ∧ ∀ k : ℕ, l < k → p.coeff k = 0 := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, l < n := ⟨(l + 1).toNat, by omega⟩
  induction n generalizing l F G with
  | zero =>
    refine ⟨0, fun z => ?_, fun k _ => coeff_zero k⟩
    rw [eq_zero_of_entire_pair (by simpa using hn) hF hG.continuous.continuousAt h, eval_zero]
    rfl
  | succ n ih =>
    rcases lt_or_ge l 0 with hl | hl
    · exact ih hF hG h (by omega)
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, l = m := ⟨l.toNat, by omega⟩
    have hd : Differentiable ℂ (dslope F 0) := differentiableOn_univ.1
      ((Complex.differentiableOn_dslope univ_mem).2 hF.differentiableOn)
    have hs (z : ℂ) : F z = F 0 + z * dslope F 0 z := by
      have := sub_smul_dslope F 0 z
      rw [smul_eq_mul, sub_zero] at this
      rw [this]
      ring
    obtain ⟨p, hp, hc⟩ := ih (l := m - 1) (G := fun w => G w - F 0 * w ^ m) hd (by fun_prop)
      (fun z hz => by
        refine mul_left_cancel₀ hz ?_
        have h1 := hs z
        rw [h z hz, zpow_natCast] at h1
        rw [← sub_eq_iff_eq_add'.2 h1, zpow_sub_one₀ hz, zpow_natCast, inv_pow]
        field_simp) (by push_cast at hn; omega)
    refine ⟨C (F 0) + X * p, fun z => ?_, fun k hk => ?_⟩
    · rw [hs, hp, eval_add, eval_C, eval_mul, eval_X]
    · obtain ⟨k, rfl⟩ : ∃ j : ℕ, k = j + 1 := ⟨k - 1, by omega⟩
      rw [coeff_add, coeff_C_succ, zero_add, coeff_X_mul, hc k (by push_cast at hk; omega)]

end GromovWitten.FixedMaps
