/-
Two asymptotics of the same sequence.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Uniqueness of a power asymptotic

## Main results

* `FurtherProofs.VerlindeVolume.eq_of_tendsto_sqrt_pow_mul`
-/

open Filter Topology

namespace FurtherProofs.VerlindeVolume

/-- A nonzero limit bounds the exponents of the other limits. -/
theorem le_of_tendsto_sqrt_pow_mul {A : ℕ → ℝ} {D D' : ℕ} {c c' : ℝ} (hc : c ≠ 0)
    (h : Tendsto (fun s : ℕ => √s ^ D * A s) atTop (𝓝 c))
    (h' : Tendsto (fun s : ℕ => √s ^ D' * A s) atTop (𝓝 c')) : D' ≤ D := by
  by_contra hlt
  have hs : Tendsto (fun s : ℕ => √(s : ℝ) ^ (D' - D)) atTop atTop :=
    (tendsto_pow_atTop (by omega)).comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h0 := (tendsto_inv_atTop_zero.comp hs).mul h'
  rw [zero_mul] at h0
  refine hc (tendsto_nhds_unique h (h0.congr' ?_))
  filter_upwards [eventually_gt_atTop 0] with s hs
  have h1 : √(s : ℝ) ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 hs)).ne'
  have h2 : √(s : ℝ) ^ D' = √(s : ℝ) ^ (D' - D) * √(s : ℝ) ^ D := by
    rw [← pow_add]
    congr 1
    omega
  rw [Function.comp_apply, h2, mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ h1)]

/-- **Uniqueness of a power asymptotic**: the exponents and the constants agree. -/
theorem eq_of_tendsto_sqrt_pow_mul {A : ℕ → ℝ} {D D' : ℕ} {c c' : ℝ} (hc : c ≠ 0) (hc' : c' ≠ 0)
    (h : Tendsto (fun s : ℕ => √s ^ D * A s) atTop (𝓝 c))
    (h' : Tendsto (fun s : ℕ => √s ^ D' * A s) atTop (𝓝 c')) : D = D' ∧ c = c' := by
  obtain rfl : D = D' :=
    le_antisymm (le_of_tendsto_sqrt_pow_mul hc' h' h) (le_of_tendsto_sqrt_pow_mul hc h h')
  exact ⟨rfl, tendsto_nhds_unique h h'⟩

end FurtherProofs.VerlindeVolume
