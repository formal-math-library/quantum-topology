/-
The speed of a curve, from the hyperbolic sine of half the distance.
-/
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# The speed of a curve in hyperbolic space

Formulas for the hyperbolic distance `d` mostly give `cosh d`, or `sinh (d / 2) ^ 2`.  This file
reads off from them the limit of `d s / s`, that is, the length of a tangent vector.

## Main result

* `Published3.tendsto_div_of_tendsto_sinh_sq`
-/

open Filter Topology

namespace Published3

/-- If `sinh (d s / 2) ^ 2 / s ^ 2` tends to `(L / 2) ^ 2` as `s` decreases to `0`, where `d` and
`L` are not negative, then `d s / s` tends to `L`. -/
theorem tendsto_div_of_tendsto_sinh_sq {d : ℝ → ℝ} {L : ℝ} (hd : ∀ s, 0 ≤ d s) (hL : 0 ≤ L)
    (h : Tendsto (fun s => Real.sinh (d s / 2) ^ 2 / s ^ 2) (𝓝[>] 0) (𝓝 ((L / 2) ^ 2))) :
    Tendsto (fun s => d s / s) (𝓝[>] 0) (𝓝 L) := by
  have hm : Tendsto (fun s => Real.sinh (d s / 2) / s) (𝓝[>] 0) (𝓝 (L / 2)) := by
    have h1 := h.sqrt
    rw [Real.sqrt_sq (by positivity)] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [← div_pow, Real.sqrt_sq (div_nonneg (Real.sinh_nonneg_iff.2 (by linarith [hd s])) hs.le)]
  -- the function `sinh (d s / 2)`, with value `0` at `0`
  let f : ℝ → ℝ := fun s => if s = 0 then 0 else Real.sinh (d s / 2)
  have hg : HasDerivWithinAt f (L / 2) (Set.Ioi 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
    refine hm.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have h3 : f s = Real.sinh (d s / 2) := if_neg (Set.mem_Ioi.1 hs).ne'
    rw [slope_def_field, h3, show f 0 = 0 from if_pos rfl, sub_zero, sub_zero]
  have h2 := ((Real.hasDerivAt_arsinh (f 0)).comp_hasDerivWithinAt 0 hg).const_mul 2
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp), show f 0 = 0 from if_pos rfl] at h2
  have e : 2 * ((√(1 + (0 : ℝ) ^ 2))⁻¹ * (L / 2)) = L := by
    simp
    ring
  rw [e] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have h3 : f s = Real.sinh (d s / 2) := if_neg (Set.mem_Ioi.1 hs).ne'
  rw [slope_def_field, Function.comp_apply, Function.comp_apply, h3, Real.arsinh_sinh,
    show f 0 = 0 from if_pos rfl, Real.arsinh_zero]
  ring

end Published3
