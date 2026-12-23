/-
The quaternion frame of the 3-sphere in the chart which straightens the equator.
-/
import Canon.Lemmas.Kuperberg.FramedSphere

/-!
# The first vector field of the quaternion frame in the equator chart

In the chart `Kuperberg.equatorChart` of the 3-sphere of unit quaternions, the vector field
`p ↦ p i` is the image of the vector field
`(x, y, z) ↦ (y² + z² - x² - 1/4, -z - 2xy, y - 2xz)` of `ℝ³`, and the two hemispheres
`0 ≤ x₀` and `x₀ ≤ 0` are the images of the two closed half spaces.

## Main results

* `Kuperberg.quatFrame_equatorChart_single_zero`: the first vector of the quaternion frame at
  the point `equatorChart v` is the image of `(v₁² + v₂² - v₀² - 1/4, -v₂ - 2 v₀ v₁,
  v₁ - 2 v₀ v₂)` under the differential of the chart.
* `Kuperberg.equatorChart_mem_lower_iff`, `Kuperberg.equatorChart_mem_upper_iff`: the chart
  sends the half space `v₂ ≤ 0` to the hemisphere `0 ≤ x₀` and the half space `0 ≤ v₂` to the
  hemisphere `x₀ ≤ 0`, and nothing else.
-/

open scoped Manifold ContDiff Real Topology
open Set Filter Metric Module

namespace Kuperberg

/-- The first vector `p i` of the quaternion frame at the point `p = equatorChart v` of the
3-sphere is the image of the vector `(v₁² + v₂² - v₀² - 1/4, -v₂ - 2 v₀ v₁, v₁ - 2 v₀ v₂)`
under the differential of the chart `Kuperberg.equatorChart` at `v`. -/
theorem quatFrame_equatorChart_single_zero (v : EuclideanSpace ℝ (Fin 3)) :
    Manifold.quatFrame (equatorChart v) (EuclideanSpace.single 0 1) =
      mfderiv (𝓡 3) (𝓡 3) equatorChart v
        !₂[v 1 ^ 2 + v 2 ^ 2 - v 0 ^ 2 - 1 / 4, -v 2 - 2 * v 0 * v 1, v 1 - 2 * v 0 * v 2] := by
  have hD := (equatorChartDen_pos v).ne'
  have hw : (!₂[v 1 ^ 2 + v 2 ^ 2 - v 0 ^ 2 - 1 / 4, -v 2 - 2 * v 0 * v 1,
      v 1 - 2 * v 0 * v 2] : EuclideanSpace ℝ (Fin 3)) =
      (v 1 ^ 2 + v 2 ^ 2 - v 0 ^ 2 - 1 / 4) • EuclideanSpace.single 0 (1 : ℝ) +
        (-v 2 - 2 * v 0 * v 1) • EuclideanSpace.single 1 (1 : ℝ) +
        (v 1 - 2 * v 0 * v 2) • EuclideanSpace.single 2 (1 : ℝ) := by
    ext i
    fin_cases i <;> simp
  refine ((LinearEquiv.eq_symm_apply _).1 ?_)
  ext i
  rw [Manifold.quatFrame_symm_apply, mvfderiv_coe_mfderiv_equatorChart, coe_equatorChart, hw,
    map_add, map_add, map_smul, map_smul, map_smul, fderiv_equatorChartMap_single_zero,
    fderiv_equatorChartMap_single_one, fderiv_equatorChartMap_single_two]
  fin_cases i
  · simp [PiLp.inner_apply, Fin.sum_univ_four, Manifold.quatMul_apply_zero,
      Manifold.quatMul_apply_one, Manifold.quatMul_apply_two, Manifold.quatMul_apply_three,
      equatorChartMap_apply_zero, equatorChartMap_apply_one, equatorChartMap_apply_two,
      equatorChartMap_apply_three]
    field_simp
    ring
  · simp [PiLp.inner_apply, Fin.sum_univ_four, Manifold.quatMul_apply_zero,
      Manifold.quatMul_apply_one, Manifold.quatMul_apply_two, Manifold.quatMul_apply_three,
      equatorChartMap_apply_zero, equatorChartMap_apply_one, equatorChartMap_apply_two,
      equatorChartMap_apply_three]
    field_simp
    ring
  · simp [PiLp.inner_apply, Fin.sum_univ_four, Manifold.quatMul_apply_zero,
      Manifold.quatMul_apply_one, Manifold.quatMul_apply_two, Manifold.quatMul_apply_three,
      equatorChartMap_apply_zero, equatorChartMap_apply_one, equatorChartMap_apply_two,
      equatorChartMap_apply_three]
    field_simp
    ring

/-- The chart `Kuperberg.equatorChart` sends exactly the half space `v₂ ≤ 0` to the hemisphere
`0 ≤ x₀` of the 3-sphere. -/
theorem equatorChart_mem_lower_iff (v : EuclideanSpace ℝ (Fin 3)) :
    (0 ≤ inner ℝ ((equatorChart v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) (EuclideanSpace.single 0 1)) ↔ v 2 ≤ 0 := by
  have hD := equatorChartDen_pos v
  rw [coe_equatorChart, EuclideanSpace.inner_single_right, equatorChartMap_apply_zero]
  simp only [one_mul, conj_trivial]
  rw [le_div_iff₀ hD, zero_mul]
  constructor <;> intro h <;> linarith

/-- The chart `Kuperberg.equatorChart` sends exactly the half space `0 ≤ v₂` to the hemisphere
`x₀ ≤ 0` of the 3-sphere. -/
theorem equatorChart_mem_upper_iff (v : EuclideanSpace ℝ (Fin 3)) :
    (inner ℝ ((equatorChart v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) (EuclideanSpace.single 0 1) ≤ 0) ↔ 0 ≤ v 2 := by
  have hD := equatorChartDen_pos v
  rw [coe_equatorChart, EuclideanSpace.inner_single_right, equatorChartMap_apply_zero]
  simp only [one_mul, conj_trivial]
  rw [div_le_iff₀ hD, zero_mul]
  constructor <;> intro h <;> linarith

end Kuperberg
