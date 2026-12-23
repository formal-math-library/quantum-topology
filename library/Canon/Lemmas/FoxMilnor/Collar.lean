/-
A collar of variable width of the unit sphere in the unit ball, away from a closed set.
-/
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Squeezing a collar of the unit sphere away from a closed set

Let `D` be a closed subset of the closed unit ball of a real normed space `V`.  The part of the
unit sphere outside `D` has, in the ball minus `D`, a collar along the radii whose width varies
with the direction: `FoxMilnor.collar D`.  The map `FoxMilnor.squeeze D` is a continuous map of
the ball minus `D` to itself that fixes the unit sphere and projects the collar radially onto
the sphere.

## Main definitions

* `FoxMilnor.dir z`: the direction of `z`, the unit vector `z / ‖z‖` when `‖z‖ ≥ 1/2`.
* `FoxMilnor.width D z`: the width of the collar in the direction of `z`.
* `FoxMilnor.squeeze D`: the squeezing map.
* `FoxMilnor.collar D`: the collar.
-/

open Metric Set

namespace FoxMilnor

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The direction of a vector `z`: the vector `z / max ‖z‖ (1/2)`, which is the unit vector
`z / ‖z‖` as soon as `‖z‖ ≥ 1/2`. -/
noncomputable def dir (z : V) : V :=
  (max ‖z‖ (1 / 2))⁻¹ • z

/-- The direction depends continuously on the vector. -/
theorem continuous_dir : Continuous (dir : V → V) := by
  unfold dir
  refine Continuous.smul (Continuous.inv₀ (continuous_norm.max continuous_const) fun z => ?_)
    continuous_id
  have : (0 : ℝ) < max ‖z‖ (1 / 2) := lt_max_of_lt_right (by norm_num)
  exact this.ne'

/-- The direction of a vector of norm at least `1/2` is `z / ‖z‖`. -/
theorem dir_eq {z : V} (hz : 1 / 2 ≤ ‖z‖) : dir z = ‖z‖⁻¹ • z := by
  rw [dir, max_eq_left hz]

/-- The direction of a vector of norm at least `1/2` is a unit vector. -/
theorem norm_dir {z : V} (hz : 1 / 2 ≤ ‖z‖) : ‖dir z‖ = 1 := by
  have h0 : ‖z‖ ≠ 0 := by linarith
  rw [dir_eq hz, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]

/-- A vector of norm at least `1/2` is its norm times its direction. -/
theorem norm_smul_dir {z : V} (hz : 1 / 2 ≤ ‖z‖) : ‖z‖ • dir z = z := by
  have h0 : ‖z‖ ≠ 0 := by linarith
  rw [dir_eq hz, smul_smul, mul_inv_cancel₀ h0, one_smul]

/-- A unit vector is its own direction. -/
theorem dir_of_norm_eq_one {z : V} (hz : ‖z‖ = 1) : dir z = z := by
  rw [dir_eq (by rw [hz]; norm_num), hz, inv_one, one_smul]

/-- The vectors `s • dir z` with `s ≥ 1/2` all have the direction of `z`, when `‖z‖ ≥ 1/2`. -/
theorem dir_smul_dir {z : V} (hz : 1 / 2 ≤ ‖z‖) {s : ℝ} (hs : 1 / 2 ≤ s) :
    dir (s • dir z) = dir z := by
  have hs0 : 0 ≤ s := by linarith
  have hn : ‖s • dir z‖ = s := by
    rw [norm_smul, norm_dir hz, mul_one, Real.norm_of_nonneg hs0]
  rw [dir_eq (by rw [hn]; exact hs), hn, smul_smul, inv_mul_cancel₀ (by linarith), one_smul]

/-- The norm of `s • dir z` is `s`, when `‖z‖ ≥ 1/2` and `s ≥ 0`. -/
theorem norm_smul_dir_eq {z : V} (hz : 1 / 2 ≤ ‖z‖) {s : ℝ} (hs : 0 ≤ s) :
    ‖s • dir z‖ = s := by
  rw [norm_smul, norm_dir hz, mul_one, Real.norm_of_nonneg hs]

/-- The width of the collar of the unit sphere away from `D` in the direction of `z`: half the
distance from the unit vector `dir z` to `D`, cut off at `1/2`. -/
noncomputable def width (D : Set V) (z : V) : ℝ :=
  min (1 / 2) (infDist (dir z) D / 2)

/-- The width depends continuously on the vector. -/
theorem continuous_width (D : Set V) : Continuous (width D) :=
  continuous_const.min (((continuous_infDist_pt D).comp continuous_dir).div_const 2)

/-- The width is nonnegative. -/
theorem width_nonneg (D : Set V) (z : V) : 0 ≤ width D z :=
  le_min (by norm_num) (div_nonneg infDist_nonneg (by norm_num))

/-- The width is at most `1/2`. -/
theorem width_le_half (D : Set V) (z : V) : width D z ≤ 1 / 2 :=
  min_le_left _ _

/-- The width is positive in the directions that avoid the closed nonempty set `D`. -/
theorem width_pos {D : Set V} (hD : IsClosed D) (hne : D.Nonempty) {z : V} (hz : dir z ∉ D) :
    0 < width D z :=
  lt_min (by norm_num) (div_pos ((hD.notMem_iff_infDist_pos hne).1 hz) (by norm_num))

/-- The width in the direction of `s • dir z`, `s ≥ 1/2`, is the width in the direction of
`z`. -/
theorem width_smul_dir (D : Set V) {z : V} (hz : 1 / 2 ≤ ‖z‖) {s : ℝ} (hs : 1 / 2 ≤ s) :
    width D (s • dir z) = width D z := by
  rw [width, width, dir_smul_dir hz hs]

/-- A point on the ray of `z` at distance less than twice the width from the unit sphere does not
lie in `D`. -/
theorem smul_dir_notMem {D : Set V} {z : V} (hz : 1 / 2 ≤ ‖z‖) {s : ℝ}
    (hs : |1 - s| < 2 * width D z) : s • dir z ∉ D := by
  intro hmem
  have h1 : infDist (dir z) D ≤ dist (dir z) (s • dir z) := infDist_le_dist_of_mem hmem
  have h2 : dist (dir z) (s • dir z) = |1 - s| := by
    rw [dist_eq_norm]
    have : dir z - s • dir z = (1 - s) • dir z := by rw [sub_smul, one_smul]
    rw [this, norm_smul, norm_dir hz, mul_one, Real.norm_eq_abs]
  have h3 : 2 * width D z ≤ infDist (dir z) D := by
    have := min_le_right (1 / 2 : ℝ) (infDist (dir z) D / 2)
    unfold width
    linarith
  linarith

/-- The radius to which the squeezing map moves a point `z`: it is `‖z‖` for
`‖z‖ ≤ 1 - width D z`, it is `1` for `‖z‖ ≥ 1 - width D z / 2`, and it interpolates linearly in
between. -/
noncomputable def squeezeRadius (D : Set V) (z : V) : ℝ :=
  min 1 (max (max ‖z‖ (1 / 2)) (2 * ‖z‖ - 1 + width D z))

/-- The squeezing map of the unit ball away from `D`: it moves each point along its ray, fixes
the points at distance at least `width` from the unit sphere, and sends the points at distance
at most half the width to the unit sphere. -/
noncomputable def squeeze (D : Set V) (z : V) : V :=
  squeezeRadius D z • dir z

/-- The squeezing map is continuous. -/
theorem continuous_squeeze (D : Set V) : Continuous (squeeze D) := by
  unfold squeeze squeezeRadius
  exact (continuous_const.min ((continuous_norm.max continuous_const).max
    (((continuous_const.mul continuous_norm).sub continuous_const).add
      (continuous_width D)))).smul continuous_dir

/-- The squeezing map fixes the points of norm at most `1/2`. -/
theorem squeeze_of_norm_le_half (D : Set V) {z : V} (hz : ‖z‖ ≤ 1 / 2) : squeeze D z = z := by
  have hw := width_le_half D z
  have h1 : squeezeRadius D z = 1 / 2 := by
    unfold squeezeRadius
    rw [max_eq_right hz, max_eq_left (by linarith), min_eq_right (by norm_num)]
  rw [squeeze, h1, dir, max_eq_right hz, smul_smul]
  norm_num

/-- The squeezing radius lies between the norm and `1`. -/
theorem norm_le_squeezeRadius (D : Set V) {z : V} (hz : ‖z‖ ≤ 1) : ‖z‖ ≤ squeezeRadius D z :=
  le_min hz (le_max_of_le_left (le_max_left _ _))

/-- The squeezing radius is at most `1`. -/
theorem squeezeRadius_le_one (D : Set V) (z : V) : squeezeRadius D z ≤ 1 :=
  min_le_left _ _

/-- The squeezing map sends the unit ball to itself. -/
theorem norm_squeeze_le (D : Set V) {z : V} (hz : ‖z‖ ≤ 1) : ‖squeeze D z‖ ≤ 1 := by
  rcases le_total ‖z‖ (1 / 2) with h | h
  · rw [squeeze_of_norm_le_half D h]
    exact hz
  · rw [squeeze, norm_smul_dir_eq h ((norm_nonneg z).trans (norm_le_squeezeRadius D hz))]
    exact squeezeRadius_le_one D z

/-- The squeezing map sends the complement of `D` in the unit ball to itself. -/
theorem squeeze_notMem {D : Set V} {z : V} (hz : ‖z‖ ≤ 1) (hzD : z ∉ D) : squeeze D z ∉ D := by
  rcases le_total ‖z‖ (1 - width D z) with h | h
  · -- the point is not moved
    rcases le_total ‖z‖ (1 / 2) with h2 | h2
    · rwa [squeeze_of_norm_le_half D h2]
    · have h1 : squeezeRadius D z = ‖z‖ := by
        unfold squeezeRadius
        rw [max_eq_left h2, max_eq_left (by linarith), min_eq_right hz]
      rwa [squeeze, h1, norm_smul_dir h2]
  · have hw := width_le_half D z
    have h2 : 1 / 2 ≤ ‖z‖ := by linarith
    have h3 := norm_le_squeezeRadius D hz
    have h4 := squeezeRadius_le_one D z
    rcases eq_or_lt_of_le h with h5 | h5
    · have h1 : squeezeRadius D z = ‖z‖ := by
        unfold squeezeRadius
        rw [max_eq_left h2, max_eq_left (by linarith), min_eq_right hz]
      rwa [squeeze, h1, norm_smul_dir h2]
    · refine smul_dir_notMem h2 ?_
      rw [abs_of_nonneg (by linarith)]
      have := width_nonneg D z
      linarith

/-- The squeezing map fixes the unit sphere. -/
theorem squeeze_of_norm_eq_one (D : Set V) {z : V} (hz : ‖z‖ = 1) : squeeze D z = z := by
  have hw := width_nonneg D z
  have h1 : squeezeRadius D z = 1 := by
    unfold squeezeRadius
    rw [hz]
    exact min_eq_left (le_max_of_le_left (le_max_left _ _))
  rw [squeeze, h1, one_smul, dir_of_norm_eq_one hz]

/-- The collar of the unit sphere in the unit ball away from `D`: the points of the ball at
distance less than half the width from the sphere. -/
def collar (D : Set V) : Set V :=
  {z | 1 - width D z / 2 < ‖z‖ ∧ ‖z‖ ≤ 1}

/-- The points of the collar have norm greater than `1/2`. -/
theorem half_lt_norm_of_mem_collar {D : Set V} {z : V} (hz : z ∈ collar D) : 1 / 2 < ‖z‖ := by
  have := width_le_half D z
  have := hz.1
  linarith

/-- The width is positive at the points of the collar. -/
theorem width_pos_of_mem_collar {D : Set V} {z : V} (hz : z ∈ collar D) : 0 < width D z := by
  have := hz.1
  have := hz.2
  linarith

/-- The collar is disjoint from `D`. -/
theorem notMem_of_mem_collar {D : Set V} {z : V} (hz : z ∈ collar D) : z ∉ D := by
  have h2 := (half_lt_norm_of_mem_collar hz).le
  have hw := width_pos_of_mem_collar hz
  rw [← norm_smul_dir h2]
  refine smul_dir_notMem h2 ?_
  rw [abs_of_nonneg (by linarith [hz.2])]
  linarith [hz.1]

/-- The unit vectors outside the closed nonempty set `D` lie in the collar. -/
theorem mem_collar_of_norm_eq_one {D : Set V} (hD : IsClosed D) (hne : D.Nonempty) {z : V}
    (hz : ‖z‖ = 1) (hzD : z ∉ D) : z ∈ collar D := by
  have hw : 0 < width D z := width_pos hD hne (by rwa [dir_of_norm_eq_one hz])
  exact ⟨by rw [hz]; linarith, hz.le⟩

/-- The squeezing map projects the collar radially onto the unit sphere. -/
theorem squeeze_of_mem_collar {D : Set V} {z : V} (hz : z ∈ collar D) : squeeze D z = dir z := by
  have h1 : squeezeRadius D z = 1 := by
    unfold squeezeRadius
    refine min_eq_left (le_max_of_le_right ?_)
    linarith [hz.1]
  rw [squeeze, h1, one_smul]

/-- The collar contains, with each of its points, the part of its ray between the point and the
unit sphere. -/
theorem smul_dir_mem_collar {D : Set V} {z : V} (hz : z ∈ collar D) {s : ℝ} (hs : ‖z‖ ≤ s)
    (hs1 : s ≤ 1) : s • dir z ∈ collar D := by
  have h2 := (half_lt_norm_of_mem_collar hz).le
  have hs2 : 1 / 2 ≤ s := h2.trans hs
  have hn : ‖s • dir z‖ = s := norm_smul_dir_eq h2 (by linarith)
  refine ⟨?_, by rw [hn]; exact hs1⟩
  rw [hn, width_smul_dir D h2 hs2]
  linarith [hz.1]

/-- The collar is open in the unit ball. -/
theorem isOpen_collar_aux (D : Set V) : IsOpen {z : V | 1 - width D z / 2 < ‖z‖} :=
  isOpen_lt (continuous_const.sub ((continuous_width D).div_const 2)) continuous_norm

end FoxMilnor
