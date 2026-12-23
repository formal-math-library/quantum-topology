/-
The tripod with its path metric.
-/
import Canon.Geometry.Metric.SlimTriangles
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Tactic.Linarith

/-!
# The tripod

The star with three infinite legs is the simplest metric tree that branches: its geodesics join
the legs through the centre, and of any four points the largest two of the three sums of
distances of opposite pairs agree.

## Main definitions

* `EMetric.Tripod`: the star with three infinite legs and its path metric.
-/

open Set

namespace EMetric

/-- The star with three infinite legs: the points of the non-negative orthant of `ℝ³` on the
axes, with the path metric, which is that of the sum of absolute values. -/
abbrev Tripod : Type :=
  {p : PiLp 1 (fun _ : Fin 3 => ℝ) // ∃ (i : Fin 3) (r : ℝ), 0 ≤ r ∧ p = PiLp.single 1 i r}

namespace Tripod

/-- The point at distance `r` from the centre on the leg `i`, the centre for `r ≤ 0`. -/
noncomputable def point (i : Fin 3) (r : ℝ) : Tripod :=
  ⟨PiLp.single 1 i (max r 0), i, max r 0, le_max_right r 0, rfl⟩

/-- Every point is a `point`. -/
theorem exists_eq_point (p : Tripod) : ∃ i r, 0 ≤ r ∧ p = point i r := by
  obtain ⟨i, r, hr, h⟩ := p.2
  exact ⟨i, r, hr, Subtype.ext (by simp [point, h, max_eq_left hr])⟩

/-- The distance: along a leg, or through the centre. -/
theorem dist_point {i j : Fin 3} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dist (point i r) (point j s) = if i = j then |r - s| else r + s := by
  rw [Subtype.dist_eq, PiLp.dist_eq_sum (by norm_num)]
  simp only [ENNReal.toReal_one, Real.rpow_one, div_one, point, max_eq_left hr, max_eq_left hs,
    Fin.sum_univ_three, Real.dist_eq]
  fin_cases i <;> fin_cases j <;> simp [abs_of_nonneg hr, abs_of_nonneg hs]
  all_goals ring

/-- Half of how much the path between two points through the centre overshoots. -/
noncomputable def overlap (p q : Tripod) : ℝ :=
  (dist p (point 0 0) + dist q (point 0 0) - dist p q) / 2

/-- The overlap is the common part of the paths from the centre. -/
theorem overlap_point {i j : Fin 3} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    overlap (point i r) (point j s) = if i = j then min r s else 0 := by
  rw [overlap, dist_point hr hs, dist_point hr le_rfl, dist_point hs le_rfl]
  simp only [sub_zero, add_zero, abs_of_nonneg hr, abs_of_nonneg hs, ite_self]
  split_ifs
  · rcases le_total r s with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
  · ring

/-- The overlap is symmetric. -/
theorem overlap_comm (p q : Tripod) : overlap p q = overlap q p := by
  rw [overlap, overlap, dist_comm p q]; ring

/-- Of the three overlaps of three points none is below both others. -/
theorem min_overlap_le (p q r : Tripod) : min (overlap p q) (overlap q r) ≤ overlap p r := by
  obtain ⟨i, u, hu, rfl⟩ := exists_eq_point p
  obtain ⟨j, v, hv, rfl⟩ := exists_eq_point q
  obtain ⟨k, w, hw, rfl⟩ := exists_eq_point r
  rw [overlap_point hu hv, overlap_point hv hw, overlap_point hu hw]
  by_cases hij : i = j <;> by_cases hjk : j = k
  · subst hij hjk
    simp only [if_true]
    exact le_min ((min_le_left _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_right _ _))
  · subst hij
    simp [hjk]
  · subst hjk
    simp [hij]
  · simp only [hij, hjk, if_false]
    split_ifs <;> simp [hu, hw]

/-- The tripod satisfies the four-point condition. -/
theorem fourPoint (a b c e : Tripod) :
    dist a b + dist c e ≤ max (dist a c + dist b e) (dist a e + dist b c) := by
  have d : ∀ p q : Tripod,
      dist p q = dist p (point 0 0) + dist q (point 0 0) - 2 * overlap p q := fun p q => by
    rw [overlap]; ring
  have h1 := min_overlap_le a c b
  have h2 := min_overlap_le c a e
  have h3 := min_overlap_le a e b
  have h4 := min_overlap_le c b e
  rw [overlap_comm c b] at h1
  rw [overlap_comm c a] at h2
  rw [overlap_comm e b] at h3
  rw [overlap_comm c b] at h4
  rw [d a b, d c e, d a c, d b e, d a e, d b c, le_max_iff]
  rcases min_le_iff.1 h1 with k1 | k1 <;> rcases min_le_iff.1 h2 with k2 | k2 <;>
    rcases min_le_iff.1 h3 with k3 | k3 <;> rcases min_le_iff.1 h4 with k4 | k4 <;>
    rcases le_total (overlap a c) (overlap b c) with l1 | l1 <;>
    rcases le_total (overlap a e) (overlap b e) with l2 | l2 <;>
    first
      | (left; linarith)
      | (right; linarith)

/-- Any two points of the tripod are joined by a geodesic. -/
theorem exists_isGeodesic (x y : Tripod) : ∃ (γ : ℝ → Tripod) (L : ℝ), IsGeodesic γ L x y := by
  obtain ⟨i, r, hr, rfl⟩ := exists_eq_point x
  obtain ⟨j, s, hs, rfl⟩ := exists_eq_point y
  by_cases hij : i = j
  · subst hij
    refine ⟨fun t => if r ≤ s then point i (r + t) else point i (r - t), |r - s|, abs_nonneg _,
      by simp, ?_, fun u hu v hv => ?_⟩
    · split_ifs with h
      · rw [abs_of_nonpos (by linarith)]; simp
      · rw [abs_of_nonneg (by linarith)]; simp
    · rw [edist_dist]
      congr 1
      split_ifs with h
      · rw [abs_of_nonpos (by linarith)] at hu hv
        rw [dist_point (by linarith [hu.1]) (by linarith [hv.1]), if_pos rfl]
        congr 1; ring
      · rw [abs_of_nonneg (by linarith)] at hu hv
        rw [dist_point (by linarith [hu.2]) (by linarith [hv.2]), if_pos rfl, abs_sub_comm u v]
        congr 1; ring
  · refine ⟨fun t => if t ≤ r then point i (r - t) else point j (t - r), r + s, by positivity,
      by simp [hr], ?_, fun u hu v hv => ?_⟩
    · dsimp only
      split_ifs with h
      · have : s = 0 := by linarith
        subst this
        apply dist_eq_zero.1
        simp only [add_zero, sub_self]
        rw [dist_point le_rfl le_rfl]
        simp
      · simp
    · rw [edist_dist]
      congr 1
      dsimp only
      split_ifs with h h' h'
      · rw [dist_point (by linarith) (by linarith), if_pos rfl, abs_sub_comm u v]
        congr 1; ring
      · rw [dist_point (by linarith) (by linarith), if_neg hij, abs_of_nonpos (by linarith)]
        ring
      · rw [dist_point (by linarith) (by linarith), if_neg (Ne.symm hij),
          abs_of_nonneg (by linarith)]
        ring
      · rw [dist_point (by linarith) (by linarith), if_pos rfl]
        congr 1; ring

/-- The leg from the centre to the point at distance `2` of the leg `i + 1`, preceded by the one
of the leg `i`, is a geodesic. -/
theorem isGeodesic_side (i : Fin 3) :
    IsGeodesic (fun t => if t ≤ 1 then point i (1 - t) else point (i + 1) (t - 1)) 2 (point i 1)
      (point (i + 1) 1) := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun u hu v hv => ?_⟩
  have hne : i ≠ i + 1 := by fin_cases i <;> decide
  rw [edist_dist]
  congr 1
  dsimp only
  split_ifs with h h' h'
  · rw [dist_point (by linarith) (by linarith), if_pos rfl, abs_sub_comm u v]
    congr 1; ring
  · rw [dist_point (by linarith) (by linarith), if_neg hne, abs_of_nonpos (by linarith)]
    ring
  · rw [dist_point (by linarith) (by linarith), if_neg hne.symm, abs_of_nonneg (by linarith)]
    ring
  · rw [dist_point (by linarith) (by linarith), if_pos rfl]
    congr 1; ring

end Tripod

end EMetric
