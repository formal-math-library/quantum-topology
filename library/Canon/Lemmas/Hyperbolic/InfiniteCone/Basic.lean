/-
The hyperbolic cone of infinite angle.
-/
import Canon.Lemmas.Hyperbolic.ConeModel
import Mathlib.Topology.MetricSpace.Basic

/-!
# The cone of infinite angle

The cone over a geodesic of hyperbolic 3-space in which the angle about the axis runs over all real
numbers: the completion of the universal cover of the complement of a geodesic.  A point is given
by its distance `r` from the axis, its angle `θ`, which is `0` on the axis, and its height `ζ`.

## Main definitions

* `Hyperbolic.InfiniteCone`, a metric space, with `InfiniteCone.ofPolar`.
* `Hyperbolic.InfiniteCone.toHalfSpace`: the folding map onto hyperbolic space, isometric on
  pairs of angular distance at most `π`, so on balls that miss the axis.
-/

open Real Metric

noncomputable section

namespace Hyperbolic

/-- A point of the cone of infinite angle, in polar coordinates about the axis. -/
@[ext]
structure InfiniteCone where
  /-- The distance from the axis. -/
  rad : ℝ
  /-- The angle about the axis. -/
  ang : ℝ
  /-- The height along the axis. -/
  height : ℝ
  rad_nonneg : 0 ≤ rad
  ang_eq_zero : rad = 0 → ang = 0

namespace InfiniteCone

open ConeModel

/-- The angle between two directions at the axis. -/
def gap (θ θ' : ℝ) : ℝ :=
  min |θ - θ'| π

theorem gap_nonneg (θ θ' : ℝ) : 0 ≤ gap θ θ' :=
  le_min (abs_nonneg _) pi_pos.le

theorem gap_le_pi (θ θ' : ℝ) : gap θ θ' ≤ π :=
  min_le_right _ _

theorem gap_comm (θ θ' : ℝ) : gap θ θ' = gap θ' θ := by
  rw [gap, gap, abs_sub_comm]

theorem gap_self (θ : ℝ) : gap θ θ = 0 := by
  simp [gap, pi_pos.le]

theorem gap_triangle (a b c : ℝ) : gap a c ≤ gap a b + gap b c := by
  have h := abs_sub_le a b c
  have := pi_pos
  rcases le_total |a - b| π with h1 | h1 <;> rcases le_total |b - c| π with h2 | h2
  · rw [gap, gap, gap, min_eq_left h1, min_eq_left h2]
    exact (min_le_left _ _).trans h
  · rw [gap, gap, gap, min_eq_left h1, min_eq_right h2]
    exact (min_le_right _ _).trans (by linarith [abs_nonneg (a - b)])
  · rw [gap, gap, gap, min_eq_right h1, min_eq_left h2]
    exact (min_le_right _ _).trans (by linarith [abs_nonneg (b - c)])
  · rw [gap, gap, gap, min_eq_right h1, min_eq_right h2]
    exact (min_le_right _ _).trans (by linarith)

/-- The hyperbolic cosine of the distance of two points. -/
def coshDist (p q : InfiniteCone) : ℝ :=
  cylCosh (p.height - q.height) p.rad q.rad (gap p.ang q.ang)

theorem one_le_coshDist (p q : InfiniteCone) : 1 ≤ coshDist p q :=
  one_le_cylCosh _ p.rad_nonneg q.rad_nonneg _

theorem coshDist_comm (p q : InfiniteCone) : coshDist p q = coshDist q p := by
  rw [coshDist, coshDist, cylCosh, cylCosh, gap_comm, ← neg_sub q.height, cosh_neg]
  ring

theorem coshDist_self (p : InfiniteCone) : coshDist p p = 1 := by
  rw [coshDist, cylCosh, gap_self, cos_zero, sub_self, cosh_zero]
  nlinarith [cosh_sq p.rad]

theorem arcosh_coshDist_triangle (p q s : InfiniteCone) :
    arcosh (coshDist p s) ≤ arcosh (coshDist p q) + arcosh (coshDist q s) := by
  rcases eq_or_ne q.rad 0 with h | h
  · have e1 : coshDist p q = cylCosh (p.height - q.height) p.rad q.rad (gap p.ang s.ang) := by
      simp [coshDist, cylCosh, h]
    have e2 : coshDist q s = cylCosh (q.height - s.height) q.rad s.rad 0 := by
      simp [coshDist, cylCosh, h]
    rw [e1, e2]
    exact arcosh_cylCosh_triangle _ _ _ p.rad_nonneg q.rad_nonneg s.rad_nonneg (gap_le_pi _ _)
      pi_pos.le (gap_nonneg _ _) (gap_le_pi _ _) (by linarith)
  · exact arcosh_cylCosh_triangle _ _ _ p.rad_nonneg q.rad_nonneg s.rad_nonneg (gap_le_pi _ _)
      (gap_le_pi _ _) (gap_nonneg _ _) (gap_le_pi _ _) (gap_triangle _ _ _)

theorem eq_of_coshDist_eq_one {p q : InfiniteCone} (h : coshDist p q = 1) : p = q := by
  rw [coshDist, cylCosh] at h
  have h1 := one_le_cosh (p.height - q.height)
  have h2 := one_le_cosh (p.rad - q.rad)
  have hp : 0 ≤ sinh p.rad := sinh_nonneg_iff.2 p.rad_nonneg
  have hq : 0 ≤ sinh q.rad := sinh_nonneg_iff.2 q.rad_nonneg
  have h3 := cos_le_one (gap p.ang q.ang)
  have hc : 0 < cosh p.rad * cosh q.rad := mul_pos (cosh_pos _) (cosh_pos _)
  have e1 := mul_nonneg (sub_nonneg.2 h1) hc.le
  have e2 := mul_nonneg (mul_nonneg hp hq) (sub_nonneg.2 h3)
  rw [cosh_sub p.rad] at h2
  have hA : (cosh (p.height - q.height) - 1) * (cosh p.rad * cosh q.rad) = 0 := by linarith
  have hB : sinh p.rad * sinh q.rad * (1 - cos (gap p.ang q.ang)) = 0 := by linarith
  have hC : cosh (p.rad - q.rad) = 1 := by rw [cosh_sub p.rad]; linarith
  have hr : p.rad = q.rad := sub_eq_zero.1 (eq_zero_of_cosh_eq_one hC)
  have hh : p.height = q.height := by
    rcases mul_eq_zero.1 hA with h | h
    · exact sub_eq_zero.1 (eq_zero_of_cosh_eq_one (sub_eq_zero.1 h))
    · exact absurd h hc.ne'
  refine InfiniteCone.ext hr ?_ hh
  rcases mul_eq_zero.1 hB with h | h
  · have : p.rad = 0 := by
      rcases mul_eq_zero.1 h with h | h
      · exact sinh_eq_zero.1 h
      · rw [hr]; exact sinh_eq_zero.1 h
    rw [p.ang_eq_zero this, q.ang_eq_zero (hr ▸ this)]
  · have hg : gap p.ang q.ang = 0 :=
      (cos_eq_one_iff_of_lt_of_lt (by linarith [gap_nonneg p.ang q.ang, pi_pos])
        (by linarith [gap_le_pi p.ang q.ang, pi_pos])).1 (by linarith)
    rcases min_choice |p.ang - q.ang| π with h' | h'
    · exact sub_eq_zero.1 (abs_eq_zero.1 (h' ▸ hg))
    · exact absurd (h' ▸ hg) pi_pos.ne'

instance : MetricSpace InfiniteCone where
  dist p q := arcosh (coshDist p q)
  dist_self p := by rw [coshDist_self, arcosh_zero]
  dist_comm p q := by rw [coshDist_comm]
  dist_triangle := arcosh_coshDist_triangle
  eq_of_dist_eq_zero {p q} h :=
    eq_of_coshDist_eq_one ((arcosh_eq_zero_iff (one_le_coshDist p q)).1 h)

theorem dist_def (p q : InfiniteCone) : dist p q = arcosh (coshDist p q) :=
  rfl

theorem cosh_dist (p q : InfiniteCone) : cosh (dist p q) = coshDist p q :=
  cosh_arcosh (one_le_coshDist p q)

/-- The point with given polar coordinates. -/
def ofPolar (r θ ζ : ℝ) (hr : 0 ≤ r) : InfiniteCone :=
  ⟨r, if r = 0 then 0 else θ, ζ, hr, fun h => if_pos h⟩

theorem ofPolar_rad_ang_height (p : InfiniteCone) :
    ofPolar p.rad p.ang p.height p.rad_nonneg = p := by
  refine InfiniteCone.ext rfl ?_ rfl
  by_cases h : p.rad = 0
  · simp [ofPolar, h, p.ang_eq_zero h]
  · simp [ofPolar, h]

/-- The hyperbolic cosine of the distance in polar coordinates. -/
theorem cosh_dist_ofPolar {r r' : ℝ} (θ θ' ζ ζ' : ℝ) (hr : 0 ≤ r) (hr' : 0 ≤ r') :
    cosh (dist (ofPolar r θ ζ hr) (ofPolar r' θ' ζ' hr')) =
      cylCosh (ζ - ζ') r r' (gap θ θ') := by
  rw [cosh_dist, coshDist]
  rcases eq_or_ne r 0 with rfl | h
  · simp [ofPolar, cylCosh]
  rcases eq_or_ne r' 0 with rfl | h'
  · simp [ofPolar, cylCosh]
  simp [ofPolar, h, h']

/-- The folding map onto hyperbolic space. -/
def toHalfSpace (p : InfiniteCone) : UpperHalfSpace :=
  fermiPolar p.rad p.ang p.height

/-- The folding map does not increase distances. -/
theorem dist_toHalfSpace_le (p q : InfiniteCone) :
    dist (toHalfSpace p) (toHalfSpace q) ≤ dist p q := by
  rw [toHalfSpace, toHalfSpace, dist_fermiPolar, dist_def, coshDist]
  have hp := p.rad_nonneg
  have hq := q.rad_nonneg
  refine (arcosh_le_arcosh (lt_of_lt_of_le one_pos (one_le_cylCosh _ hp hq _))
    (lt_of_lt_of_le one_pos (one_le_cylCosh _ hp hq _))).2 ?_
  rcases le_total |p.ang - q.ang| π with h | h
  · rw [gap, min_eq_left h, cylCosh, cylCosh, cos_abs]
  · rw [gap, min_eq_right h, cylCosh, cylCosh, cos_pi]
    nlinarith [neg_one_le_cos (p.ang - q.ang),
      mul_nonneg (sinh_nonneg_iff.2 hp) (sinh_nonneg_iff.2 hq)]

/-- The folding map keeps the distance of points whose angles differ by at most `π`. -/
theorem dist_toHalfSpace_of_abs_le {p q : InfiniteCone} (h : |p.ang - q.ang| ≤ π) :
    dist (toHalfSpace p) (toHalfSpace q) = dist p q := by
  rw [toHalfSpace, toHalfSpace, dist_fermiPolar, dist_def, coshDist, gap, min_eq_left h, cylCosh,
    cylCosh, cos_abs]

/-- A point nearer than `rad x` to `x` has an angle within `π / 2` of that of `x`. -/
theorem abs_ang_sub_lt {x p : InfiniteCone} (h : dist p x < x.rad) :
    |p.ang - x.ang| < π / 2 := by
  by_contra hge
  have hc : cos (gap p.ang x.ang) ≤ 0 :=
    cos_nonpos_of_pi_div_two_le_of_le (le_min (not_lt.1 hge) (by linarith [pi_pos]))
      (by linarith [gap_le_pi p.ang x.ang, pi_pos])
  have h1 : cosh (dist p x) < cosh x.rad := cosh_lt_cosh.2 <| by
    rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg x.rad_nonneg]
  rw [cosh_dist, coshDist, cylCosh] at h1
  have h2 := mul_le_mul (one_le_cosh (p.height - x.height)) (one_le_cosh p.rad) zero_le_one
    (cosh_pos _).le
  rw [one_mul] at h2
  nlinarith [mul_le_mul_of_nonneg_right h2 (cosh_pos x.rad).le,
    mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (sinh_nonneg_iff.2 p.rad_nonneg) (sinh_nonneg_iff.2 x.rad_nonneg)) hc]

/-- On a ball that misses the axis the folding map is an isometry. -/
theorem dist_toHalfSpace_of_mem_ball {x p q : InfiniteCone} {ρ : ℝ} (hρ : ρ ≤ x.rad)
    (hp : p ∈ ball x ρ) (hq : q ∈ ball x ρ) :
    dist (toHalfSpace p) (toHalfSpace q) = dist p q := by
  refine dist_toHalfSpace_of_abs_le ?_
  have h1 := abs_ang_sub_lt ((mem_ball.1 hp).trans_le hρ)
  have h2 := abs_ang_sub_lt ((mem_ball.1 hq).trans_le hρ)
  calc |p.ang - q.ang| ≤ |p.ang - x.ang| + |q.ang - x.ang| := by
        rw [abs_sub_comm q.ang]; exact abs_sub_le _ _ _
    _ ≤ π := by linarith

end InfiniteCone

end Hyperbolic
