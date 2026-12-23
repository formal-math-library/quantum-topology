/-
Geodesic spaces with the four-point condition are CAT(0); the tripod.
-/
import Canon.Lemmas.Geometry.Metric.CornerCATZero
import Canon.Lemmas.Geometry.Metric.Tripod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Trees are CAT(0)

A metric space satisfies the four-point condition when the largest two of the three sums of
distances of opposite pairs among four points agree; metric trees do.  A geodesic metric space
with this condition is CAT(0).  The star with three infinite legs is the example.

## Main results

* `EMetric.isCATZero_of_fourPoint`: geodesic spaces with the four-point condition are CAT(0).
* `EMetric.Tripod.isCATZero`: the tripod is CAT(0).
-/

open Set

namespace EMetric

section FourPoint

variable {X : Type*} [MetricSpace X]

/-- The comparison inequality at a common corner of two sides. -/
theorem dist_le_of_fourPoint
    (h4 : ∀ a b c e : X,
      dist a b + dist c e ≤ max (dist a c + dist b e) (dist a e + dist b c))
    {α β : ℝ → X} {b c : ℝ} {x y z : X} (hα : IsGeodesic α c x y) (hβ : IsGeodesic β b x z)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {x' y' z' : F}
    (hy : dist x' y' = c) (hz : dist x' z' = b) (hyz : dist y' z' = dist y z)
    {s t : ℝ} (hs : s ∈ Icc 0 c) (ht : t ∈ Icc 0 b) :
    dist (α s) (β t) ≤
      dist (AffineMap.lineMap (k := ℝ) x' y' (s / c))
          (AffineMap.lineMap (k := ℝ) x' z' (t / b)) := by
  obtain ⟨hxp, hpy, hxy⟩ := hα.dist_ends hs
  obtain ⟨hxq, hqz, hxz⟩ := hβ.dist_ends ht
  set p := α s
  set q := β t
  set a := dist y z
  set P := AffineMap.lineMap (k := ℝ) x' y' (s / c)
  set Q := AffineMap.lineMap (k := ℝ) x' z' (t / b)
  have hP : dist P x' = s := by
    rw [dist_lineMap_left, hy, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hs.1 hα.1)]
    rcases eq_or_lt_of_le hα.1 with hc | hc
    · obtain rfl : s = 0 := le_antisymm (hc ▸ hs.2) hs.1
      simp
    · rw [div_mul_cancel₀ _ hc.ne']
  have hQ : dist Q x' = t := by
    rw [dist_lineMap_left, hz, Real.norm_eq_abs, abs_of_nonneg (div_nonneg ht.1 hβ.1)]
    rcases eq_or_lt_of_le hβ.1 with hb | hb
    · obtain rfl : t = 0 := le_antisymm (hb ▸ ht.2) ht.1
      simp
    · rw [div_mul_cancel₀ _ hb.ne']
  have habs : |s - t| ≤ dist P Q := by
    rw [← hP, ← hQ]
    exact abs_dist_sub_le P Q x'
  have h1 := h4 p z x y
  rw [dist_comm p x, hxp, dist_comm z y, hpy, hxy, dist_comm z x, hxz] at h1
  have h2 := h4 p q x z
  rw [dist_comm p x, hxp, hqz, hxz, dist_comm q x, hxq] at h2
  have hmax : dist p q ≤ |s - t| ∨ (dist p q ≤ s + t + a - c - b ∧ |s - t| < s + t + a -
      c - b) := by
    rcases le_max_iff.1 h2 with h | h
    · exact Or.inl (by linarith [le_abs_self (s - t)])
    · rcases le_max_iff.1 h1 with h' | h'
      · by_cases hc : dist p q ≤ |s - t|
        · exact Or.inl hc
        · exact Or.inr ⟨by linarith, lt_of_lt_of_le (not_le.1 hc) (by linarith)⟩
      · exact Or.inl (by linarith [neg_le_abs (s - t)])
  rcases hmax with h | ⟨h, hlt⟩
  · exact h.trans habs
  have hlt' := abs_lt.1 hlt
  -- `g` is the length of the common part of the two sides
  set g := (b + c - a) / 2 with hg
  have hg0 : 0 ≤ g := by
    have := dist_triangle y' x' z'
    rw [dist_comm y' x', hy, hz, hyz] at this
    rw [hg]; linarith
  have hgs : g < s := by rw [hg]; linarith
  have hgt : g < t := by rw [hg]; linarith
  have hc : 0 < c := by linarith [hs.2]
  have hb : 0 < b := by linarith [ht.2]
  have hsq : dist P Q ^ 2 =
      s ^ 2 + t ^ 2 - s * t / (b * c) * (c ^ 2 + b ^ 2 - a ^ 2) := by
    have e : P - Q = (s / c) • (y' - x') - (t / b) • (z' - x') := by
      simp only [P, Q, AffineMap.lineMap_apply_module']
      abel
    have ea : a ^ 2 = c ^ 2 + b ^ 2 - 2 * @inner ℝ F _ (y' - x') (z' - x') := by
      rw [← hyz, ← hy, ← hz, dist_eq_norm, dist_eq_norm', dist_eq_norm',
        show y' - z' = (y' - x') - (z' - x') by abel, norm_sub_sq_real]
      ring
    rw [dist_eq_norm, e, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
      real_inner_smul_right, ea, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs, ← dist_eq_norm' x' y', ← dist_eq_norm' x' z', hy, hz]
    field_simp
    ring
  have key : (s + t - 2 * g) ^ 2 ≤ dist P Q ^ 2 := by
    have hpos : 0 ≤ b * (c - s) * (t - g) + s * (b - t) * (c - g) :=
      add_nonneg (mul_nonneg (mul_nonneg hb.le (by linarith [hs.2])) (by linarith))
        (mul_nonneg (mul_nonneg hs.1 (by linarith [ht.2])) (by linarith [hs.2]))
    have ha : a = b + c - 2 * g := by rw [hg]; ring
    have e : dist P Q ^ 2 - (s + t - 2 * g) ^ 2 =
        4 * g * (b * (c - s) * (t - g) + s * (b - t) * (c - g)) / (b * c) := by
      rw [hsq, ha]
      field_simp
      ring
    have : 0 ≤ 4 * g * (b * (c - s) * (t - g) + s * (b - t) * (c - g)) / (b * c) := by positivity
    linarith
  refine h.trans ?_
  rw [show s + t + a - c - b = s + t - 2 * g by rw [hg]; ring]
  exact le_of_pow_le_pow_left₀ two_ne_zero dist_nonneg key

/-- **A geodesic metric space with the four-point condition is CAT(0).** -/
theorem isCATZero_of_fourPoint
    (hgeo : ∀ x y : X, ∃ (γ : ℝ → X) (L : ℝ), IsGeodesic γ L x y)
    (h4 : ∀ a b c e : X,
      dist a b + dist c e ≤ max (dist a c + dist b e) (dist a e + dist b c)) :
    IsCATZero X :=
  isCATZero_of_corner hgeo fun hα hβ _ _ _ hy hz hyz _ _ hs ht =>
    dist_le_of_fourPoint h4 hα hβ hy hz hyz hs ht

end FourPoint

namespace Tripod

/-- **The tripod is CAT(0).** -/
theorem isCATZero : IsCATZero Tripod :=
  isCATZero_of_fourPoint exists_isGeodesic fourPoint

end Tripod

end EMetric
