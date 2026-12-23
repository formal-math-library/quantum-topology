/-
From the midpoint inequality on the whole space to the comparison inequality.
-/
import Canon.Lemmas.Geometry.CATZero.Midpoint
import Canon.Lemmas.Geometry.Metric.CornerCATZero
import Mathlib.Tactic.FieldSimp

/-!
# The midpoint inequality implies CAT(0)

A geodesic metric space with the inequality of Bruhat and Tits at the midpoints satisfies the
comparison inequality for geodesic triangles.

## Main results

* `Metric.IsCATZeroSet.sq_dist_le_of_isGeodesic`: two sides with a common corner.
* `Metric.IsCATZeroSet.isCATZero`: the space is CAT(0).
-/

open Set

namespace Metric

/-- Two points of two sides with a common corner are no further apart than in the plane. -/
theorem IsCATZeroSet.sq_dist_le_of_isGeodesic {X : Type*} [MetricSpace X]
    (h : IsCATZeroSet (univ : Set X)) {α β : ℝ → X} {b c u v : ℝ} {x y z : X}
    (hα : EMetric.IsGeodesic α c x y) (hβ : EMetric.IsGeodesic β b x z)
    (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    dist (α (u * c)) (β (v * b)) ^ 2 ≤
      u ^ 2 * c ^ 2 + v ^ 2 * b ^ 2 - u * v * (b ^ 2 + c ^ 2 - dist y z ^ 2) := by
  have scale : ∀ {γ : ℝ → X} {L : ℝ} {p q : X}, EMetric.IsGeodesic γ L p q → ∀ w : X, ∀ {r : ℝ},
      r ∈ Icc (0 : ℝ) 1 →
        dist w (γ (r * L)) ^ 2 ≤ (1 - r) * dist w p ^ 2 + r * dist w q ^ 2 - r * (1 - r) * L ^ 2 :=
    fun {γ L p q} hγ w r hr => by
      have hm : ∀ s ∈ Icc (0 : ℝ) 1, s * L ∈ Icc 0 L := fun s hs =>
        ⟨mul_nonneg hs.1 hγ.1, mul_le_of_le_one_left hγ.1 hs.2⟩
      have := h.sq_dist_geodesic_le (x := w) (mem_univ _) (γ := fun s => γ (s * L)) hγ.1
        (fun _ _ => mem_univ _)
        (fun s hs s' hs' => by
          rw [hγ.dist_eq (hm s hs) (hm s' hs'), ← sub_mul, abs_mul, abs_of_nonneg hγ.1, mul_comm])
        hr
      simpa [hγ.2.1, hγ.2.2.1] using this
  have hvb : v * b ∈ Icc 0 b := ⟨mul_nonneg hv.1 hβ.1, mul_le_of_le_one_left hβ.1 hv.2⟩
  have h1 := scale hα (β (v * b)) hu
  have h2 := scale hβ y hv
  rw [dist_comm (β (v * b)) x, (hβ.dist_ends hvb).1, dist_comm (β (v * b)) y,
    dist_comm (β (v * b)) (α _)] at h1
  rw [dist_comm y x, (hα.dist_ends (left_mem_Icc.2 hα.1)).2.2] at h2
  linarith [mul_le_mul_of_nonneg_left h2 hu.1]

/-- **A geodesic metric space with the midpoint inequality is CAT(0).** -/
theorem IsCATZeroSet.isCATZero {X : Type*} [MetricSpace X] (h : IsCATZeroSet (univ : Set X))
    (hgeo : HasGeodesics X) : EMetric.IsCATZero X := by
  refine EMetric.isCATZero_of_corner (fun x y => ?_) ?_
  · obtain ⟨γ, h0, h1, hγ⟩ := hgeo x y
    rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hd | hd
    · obtain rfl := dist_eq_zero.1 hd.symm
      refine ⟨fun _ => x, 0, le_rfl, rfl, rfl, fun s hs t ht => ?_⟩
      rw [Icc_self, mem_singleton_iff] at hs ht
      simp [hs, ht]
    · refine ⟨fun s => γ (s / dist x y), dist x y, hd.le, by simpa using h0,
        by simpa [div_self hd.ne'] using h1, fun s hs t ht => ?_⟩
      rw [edist_dist, hγ _ ⟨div_nonneg hs.1 hd.le, (div_le_one hd).2 hs.2⟩ _
        ⟨div_nonneg ht.1 hd.le, (div_le_one hd).2 ht.2⟩, ← sub_div, abs_div, abs_of_pos hd,
        mul_div_cancel₀ _ hd.ne']
  intro α β b c x y z hα hβ x' y' z' hy hz hyz s t hs ht
  have frac : ∀ {L w : ℝ}, 0 ≤ L → w ∈ Icc 0 L → w / L ∈ Icc (0 : ℝ) 1 ∧ w / L * L = w :=
    fun {L w} hL hw => by
      rcases eq_or_lt_of_le hL with rfl | hL
      · obtain rfl : w = 0 := le_antisymm hw.2 hw.1
        simp
      · exact ⟨⟨div_nonneg hw.1 hL.le, (div_le_one hL).2 hw.2⟩, div_mul_cancel₀ _ hL.ne'⟩
  obtain ⟨hu, hsu⟩ := frac hα.1 hs
  obtain ⟨hv, htv⟩ := frac hβ.1 ht
  have key := h.sq_dist_le_of_isGeodesic hα hβ hu hv
  rw [hsu, htv] at key
  refine le_of_pow_le_pow_left₀ two_ne_zero dist_nonneg (key.trans_eq ?_)
  have e : AffineMap.lineMap (k := ℝ) x' y' (s / c) - AffineMap.lineMap (k := ℝ) x' z' (t / b) =
      (s / c) • (y' - x') - (t / b) • (z' - x') := by
    simp only [AffineMap.lineMap_apply_module']
    abel
  have ea : dist y z ^ 2 = c ^ 2 + b ^ 2 - 2 * inner ℝ (y' - x') (z' - x') := by
    rw [← hyz, ← hy, ← hz, dist_eq_norm, dist_eq_norm', dist_eq_norm',
      show y' - z' = (y' - x') - (z' - x') by abel, norm_sub_sq_real]
    ring
  rw [dist_eq_norm, e, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, ea, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs, ← dist_eq_norm' x' y', ← dist_eq_norm' x' z', hy, hz]
  ring

end Metric
