/-
Balls of CAT(0) spaces.
-/
import Canon.Lemmas.Geometry.CATZero.Comparison
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Balls of CAT(0) spaces

The balls of a CAT(0) space are convex, so they are CAT(0) spaces. A space isometric to a CAT(0)
space is one.

## Main results

* `Metric.IsCATZeroSet.ball_of_subset`: a ball in a set with the midpoint inequality.
* `Metric.IsCATZeroSet.isCATZero_ball`: a ball of a geodesic space with the midpoint inequality.
* `EMetric.IsCATZero.of_isometryEquiv`: isometric spaces.
-/

open Set

namespace Metric

/-- A ball in a set with the midpoint inequality has this inequality. -/
theorem IsCATZeroSet.ball_of_subset {X : Type*} [PseudoMetricSpace X] {s : Set X}
    (hs : IsCATZeroSet s) {x : X} {r : ℝ} (h : ball x r ⊆ s) : IsCATZeroSet (ball x r) where
  exists_midpoint y hy z hz := by
    obtain ⟨m, hm, hmid⟩ := hs.exists_midpoint y (h hy) z (h hz)
    have hr : 0 < r := dist_nonneg.trans_lt (mem_ball.1 hy)
    refine ⟨m, mem_ball'.2 (lt_of_pow_lt_pow_left₀ 2 hr.le ?_), hmid⟩
    linarith [hs.sq_dist_le x (h (mem_ball_self hr)) y (h hy) z (h hz) m hm hmid,
      pow_lt_pow_left₀ (mem_ball'.1 hy) dist_nonneg two_ne_zero,
      pow_lt_pow_left₀ (mem_ball'.1 hz) dist_nonneg two_ne_zero, sq_nonneg (dist y z)]
  sq_dist_le a ha y hy z hz m hm := hs.sq_dist_le a (h ha) y (h hy) z (h hz) m (h hm)

/-- **The balls of a geodesic metric space with the midpoint inequality are CAT(0) spaces.** -/
theorem IsCATZeroSet.isCATZero_ball {X : Type*} [MetricSpace X] (h : IsCATZeroSet (univ : Set X))
    (hgeo : HasGeodesics X) (x : X) (r : ℝ) : EMetric.IsCATZero (ball x r) := by
  have hb := h.ball_of_subset (subset_univ (ball x r))
  refine IsCATZeroSet.isCATZero ⟨fun y _ z _ => ?_, fun a _ y _ z _ m _ =>
    hb.sq_dist_le a a.2 y y.2 z z.2 m m.2⟩ fun y z => ?_
  · obtain ⟨m, hm, hmid⟩ := hb.exists_midpoint y y.2 z z.2
    exact ⟨⟨m, hm⟩, trivial, hmid⟩
  · obtain ⟨γ, h0, h1, hγ⟩ := hgeo y z
    have hr : 0 < r := dist_nonneg.trans_lt (mem_ball.1 y.2)
    have hmem : ∀ u ∈ Icc (0 : ℝ) 1, γ u ∈ ball x r := fun u hu => by
      refine mem_ball'.2 (lt_of_pow_lt_pow_left₀ 2 hr.le ?_)
      have := h.sq_dist_geodesic_le (mem_univ x) dist_nonneg (fun _ _ => mem_univ _) hγ hu
      rw [h0, h1] at this
      have hlt := convex_Iio (𝕜 := ℝ) (r ^ 2) (pow_lt_pow_left₀ (mem_ball'.1 y.2) dist_nonneg
        two_ne_zero) (pow_lt_pow_left₀ (mem_ball'.1 z.2) dist_nonneg two_ne_zero)
        (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel 1 u)
      exact (this.trans (sub_le_self _ (mul_nonneg (mul_nonneg hu.1 (sub_nonneg.2 hu.2))
        (sq_nonneg _)))).trans_lt hlt
    refine ⟨fun u => ⟨γ (projIcc 0 1 zero_le_one u), hmem _ (Subtype.property _)⟩, Subtype.ext ?_,
      Subtype.ext ?_, fun u hu w hw => ?_⟩
    · simpa using h0
    · simpa using h1
    · change dist (γ (projIcc 0 1 zero_le_one u)) (γ (projIcc 0 1 zero_le_one w)) = _
      rw [projIcc_of_mem _ hu, projIcc_of_mem _ hw]
      exact hγ u hu w hw

end Metric

/-- A space isometric to a CAT(0) space is a CAT(0) space. -/
theorem EMetric.IsCATZero.of_isometryEquiv {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] (h : IsCATZero X) (e : X ≃ᵢ Y) : IsCATZero Y := by
  refine ⟨fun x y hxy => e.symm.injective (h.1 _ _ ((e.symm.edist_eq x y).trans hxy)),
    fun x y => ?_, fun a γ L b hγ hb i j s hs t ht => ?_⟩
  · obtain ⟨γ, L, hL, h0, h1, hγ⟩ := h.2.1 (e.symm x) (e.symm y)
    exact ⟨e ∘ γ, L, hL, by simp [h0], by simp [h1], fun s hs t ht =>
      (e.edist_eq _ _).trans (hγ s hs t ht)⟩
  · rw [← e.symm.edist_eq]
    exact h.2.2 (e.symm ∘ a) (fun i => e.symm ∘ γ i) L b (fun i => ⟨(hγ i).1,
      congrArg e.symm (hγ i).2.1, congrArg e.symm (hγ i).2.2.1, fun s hs t ht =>
        (e.symm.edist_eq _ _).trans ((hγ i).2.2.2 s hs t ht)⟩) hb i j s hs t ht
