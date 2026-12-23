/-
Side functions of staircases.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Side functions of staircases

A side function of a family of pieces is locally constant off the family and, across every
straight stretch with `n` passages, changes by `(-1) ^ n`. A family with an even number of ends
at every point has one, unique up to sign, and it depends, near a point, only on the numbers of
passages near it.
-/

open Complex Filter Topology Set

namespace FurtherProofs.RationalSurgery.Surface.FlatCover

/-- The punctured disc is connected. -/
theorem isPreconnected_ball_sdiff_singleton (z : ℂ) (r : ℝ) :
    IsPreconnected (Metric.ball z r \ {z}) := by
  have h : Metric.ball z r \ {z} =
      (fun p : ℝ × ℝ => z + p.1 * exp (p.2 * I)) '' (Ioo 0 r ×ˢ univ) := by
    ext w
    constructor
    · rintro ⟨hw, hwz⟩
      refine ⟨(‖w - z‖, arg (w - z)), ⟨⟨norm_pos_iff.2 (sub_ne_zero.2 hwz), ?_⟩, trivial⟩, ?_⟩
      · rwa [Metric.mem_ball, dist_eq_norm] at hw
      · simp [norm_mul_exp_arg_mul_I]
    · rintro ⟨⟨s, θ⟩, ⟨⟨hs, hsr⟩, -⟩, rfl⟩
      exact ⟨by simpa [Metric.mem_ball, abs_of_pos hs] using hsr, by simp [hs.ne']⟩
  rw [h]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)

end FurtherProofs.RationalSurgery.Surface.FlatCover
