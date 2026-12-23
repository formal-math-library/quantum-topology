import Canon.Lemmas.Hyperbolic.HalfSpaceTopology

/-!
# The Busemann function of the point at infinity of the upper half-space

The vertical line over the origin, parametrised by arc length, runs to the ideal point `∞`. Along it
the difference of the distances to two points converges to the logarithm of the quotient of their
heights.

## Main results

* `Hyperbolic.UpperHalfSpace.tendsto_exp_dist_sub_dist`: the limit of the exponential of this
  difference.
-/

open Filter Topology

namespace Hyperbolic.UpperHalfSpace

/-- The distance of a point from the point of height `exp s` over the origin is `s` minus the
logarithm of the height of the point, up to an error that tends to zero. -/
theorem tendsto_exp_dist_mul_exp_neg (p : UpperHalfSpace) :
    Tendsto (fun s : ℝ => Real.exp (dist p (mk 0 (Real.exp s) (Real.exp_pos s))) * Real.exp (-s))
      atTop (𝓝 (1 / p.t)) := by
  have hp := p.t_pos
  have h₀ : Tendsto (fun s : ℝ => Real.exp (-s)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have h₁ : Tendsto (fun s : ℝ => ((Complex.normSq p.z + p.t ^ 2) * Real.exp (-s) ^ 2 + 1) / p.t)
      atTop (𝓝 (1 / p.t)) := by
    simpa using (((h₀.pow 2).const_mul (Complex.normSq p.z + p.t ^ 2)).add_const 1).div_const p.t
  have h₂ : Tendsto (fun s : ℝ => Real.exp (-dist p (mk 0 (Real.exp s) (Real.exp_pos s))) *
      Real.exp (-s)) atTop (𝓝 0) := by
    refine squeeze_zero (fun s => by positivity) (fun s => ?_) h₀
    exact mul_le_of_le_one_left (Real.exp_pos _).le
      (Real.exp_le_one_iff.2 (neg_nonpos.2 dist_nonneg))
  refine (by simpa using h₁.sub h₂ : Tendsto _ _ (𝓝 (1 / p.t))).congr fun s => ?_
  have h := cosh_dist p (mk 0 (Real.exp s) (Real.exp_pos s))
  have hz : (mk 0 (Real.exp s) (Real.exp_pos s)).z = 0 := rfl
  have ht : (mk 0 (Real.exp s) (Real.exp_pos s)).t = Real.exp s := rfl
  rw [hz, ht, sub_zero, Real.cosh_eq] at h
  have hs := Real.exp_pos s
  rw [sub_eq_iff_eq_add, ← add_mul, ← mul_div_cancel₀ (Real.exp (dist p _) + _) (two_ne_zero' ℝ), h,
    Real.exp_neg]
  field_simp
  ring

/-- Along the vertical line over the origin the difference of the distances from two points
converges to the logarithm of the quotient of their heights. -/
theorem tendsto_exp_dist_sub_dist (o p : UpperHalfSpace) :
    Tendsto (fun s : ℝ => Real.exp (dist o (mk 0 (Real.exp s) (Real.exp_pos s)) -
      dist p (mk 0 (Real.exp s) (Real.exp_pos s)))) atTop (𝓝 (p.t / o.t)) := by
  have h := (tendsto_exp_dist_mul_exp_neg o).div (tendsto_exp_dist_mul_exp_neg p)
    (one_div_pos.2 p.t_pos).ne'
  rw [one_div, one_div, inv_div_inv] at h
  refine h.congr fun s => ?_
  rw [Pi.div_apply, mul_div_mul_right _ _ (Real.exp_pos _).ne', Real.exp_sub]

end Hyperbolic.UpperHalfSpace
