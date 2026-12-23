/-
Paths whose velocity decays exponentially.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Uniform limits of paths

Paths of functions whose velocity decays exponentially tend uniformly to their limits.

## Main results

* `FurtherProofs.Orbifold.tendstoUniformly_atTop`: the last limits.
* `FurtherProofs.Orbifold.tendstoUniformly_atBot`: the first limits.
-/

open scoped Topology
open Filter Set

namespace FurtherProofs.Orbifold

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {C δ : ℝ} {f f' : ℝ → ι → V}
  {g : ι → V}

/-- Paths whose velocity decays exponentially tend uniformly to their limits. -/
theorem tendstoUniformly_atTop (hδ : 0 < δ) (hf : ∀ t x, HasDerivAt (fun s => f s x) (f' t x) t)
    (hb : ∀ t x, ‖f' t x‖ ≤ C * Real.exp (-δ * |t|))
    (hg : ∀ x, Tendsto (fun t => f t x) atTop (𝓝 (g x))) : TendstoUniformly f g atTop := by
  have h1 : Tendsto (fun t => C / δ * Real.exp (-δ * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hδ))).const_mul (C / δ)
  refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
  filter_upwards [h1.eventually (gt_mem_nhds hε), eventually_ge_atTop 0] with t ht ht0 x
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hb 0 x)) (Real.exp_pos _)
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (le_of_tendsto ((hg x).sub_const (f t x)).norm
    ((eventually_ge_atTop t).mono fun s hs => ?_)) ht
  have h2 (u : ℝ) : HasDerivAt (fun u => C / δ * (Real.exp (-δ * t) - Real.exp (-δ * u)))
      (C * Real.exp (-δ * u)) u := by
    refine (((((hasDerivAt_id u).const_mul (-δ)).exp.const_sub (Real.exp (-δ * t))).const_mul
      (C / δ))).congr_deriv ?_
    field_simp
    simp
  refine (image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := fun u => f u x - f t x)
    (fun u _ => ((hf u x).sub_const _).continuousAt.continuousWithinAt)
    (fun u _ => ((hf u x).sub_const _).hasDerivWithinAt) (by simp)
    (fun u _ => (h2 u).continuousAt.continuousWithinAt) (fun u _ => (h2 u).hasDerivWithinAt)
    (fun u hu => ?_) (right_mem_Icc.2 hs)).trans ?_
  · simpa [abs_of_nonneg (ht0.trans hu.1)] using hb u x
  · exact mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_pos _).le) (div_nonneg hC hδ.le)

/-- Paths whose velocity decays exponentially tend uniformly to their first limits. -/
theorem tendstoUniformly_atBot (hδ : 0 < δ) (hf : ∀ t x, HasDerivAt (fun s => f s x) (f' t x) t)
    (hb : ∀ t x, ‖f' t x‖ ≤ C * Real.exp (-δ * |t|))
    (hg : ∀ x, Tendsto (fun t => f t x) atBot (𝓝 (g x))) : TendstoUniformly f g atBot := by
  have h1 := tendstoUniformly_atTop (f := fun t => f (-t)) (f' := fun t => -f' (-t)) hδ
    (fun t x => ((hf (-t) x).scomp t (hasDerivAt_neg t)).congr_deriv (by simp)) (fun t x => by
      simpa using hb (-t) x) fun x => (hg x).comp tendsto_neg_atTop_atBot
  intro u hu
  simpa using tendsto_neg_atBot_atTop.eventually (h1 u hu)

end FurtherProofs.Orbifold
