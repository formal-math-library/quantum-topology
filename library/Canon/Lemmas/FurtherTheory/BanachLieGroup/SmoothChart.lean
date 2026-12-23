/-
The additive group of a Banach space in another smooth chart.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# A normed space as a group in another smooth chart

A homeomorphism of a normed space that is smooth in both directions can serve as the only chart of
the additive group, which is a Lie group in this chart.  Such a chart need not be analytic: for the
chart `x ↦ x + exp (-x⁻¹)` of the line, which fixes every `x ≤ 0`, the addition is smooth, but not
analytic.

## Main results

* `FurtherTheory.lieGroup_singleton`: the additive group in a chart of class `C^n`.
* `FurtherTheory.exists_chartAt_flatBend_ne`: no analytic Lie group has the chart above.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

/-- **In a chart of class `C^n`** the additive group of a normed space is a Lie group of class
`C^n`. -/
theorem lieGroup_singleton {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ∞ω}
    (φ : Multiplicative V ≃ₜ V) (h1 : ContDiff ℝ n fun x : V => φ (.ofAdd x))
    (h2 : ContDiff ℝ n fun x => (φ.symm x).toAdd) :
    letI := φ.toOpenPartialHomeomorph.singletonChartedSpace rfl
    LieGroup 𝓘(ℝ, V) n (Multiplicative V) := by
  let _ : ChartedSpace V (Multiplicative V) :=
    φ.toOpenPartialHomeomorph.singletonChartedSpace rfl
  have : IsManifold 𝓘(ℝ, V) n (Multiplicative V) :=
    φ.toOpenPartialHomeomorph.isManifold_singleton rfl
  have h3 : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) n φ :=
    contMDiffOn_univ.1 (contMDiffOn_chart (x := (1 : Multiplicative V)))
  have h4 : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) n φ.symm :=
    contMDiffOn_univ.1 (contMDiffOn_chart_symm (x := (1 : Multiplicative V)))
  refine { contMDiff_mul := ?_, contMDiff_inv := ?_ }
  · have h5 : ContDiff ℝ n fun p : V × V =>
        φ (.ofAdd ((φ.symm p.1).toAdd + (φ.symm p.2).toAdd)) :=
      h1.comp ((h2.comp contDiff_fst).add (h2.comp contDiff_snd))
    refine (h4.comp (h5.contMDiff.comp
      ((h3.comp contMDiff_fst).prodMk_space (h3.comp contMDiff_snd)))).congr fun p => ?_
    simp [Function.comp_def]
  · have h5 : ContDiff ℝ n fun x : V => φ (.ofAdd (-(φ.symm x).toAdd)) := h1.comp h2.neg
    refine (h4.comp (h5.contMDiff.comp h3)).congr fun p => ?_
    simp [Function.comp_def]

/-- The function `x + exp (-x⁻¹)`, read as `x` for `x ≤ 0`, takes every value. -/
theorem surjective_add_expNegInvGlue : Function.Surjective fun x : ℝ => x + expNegInvGlue x := by
  refine Continuous.surjective
    (continuous_id.add (expNegInvGlue.contDiff (n := 0)).continuous) ?_ ?_
  · exact Filter.tendsto_atTop_mono (fun x => le_add_of_nonneg_right (expNegInvGlue.nonneg x))
      Filter.tendsto_id
  · refine Filter.tendsto_id.congr' ?_
    filter_upwards [Filter.eventually_le_atBot 0] with x hx
    simp [expNegInvGlue.zero_of_nonpos hx]

/-- The homeomorphism `x ↦ x + exp (-x⁻¹)` of the line, which fixes every `x ≤ 0`. -/
def flatBend : ℝ ≃ₜ ℝ :=
  ((strictMono_id.add_monotone expNegInvGlue.monotone).orderIsoOfSurjective _
    surjective_add_expNegInvGlue).toHomeomorph

/-- The homeomorphism as a sum. -/
theorem flatBend_apply (x : ℝ) : flatBend x = x + expNegInvGlue x := rfl

/-- It fixes every `x ≤ 0`. -/
theorem flatBend_of_nonpos {x : ℝ} (hx : x ≤ 0) : flatBend x = x := by
  simp [flatBend_apply, expNegInvGlue.zero_of_nonpos hx]

/-- It is smooth. -/
theorem contDiff_flatBend : ContDiff ℝ ∞ flatBend := contDiff_id.add expNegInvGlue.contDiff

/-- So is its inverse. -/
theorem contDiff_flatBend_symm : ContDiff ℝ ∞ flatBend.symm := by
  refine flatBend.contDiff_symm_deriv (f' := fun x => 1 + deriv expNegInvGlue x) (fun x => ?_)
    (fun x => ?_) contDiff_flatBend
  · have := expNegInvGlue.monotone.deriv_nonneg (x := x)
    positivity
  · exact (hasDerivAt_id x).add
      ((expNegInvGlue.contDiff (n := 1)).differentiable one_ne_zero x).hasDerivAt

/-- **No analytic Lie group has this chart**: the translation by `-1` agrees with `u ↦ u - 1` for
`u < 0`, but not at the image of `1`. -/
theorem exists_chartAt_flatBend_ne {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace ℝ G]
    [LieGroup 𝓘(ℝ, ℝ) ω G] (e : G ≃* Multiplicative ℝ) :
    ∃ g h : G, chartAt ℝ g h ≠ flatBend (e h).toAdd := by
  by_contra! H
  let ψ : G ≃ ℝ := (e.toEquiv.trans Multiplicative.toAdd).trans flatBend.toEquiv
  have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ω ψ := fun g =>
    (contMDiffAt_extChartAt (I := 𝓘(ℝ, ℝ)) (x := g)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun h => (H g h).symm)
  have h2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ω ψ.symm := fun u => by
    have hu : (chartAt ℝ (ψ.symm u)).target ∈ nhds u := by
      have h : ψ (ψ.symm u) ∈ (chartAt ℝ (ψ.symm u)).target := H _ _ ▸ mem_chart_target ℝ (ψ.symm u)
      rw [ψ.apply_symm_apply] at h
      exact (chartAt ℝ (ψ.symm u)).open_target.mem_nhds h
    refine ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℝ)) (n := ω) (x := ψ.symm u)).contMDiffAt
      hu).congr_of_eventuallyEq ?_
    filter_upwards [hu] with v hv
    exact ψ.symm_apply_eq.2 (((chartAt ℝ (ψ.symm u)).right_inv hv).symm.trans (H _ _))
  -- the translation by `-1` in the chart
  let a : G := e.symm (.ofAdd (-1))
  have h3 : AnalyticOnNhd ℝ (fun u => ψ (a * ψ.symm u)) Set.univ :=
    contDiff_omega_iff_analyticOnNhd.1 (h1.comp (contMDiff_mul_left.comp h2)).contDiff
  have h4 (x : ℝ) : ψ (a * ψ.symm (flatBend x)) = flatBend (-1 + x) := by simp [ψ, a]
  have h5 : (fun u => ψ (a * ψ.symm u)) = fun u => -1 + u := by
    refine h3.eq_of_eventuallyEq (analyticOnNhd_const.add analyticOnNhd_id) (z₀ := -1) ?_
    filter_upwards [gt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with u hu
    rw [← flatBend_of_nonpos hu.le, h4, flatBend_of_nonpos (by linarith), flatBend_of_nonpos hu.le]
  have h6 := congrFun h5 (flatBend 1)
  have h7 := expNegInvGlue.pos_of_pos one_pos
  simp only [h4] at h6
  rw [flatBend_of_nonpos (by norm_num), flatBend_apply] at h6
  linarith

end FurtherTheory
