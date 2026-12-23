/-
Extending a germ with the first jet of the identity to a diffeomorphism.
-/
import Canon.Lemmas.TopManifold.MovePoint
import Canon.Models.TangleStacking.SmallPerturbation
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Germs close to the identity

A map of class `C¹` near a fixed point at which its differential is the identity agrees near this
point with a `C¹` diffeomorphism that moves only points close to it.

## Main results

* `FurtherNotions.DualGraph.exists_contDiff_eventuallyEq`: the diffeomorphism.
-/

open Set Filter Function Metric
open scoped ContDiff Topology NNReal

noncomputable section

namespace FurtherNotions.DualGraph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A map that vanishes with its differential at a point agrees near it with one that vanishes away
from the point and has small differentials. -/
theorem exists_fderiv_le_half {h : E → E} {x : E} (hh : ContDiffAt ℝ 1 h x) (hx : h x = 0)
    (hd : fderiv ℝ h x = 0) {r : ℝ} (hr : 0 < r) :
    ∃ V : E → E, ContDiff ℝ 1 V ∧ (∀ z, ‖fderiv ℝ V z‖ ≤ 1 / 2) ∧ (∀ z, z ∉ ball x r → V z = 0) ∧
      V =ᶠ[𝓝 x] h := by
  let φ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨K, hK⟩ := (φ.contDiff (n := 1)).continuous_fderiv one_ne_zero
    |>.bounded_above_of_compact_support (φ.hasCompactSupport.fderiv ℝ)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  set ε : ℝ := 1 / (2 * (1 + 2 * K))
  have hε : 0 < ε := by positivity
  have hc : ContinuousAt (fderiv ℝ h) x := (hh.fderiv_right (m := 0) (by simp)).continuousAt
  obtain ⟨ρ, hρ, hρh⟩ := Metric.eventually_nhds_iff_ball.1 ((hh.eventually (by simp)).and
    (hc.norm.eventually_lt (continuousAt_const (y := ε)) (by rwa [hd, norm_zero])))
  obtain ⟨δ, hδ, hδρ, hδr⟩ : ∃ δ > 0, 2 * δ < ρ ∧ 2 * δ < r :=
    ⟨min ρ r / 4, by positivity, by have := min_le_left ρ r; linarith [lt_min hρ hr],
      by have := min_le_right ρ r; linarith [lt_min hρ hr]⟩
  have hsmall : ∀ z ∈ ball x ρ, ‖h z‖ ≤ ε * ‖z - x‖ := fun z hz => by
    have h1 := (convex_ball x ρ).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw => (hρh w hw).1.differentiableAt one_ne_zero) (fun w hw => (hρh w hw).2.le)
      (mem_ball_self hρ) hz
    rwa [hx, sub_zero] at h1
  let u : E → ℝ := fun z => φ (δ⁻¹ • (z - x))
  have hu : ContDiff ℝ 1 u := φ.contDiff.comp (contDiff_const.smul (contDiff_id.sub contDiff_const))
  have hu0 : ∀ z, 2 * δ ≤ ‖z - x‖ → u z = 0 := fun z hz => by
    refine φ.zero_of_le_dist ?_
    rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hδ.le, ← div_eq_inv_mul]
    exact (le_div_iff₀ hδ).2 hz
  have hud : ∀ z, ‖fderiv ℝ u z‖ ≤ K * δ⁻¹ := fun z => by
    have h1 : HasFDerivAt (fun z : E => δ⁻¹ • (z - x)) (δ⁻¹ • ContinuousLinearMap.id ℝ E) z :=
      ((hasFDerivAt_id z).sub_const x).const_smul δ⁻¹
    have h2 := ((φ.contDiff (n := 1)).differentiable one_ne_zero _).hasFDerivAt.comp z h1
    rw [HasFDerivAt.fderiv (f := u) h2]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hK _) ?_ (norm_nonneg _) hK0)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hδ.le]
    exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
  have hfar : ∀ z, 2 * δ < ‖z - x‖ → (fun z => u z • h z) =ᶠ[𝓝 z] fun _ => 0 := fun z hz => by
    filter_upwards [((continuous_id.sub continuous_const).norm.isOpen_preimage _
      isOpen_Ioi).mem_nhds hz] with w hw
    rw [hu0 w (le_of_lt hw), zero_smul]
  have hball : ∀ z, ‖z - x‖ ≤ 2 * δ → z ∈ ball x ρ := fun z hz => by
    rw [mem_ball, dist_eq_norm]
    exact hz.trans_lt hδρ
  refine ⟨fun z => u z • h z, contDiff_iff_contDiffAt.2 fun z => ?_, fun z => ?_, fun z hz => ?_,
    ?_⟩
  · rcases le_or_gt ‖z - x‖ (2 * δ) with hz | hz
    · exact hu.contDiffAt.smul (hρh z (hball z hz)).1
    · exact contDiffAt_const.congr_of_eventuallyEq (hfar z hz)
  · rcases le_or_gt ‖z - x‖ (2 * δ) with hz | hz
    · have h1 := ((hu.differentiable one_ne_zero z).hasFDerivAt.smul
        ((hρh z (hball z hz)).1.differentiableAt one_ne_zero).hasFDerivAt).fderiv
      have h2 : ‖u z • fderiv ℝ h z‖ ≤ ε := by
        rw [norm_smul, Real.norm_of_nonneg φ.nonneg]
        exact (mul_le_of_le_one_left (norm_nonneg _) φ.le_one).trans (hρh z (hball z hz)).2.le
      have h3 : ‖(fderiv ℝ u z).smulRight (h z)‖ ≤ K * δ⁻¹ * (ε * (2 * δ)) := by
        rw [ContinuousLinearMap.norm_smulRight_apply]
        exact mul_le_mul (hud z) ((hsmall z (hball z hz)).trans
          (mul_le_mul_of_nonneg_left hz hε.le)) (norm_nonneg _) (by positivity)
      refine (congrArg norm h1).le.trans ((norm_add_le _ _).trans ((add_le_add h2 h3).trans
        (le_of_eq ?_)))
      simp only [ε]
      field_simp
    · rw [(hfar z hz).fderiv_eq, fderiv_const_apply, norm_zero]
      norm_num
  · show u z • h z = 0
    rw [hu0 z (hδr.le.trans (by rw [← dist_eq_norm]; exact not_lt.1 hz)), zero_smul]
  · filter_upwards [ball_mem_nhds x hδ] with z hz
    have h1 : u z = 1 := φ.one_of_mem_closedBall (by
      rw [mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hδ.le,
        ← div_eq_inv_mul, ← dist_eq_norm]
      exact (div_le_one₀ hδ).2 (le_of_lt hz))
    rw [h1, one_smul]

/-- **A map with the first jet of the identity at a point** agrees near it with a diffeomorphism
that moves only points close to it. -/
theorem exists_contDiff_eventuallyEq {f : E → E} {x : E} (hf : ContDiffAt ℝ 1 f x) (hx : f x = x)
    (hd : fderiv ℝ f x = ContinuousLinearMap.id ℝ E) {r : ℝ} (hr : 0 < r) :
    ∃ e : E → E, ContDiff ℝ 1 e ∧ Bijective e ∧ (∀ z, Injective (fderiv ℝ e z)) ∧
      (∀ z, z ∉ ball x r → e z = z) ∧ e =ᶠ[𝓝 x] f := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨V, hV, hVd, hV0, hVf⟩ := exists_fderiv_le_half (hf.sub contDiffAt_id)
    (sub_eq_zero.2 hx) (((hf.differentiableAt one_ne_zero).hasFDerivAt.sub
      (hasFDerivAt_id x)).fderiv.trans (by rw [hd, sub_self])) hr
  refine ⟨fun z => z + V z, contDiff_id.add hV, TopManifold.bijective_add_of_lipschitzWith
    (K := 1 / 2) (by norm_num) (lipschitzWith_of_nnnorm_fderiv_le (hV.differentiable one_ne_zero)
      fun z => by simpa [← NNReal.coe_le_coe] using hVd z), fun z => ?_, fun z hz =>
      (congrArg (z + ·) (hV0 z hz)).trans (add_zero z), ?_⟩
  · obtain ⟨L, hL⟩ := TangleStacking.exists_equiv_id_add_fderiv hVd z
    have h1 := ((hasFDerivAt_id z).add (hV.differentiable one_ne_zero z).hasFDerivAt).fderiv
    rw [← hL] at h1
    exact (congrArg (fun L : E →L[ℝ] E => Injective L) h1).mpr L.injective
  · filter_upwards [hVf] with z hz
    rw [hz]
    exact add_sub_cancel z (f z)

end FurtherNotions.DualGraph

end
