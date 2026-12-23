/-
Fourth powers on balls of Euclidean four-space are bounded by the energy on larger balls.
-/
import Canon.Lemmas.Analysis.DiracBootstrap.Embedding
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# The inequality of Sobolev on balls

## Main results

* `FurtherProofs.PropertyP.exists_eqOn_ball`: functions on a ball agree on a smaller ball with
  functions of compact support.
* `FurtherProofs.PropertyP.exists_setIntegral_pow_four_le`: the integral of the fourth power over
  a ball is bounded by the square of the energy on a larger ball.
-/

open MeasureTheory Set Metric
open scoped ContDiff Topology

noncomputable section

namespace FurtherProofs.PropertyP

/-- Functions on a ball agree on a smaller ball with functions of compact support, with a bound on
the derivatives. -/
theorem exists_eqOn_ball (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) : ∃ M : ℝ, 0 ≤ M ∧
      ∀ {f : EuclideanSpace ℝ (Fin 4) → V} {c : EuclideanSpace ℝ (Fin 4)},
      ContDiffOn ℝ 1 f (ball c R) → ∃ g : EuclideanSpace ℝ (Fin 4) → V, ContDiff ℝ 1 g ∧
        HasCompactSupport g ∧ EqOn g f (ball c r) ∧
        ∀ x, ∑ i, ‖fderiv ℝ g x (EuclideanSpace.single i 1)‖ ^ 2 ≤ (ball c R).indicator (fun x =>
          M * (‖f x‖ ^ 2 + ∑ i, ‖fderiv ℝ f x (EuclideanSpace.single i 1)‖ ^ 2)) x := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 4)) := ⟨r, (r + R) / 2, hr, by linarith⟩
  obtain ⟨M, hM⟩ := (b.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (b.contDiff.continuous_fderiv one_ne_zero)
  refine ⟨2 + 8 * M ^ 2, by positivity, ?_⟩
  intro f c hf
  set χ : EuclideanSpace ℝ (Fin 4) → ℝ := fun x => b (x - c) with hχ
  have hχs : ContDiff ℝ 1 χ := b.contDiff.comp (contDiff_id.sub contDiff_const)
  have hχd (x) : fderiv ℝ χ x = fderiv ℝ b (x - c) := fderiv_comp_sub c
  have h0 (x) (hx : x ∉ ball c R) : χ =ᶠ[𝓝 x] 0 := by
    have h1 : (r + R) / 2 < ‖x - c‖ := by
      rw [mem_ball, dist_eq_norm] at hx
      linarith
    have h2 : ContinuousAt (fun y => ‖y - c‖) x := by fun_prop
    filter_upwards [h2.eventually_const_lt h1] with y hy
    exact b.zero_of_le_dist (by simpa [b] using hy.le)
  refine ⟨fun x => χ x • f x, contDiff_iff_contDiffAt.2 fun x => ?_, ?_, fun x hx => ?_,
    fun x => ?_⟩
  · by_cases hx : x ∈ ball c R
    · exact hχs.contDiffAt.smul (hf.contDiffAt (isOpen_ball.mem_nhds hx))
    · refine contDiffAt_const (c := (0 : V)) |>.congr_of_eventuallyEq ?_
      filter_upwards [h0 x hx] with y hy
      simp [hy]
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c R) fun x hx => ?_
    by_contra h
    exact hx (by simp [(h0 x fun h' => h (ball_subset_closedBall h')).eq_of_nhds])
  · have h6 : χ x = 1 := b.one_of_mem_closedBall (by
      rw [mem_closedBall, dist_zero_right]
      exact (mem_ball_iff_norm.1 hx).le)
    simp only [h6, one_smul]
  by_cases hx : x ∈ ball c R
  · rw [indicator_of_mem hx]
    have h1 (i : Fin 4) : ‖fderiv ℝ (fun x => χ x • f x) x (EuclideanSpace.single i 1)‖ ^ 2 ≤
        2 * ‖fderiv ℝ f x (EuclideanSpace.single i 1)‖ ^ 2 + 2 * M ^ 2 * ‖f x‖ ^ 2 := by
      have h2 : fderiv ℝ (fun x => χ x • f x) x (EuclideanSpace.single i 1) =
          χ x • fderiv ℝ f x (EuclideanSpace.single i 1) +
            fderiv ℝ χ x (EuclideanSpace.single i 1) • f x := by
        rw [fderiv_fun_smul (hχs.differentiable one_ne_zero x)
          ((hf.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt one_ne_zero)]
        rfl
      have h3 : ‖fderiv ℝ χ x (EuclideanSpace.single i 1)‖ ≤ M := by
        rw [hχd]
        exact ((fderiv ℝ b (x - c)).le_of_opNorm_le (hM _) _).trans_eq (by simp)
      have h4 : ‖χ x‖ ≤ 1 := by
        rw [Real.norm_of_nonneg b.nonneg]
        exact b.le_one
      have h5 : ‖fderiv ℝ (fun x => χ x • f x) x (EuclideanSpace.single i 1)‖ ≤
          ‖fderiv ℝ f x (EuclideanSpace.single i 1)‖ + M * ‖f x‖ := by
        rw [h2]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul]
          exact mul_le_of_le_one_left (norm_nonneg _) h4
        · rw [norm_smul]
          gcongr
      refine (pow_le_pow_left₀ (norm_nonneg _) h5 2).trans (add_sq_le.trans_eq ?_)
      ring
    refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have h6 : 0 ≤ ∑ i, ‖fderiv ℝ f x (EuclideanSpace.single i 1)‖ ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have h7 := mul_nonneg (sq_nonneg M) h6
    push_cast
    nlinarith [sq_nonneg ‖f x‖]
  · rw [indicator_of_notMem hx]
    refine le_of_eq (Finset.sum_eq_zero fun i _ => ?_)
    have h1 : (fun x => χ x • f x) =ᶠ[𝓝 x] 0 := (h0 x hx).mono fun y hy => by simp [hy]
    rw [h1.fderiv_eq]
    simp

/-- **The inequality of Sobolev on balls.** -/
theorem exists_setIntegral_pow_four_le (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {r R : ℝ} (hr : 0 < r) (hrR : r < R) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ {f : EuclideanSpace ℝ (Fin 4) → V} {c : EuclideanSpace ℝ (Fin 4)},
      ContDiffOn ℝ 1 f (ball c R) →
      IntegrableOn (fun x => ‖f x‖ ^ 2 + ∑ i, ‖fderiv ℝ f x (EuclideanSpace.single i 1)‖ ^ 2)
        (ball c R) →
      ∫ x in ball c r, ‖f x‖ ^ 4 ≤ C * (∫ x in ball c R,
        (‖f x‖ ^ 2 + ∑ i, ‖fderiv ℝ f x (EuclideanSpace.single i 1)‖ ^ 2)) ^ 2 := by
  obtain ⟨S, hS, hmain⟩ := DiracSystem.exists_integral_pow_four_le (F := V)
    (volume : Measure (EuclideanSpace ℝ (Fin 4))) (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    finrank_euclideanSpace_fin
  obtain ⟨M, hM, hcut⟩ := exists_eqOn_ball V hr hrR
  refine ⟨S * M ^ 2, by positivity, ?_⟩
  intro f c hf hfi
  obtain ⟨g, hgs, hgc, hgf, hpt⟩ := hcut hf
  have hgd : Continuous (fderiv ℝ g) := hgs.continuous_fderiv one_ne_zero
  have hgi (i : Fin 4) :
      Integrable fun x => ‖fderiv ℝ g x (EuclideanSpace.single i 1)‖ ^ 2 := by
    have h1 : HasCompactSupport fun x => fderiv ℝ g x (EuclideanSpace.single i 1) :=
      hgc.fderiv_apply ℝ _
    have h2 : HasCompactSupport fun x => ‖fderiv ℝ g x (EuclideanSpace.single i 1)‖ ^ 2 :=
      h1.comp_left (g := fun y => ‖y‖ ^ 2) (by simp)
    exact ((hgd.clm_apply continuous_const).norm.pow 2).integrable_of_hasCompactSupport h2
  have h3 : ∑ i, ∫ x, ‖fderiv ℝ g x (EuclideanSpace.single i 1)‖ ^ 2 ≤ M * ∫ x in ball c R,
      (‖f x‖ ^ 2 + ∑ i, ‖fderiv ℝ f x (EuclideanSpace.single i 1)‖ ^ 2) := by
    rw [← integral_finsetSum _ fun i _ => hgi i, ← integral_const_mul,
      ← integral_indicator measurableSet_ball]
    exact integral_mono (integrable_finsetSum _ fun i _ => hgi i)
      ((integrable_indicator_iff measurableSet_ball).2 (hfi.const_mul _)) hpt
  have h4 : ∫ x in ball c r, ‖f x‖ ^ 4 ≤ ∫ x, ‖g x‖ ^ 4 := by
    rw [setIntegral_congr_fun measurableSet_ball fun x hx => by rw [← hgf hx]]
    refine setIntegral_le_integral ?_ (ae_of_all _ fun x => by positivity)
    have h6 : HasCompactSupport fun x => ‖g x‖ ^ 4 :=
      hgc.comp_left (g := fun y => ‖y‖ ^ 4) (by simp)
    exact (hgs.continuous.norm.pow 4).integrable_of_hasCompactSupport h6
  refine h4.trans ((hmain g hgs hgc).trans ?_)
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  rw [mul_assoc, ← mul_pow]
  gcongr

end FurtherProofs.PropertyP
