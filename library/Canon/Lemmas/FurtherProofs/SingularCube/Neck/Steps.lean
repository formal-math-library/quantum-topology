/-
Steps round the balls of a cube.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.Turned

/-!
# Steps round the balls of a cube

Near the boundary of a ball the distance from its centre is a function without critical points.

## Main result

* `FurtherProofs.SingularCube.SaddleCube.exists_areSteps`
-/

open Manifold Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

/-- The unit sphere of 4-space. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The smooth step grows between `0` and `1`. -/
private theorem deriv_smoothTransition_pos {x : ℝ} (h : Real.smoothTransition x ∈ Ioo (0 : ℝ) 1) :
    0 < deriv Real.smoothTransition x := by
  have h0 : 0 < x := by
    by_contra! h0
    exact h.1.ne' (Real.smoothTransition.zero_of_nonpos h0)
  have h1 : 0 < 1 - x := by
    by_contra! h1
    exact h.2.ne (Real.smoothTransition.one_of_one_le (by linarith))
  have hd (y : ℝ) : HasDerivAt expNegInvGlue (y⁻¹ ^ 2 * expNegInvGlue y) y := by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 y
  have h2 := expNegInvGlue.pos_of_pos h0
  have h3 := expNegInvGlue.pos_of_pos h1
  have h4 : HasDerivAt Real.smoothTransition _ x := (hd x).div
    ((hd x).add ((hd (1 - x)).comp x ((hasDerivAt_id x).const_sub 1)))
      (Real.smoothTransition.pos_denom x).ne'
  rw [h4.deriv]
  refine div_pos ?_ (by positivity)
  have h5 : 0 < x⁻¹ ^ 2 * expNegInvGlue x * expNegInvGlue (1 - x) := by positivity
  have h6 : 0 < (1 - x)⁻¹ ^ 2 * expNegInvGlue (1 - x) * expNegInvGlue x := by positivity
  linarith

/-- A step round one ball. -/
private theorem exists_step {φ : EuclideanSpace ℝ (Fin 3) → S3}
    (hφ : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ φ)
    (hi : InjOn φ (closedBall 0 2)) {O : Set S3} (hO : IsOpen O) (hφO : φ '' closedBall 0 1 ⊆ O) :
    ∃ s : C^∞⟮𝓡 3, S3; 𝓘(ℝ), ℝ⟯, (∀ y, s y ∈ Icc (0 : ℝ) 1) ∧
      (∀ᶠ y in 𝓝ˢ (φ '' ball 0 (3 / 2))ᶜ, s y = 0) ∧
      (∀ᶠ y in 𝓝ˢ (φ '' closedBall 0 1), s y = 1) ∧
      (∀ {q}, ‖q‖ < 3 / 2 → s (φ q) ∈ Ioo (0 : ℝ) 1 → fderiv ℝ (fun q => s (φ q)) q q < 0) ∧
      ∀ y ∉ O, s y = 0 := by
  obtain ⟨δ, hδ, hδO⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
    |>.exists_cthickening_subset_open (hO.preimage hφ.contMDiff.continuous) (image_subset_iff.1 hφO)
  rw [cthickening_closedBall hδ.le zero_le_one] at hδO
  obtain ⟨r, hr1, hr⟩ := exists_between (lt_min (lt_add_of_pos_left 1 hδ)
    (by norm_num : (1 : ℝ) < 3 / 2))
  obtain ⟨hrδ, hr2⟩ := lt_min_iff.1 hr
  obtain ⟨r', hr', hrr⟩ := exists_between hr1
  have hd : 0 < r ^ 2 - r' ^ 2 := by nlinarith
  obtain ⟨e, hes, het, he, -, hes'⟩ := exists_openPartialHomeomorph_of_injOn (isOpen_ball (x := 0)
    (ε := 2)) (hi.mono ball_subset_closedBall) fun x _ => hφ x
  let T (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
    Real.smoothTransition ((r ^ 2 - ‖q‖ ^ 2) * (r ^ 2 - r' ^ 2)⁻¹)
  have hT : ContDiff ℝ ∞ T := Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_id.norm_sq ℝ)).mul contDiff_const)
  have hT0 {q : EuclideanSpace ℝ (Fin 3)} (hq : r ≤ ‖q‖) : T q = 0 :=
    Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by nlinarith)
      (inv_nonneg.2 hd.le))
  have hT1 {q : EuclideanSpace ℝ (Fin 3)} (hq : ‖q‖ ≤ r') : T q = 1 :=
    Real.smoothTransition.one_of_one_le (by
      rw [← div_eq_mul_inv, one_le_div hd]
      nlinarith [norm_nonneg q])
  classical
  let s (y : S3) : ℝ := if y ∈ e.target then T (e.symm y) else 0
  have hsφ {q : EuclideanSpace ℝ (Fin 3)} (hq : ‖q‖ < 2) : s (φ q) = T q := by
    have h1 : q ∈ e.source := hes ▸ mem_ball_zero_iff.2 hq
    rw [← he]
    simp only [s, if_pos (e.map_source h1), e.left_inv h1]
  have hs0 : ∀ y ∉ φ '' ball 0 r, s y = 0 := fun y hy => by
    by_cases h : y ∈ e.target
    · obtain ⟨q, hq, rfl⟩ := het ▸ h
      rw [hsφ (mem_ball_zero_iff.1 hq)]
      exact hT0 (not_lt.1 fun h1 => hy ⟨q, mem_ball_zero_iff.2 h1, rfl⟩)
    · exact if_neg h
  have hout : ∀ᶠ y in 𝓝ˢ (φ '' ball 0 (3 / 2))ᶜ, s y = 0 := by
    have h1 := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) r).image
      hφ.contMDiff.continuous).isClosed.isOpen_compl
    refine Filter.mem_of_superset (h1.mem_nhdsSet.2 (compl_subset_compl.2 (image_mono
      (closedBall_subset_ball hr2)))) fun y hy => hs0 y fun h2 => hy ?_
    exact image_mono ball_subset_closedBall h2
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ s := fun y => by
    by_cases h : y ∈ φ '' ball 0 2
    · rw [← het] at h
      refine ((hT.contMDiff.comp_contMDiffOn hes').contMDiffAt
        (e.open_target.mem_nhds h)).congr_of_eventuallyEq ?_
      filter_upwards [e.open_target.mem_nhds h] with z hz using if_pos hz
    · have h1 : y ∈ (φ '' ball 0 (3 / 2))ᶜ := fun h1 =>
        h (image_mono (ball_subset_ball (by norm_num)) h1)
      exact contMDiffAt_const.congr_of_eventuallyEq (hout.filter_mono (nhds_le_nhdsSet h1))
  refine ⟨⟨s, hs⟩, fun y => ?_, hout, ?_, fun {q} hq hy => ?_, fun y hy => hs0 y fun h => hy ?_⟩
  · show s y ∈ Icc (0 : ℝ) 1
    dsimp only [s]
    split_ifs
    exacts [⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, ⟨le_rfl, zero_le_one⟩]
  · refine Filter.mem_of_superset ((hφ.isOpenMap _ isOpen_ball).mem_nhdsSet.2 (image_mono
      (closedBall_subset_ball hr'))) ?_
    rintro _ ⟨q, hq, rfl⟩
    have hq := mem_ball_zero_iff.1 hq
    exact (hsφ (by linarith)).trans (hT1 hq.le)
  · have h1 : (fun q => s (φ q)) =ᶠ[𝓝 q] T := by
      filter_upwards [(continuous_norm.tendsto q).eventually_lt_const (by linarith : ‖q‖ < 2)]
        with z hz using hsφ hz
    have h3 := (HasDerivAt.comp_hasFDerivAt (h₂ := Real.smoothTransition) q
      (Real.smoothTransition.contDiff.differentiable (n := 1) one_ne_zero _).hasDerivAt
      (((hasStrictFDerivAt_norm_sq q).hasFDerivAt.const_sub (r ^ 2)).mul_const
        (r ^ 2 - r' ^ 2)⁻¹)).fderiv
    have hy : T q ∈ Ioo (0 : ℝ) 1 := by rwa [← hsφ (by linarith)]
    have h4 := deriv_smoothTransition_pos hy
    have h5 : 0 < ‖q‖ := by
      by_contra! h5
      exact hy.2.ne (hT1 (by linarith))
    show fderiv ℝ (fun q => s (φ q)) q q < 0
    rw [h1.fderiv_eq]
    refine (DFunLike.congr_fun h3 q).trans_lt ?_
    have h6 : 0 < deriv Real.smoothTransition ((r ^ 2 - ‖q‖ ^ 2) * (r ^ 2 - r' ^ 2)⁻¹) *
        ((r ^ 2 - r' ^ 2)⁻¹ * (2 * ‖q‖ ^ 2)) := by positivity
    simpa using h6
  · obtain ⟨q, hq, rfl⟩ := h
    exact hδO (closedBall_subset_closedBall hrδ.le (ball_subset_closedBall hq))

variable {N : ℕ}

/-- **Steps exist** near the unit balls. -/
theorem SaddleCube.exists_areSteps (X : SaddleCube N) {O : Fin N → Set S3} (hO : ∀ k, IsOpen (O k))
    (hX : ∀ k, X.ball k '' closedBall 0 1 ⊆ O k) :
    ∃ s, X.AreSteps s ∧ ∀ k, ∀ y ∉ O k, s k y = 0 := by
  choose s h1 h2 h3 h4 h5 using fun k => exists_step (X.isSaddleCube.isLocalDiffeomorph k)
    (X.isSaddleCube.injOn k) (hO k) (hX k)
  exact ⟨s, ⟨h1, h2, h3, h4 _⟩, h5⟩

end FurtherProofs.SingularCube
