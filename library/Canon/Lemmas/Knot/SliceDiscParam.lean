/-
A slice knot bounds a parametrised disc in the four-ball.
-/
import Canon.Knot.SliceKnot
import Canon.Lemmas.Knot.SeifertExistence
import Canon.Lemmas.Knot.SliceDiscOfSurface
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# The disc of a slice knot

A slice knot bounds a smooth disc of the four-ball that is an injective immersion of the closed
disc, has its interior inside the open ball and leaves the ball transversally, and whose boundary
circle is parametrised as the knot is.

## Main results

* `Knot.IsSlice.exists_isSurface`: a slice knot has a slice surface of genus zero.
* `Knot.IsSlice.exists_disc`: the parametrised disc.
* `Knot.IsSlice.exists_disc_ne_zero`: it may be taken off the centre of the ball.
-/

open Set Metric Function Filter
open scoped Manifold ContDiff Topology InnerProductSpace Real

namespace Knot.IsSlice

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A slice knot has a slice surface of genus zero. -/
theorem exists_isSurface (hK : IsSlice K) : ∃ S, IsSurface K S 0 := by
  rcases Nat.sInf_eq_zero.1 hK with h | h
  · exact h
  · obtain ⟨S, g, hS⟩ := exists_isSliceSurface K
    exact absurd (show g ∈ ({g | ∃ S, IsSurface K S g} : Set ℕ) from ⟨S, hS⟩)
      (h ▸ notMem_empty g)

/-- A slice knot bounds a parametrised disc in the ball that leaves it transversally. -/
theorem exists_disc (hK : IsSlice K) :
    ∃ d : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ d ∧ InjOn d (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Injective (fderiv ℝ d z)) ∧
      (∀ z, ‖z‖ < 1 → ‖d z‖ < 1) ∧ (∀ θ : ℝ, d (Complex.exp (θ * Complex.I)) = K 0 θ) ∧
      ∀ z, ‖z‖ = 1 → 0 < ⟪d z, fderiv ℝ d z z⟫_ℝ := by
  obtain ⟨S, hS⟩ := hK.exists_isSurface
  obtain ⟨d, hd, hdi, hdd, hdin, hdK, -, hdout⟩ := exists_disc_of_isSurface hS
  exact ⟨d, hd, hdi, hdd, hdin, hdK, hdout⟩

/-- The disc of a slice knot may be moved off the centre of the ball. -/
theorem exists_disc_ne_zero (hK : IsSlice K) :
    ∃ d : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ d ∧ InjOn d (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Injective (fderiv ℝ d z)) ∧
      (∀ z, ‖z‖ < 1 → ‖d z‖ < 1) ∧ (∀ θ : ℝ, d (Complex.exp (θ * Complex.I)) = K 0 θ) ∧
      (∀ z, ‖z‖ = 1 → 0 < ⟪d z, fderiv ℝ d z z⟫_ℝ) ∧ ∀ z ∈ closedBall (0 : ℂ) 1, d z ≠ 0 := by
  obtain ⟨d, hd, hdi, hdd, hdin, hdK, hdout⟩ := hK.exists_disc
  let β : ContDiffBump (0 : EuclideanSpace ℝ (Fin 4)) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  have hβs : ContDiff ℝ ∞ β := β.contDiff
  obtain ⟨M, hM⟩ := (β.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hβs.continuous_fderiv (by simp))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨p, hp, hpb⟩ := (ContDiff.dense_compl_range_of_finrank_lt_finrank (hd.of_le (by simp))
    (by simp [Complex.finrank_real_complex])).exists_mem_open isOpen_ball
    (nonempty_ball.2 (show (0 : ℝ) < min (1 / 4) (1 / (M + 1)) from
      lt_min (by norm_num) (by positivity)) :
      (ball (0 : EuclideanSpace ℝ (Fin 4)) (min (1 / 4) (1 / (M + 1)))).Nonempty)
  rw [mem_ball_zero_iff, lt_min_iff] at hpb
  have hpM : M * ‖p‖ < 1 := by
    have h := hpb.2
    rw [lt_div_iff₀ (by positivity)] at h
    nlinarith [norm_nonneg p]
  set S : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun x => x - β x • p with hS
  have hSd : ∀ x, HasFDerivAt S
      (ContinuousLinearMap.id ℝ _ - (fderiv ℝ β x).smulRight p) x := fun x =>
    (hasFDerivAt_id x).sub ((hβs.differentiable (by simp) x).hasFDerivAt.smul_const p)
  have hsmall : ∀ (a : ℝ) (v : EuclideanSpace ℝ (Fin 4)), |a| ≤ M * ‖v‖ → v = a • p → v = 0 := by
    intro a v ha hv
    have h : ‖v‖ ≤ M * ‖p‖ * ‖v‖ := by
      calc ‖v‖ = |a| * ‖p‖ := by rw [hv, norm_smul, Real.norm_eq_abs]
        _ ≤ M * ‖v‖ * ‖p‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg _)
        _ = _ := by ring
    exact norm_eq_zero.1 (by nlinarith [norm_nonneg v])
  have hSi : Injective S := by
    intro x y e
    refine sub_eq_zero.1 (hsmall (β x - β y) (x - y) ?_ ?_)
    · rw [← Real.norm_eq_abs]
      exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => hβs.differentiable (by simp) z) (fun z _ => hM z) (mem_univ y) (mem_univ x)
    · rw [sub_smul]
      exact sub_eq_sub_iff_sub_eq_sub.1 e
  have hSdi : ∀ x, Injective (fderiv ℝ S x) := by
    intro x
    rw [(hSd x).fderiv, injective_iff_map_eq_zero]
    intro v hv
    exact hsmall (fderiv ℝ β x v) v
      ((Real.norm_eq_abs _).symm.le.trans (((fderiv ℝ β x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hM x) (norm_nonneg v)))) (sub_eq_zero.1 hv)
  have hSball : ∀ x, ‖x‖ < 1 → ‖S x‖ < 1 := by
    intro x hx
    rcases le_or_gt (3 / 4 : ℝ) ‖x‖ with h | h
    · simp only [hS]
      rwa [show β x = 0 from β.zero_of_le_dist (by simpa [β] using h), zero_smul, sub_zero]
    · calc ‖S x‖ ≤ ‖x‖ + ‖β x • p‖ := norm_sub_le _ _
        _ ≤ ‖x‖ + ‖p‖ := by
            rw [norm_smul, Real.norm_of_nonneg β.nonneg]
            linarith [mul_le_of_le_one_left (norm_nonneg p) (β.le_one (x := x))]
        _ < 1 := by linarith [hpb.1]
  have hSeq : ∀ x, ‖x‖ = 1 → S =ᶠ[𝓝 x] id := by
    intro x hx
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
      (show (3 / 4 : ℝ) < ‖x‖ by rw [hx]; norm_num)] with y hy
    rw [hS]
    simp [β.zero_of_le_dist (x := y) (by simpa [β] using le_of_lt hy)]
  have hSp : S p = 0 := by
    rw [hS]
    simp [β.one_of_mem_closedBall (x := p) (by simp [β]; linarith [hpb.1])]
  have hdd' : ∀ z, fderiv ℝ (fun z => S (d z)) z = (fderiv ℝ S (d z)).comp (fderiv ℝ d z) :=
    fun z => ((hSd (d z)).differentiableAt.hasFDerivAt.comp z
      (hd.differentiable (by simp) z).hasFDerivAt).fderiv
  have hone : ∀ z, ‖z‖ = 1 → ‖d z‖ = 1 := fun z hz => by
    obtain ⟨θ, rfl⟩ := (Complex.norm_eq_one_iff z).1 hz
    rw [hdK]
    exact norm_eq_of_mem_sphere _
  refine ⟨fun z => S (d z), (contDiff_id.sub (hβs.smul contDiff_const)).comp hd,
    fun z hz w hw e => hdi hz hw (hSi e), fun z hz => ?_, fun z hz => hSball _ (hdin z hz),
    fun θ => ?_, fun z hz => ?_, fun z _ e => hp ⟨z, hSi (e.trans hSp.symm)⟩⟩
  · rw [hdd']
    exact (hSdi _).comp (hdd z hz)
  · show S (d _) = _
    rw [(hSeq _ (hone _ (Complex.norm_exp_ofReal_mul_I θ))).self_of_nhds, id, hdK]
  · rw [hdd', (hSeq _ (hone z hz)).fderiv_eq, fderiv_id]
    show 0 < ⟪S (d z), fderiv ℝ d z z⟫_ℝ
    rw [(hSeq _ (hone z hz)).self_of_nhds]
    exact hdout z hz

end Knot.IsSlice
