/-
The collar of the exterior of a tube of a link in the 3-sphere is Lipschitz along its lines.
-/
import Canon.Lemmas.Knot.ExteriorCollarHeight
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The collar of a link exterior is Lipschitz along the collar lines

The collar `Knot.Tube.collarMap T` of the boundary tori of the exterior of a tube, in the
stereographic chart, is a smooth function of the collar coordinate; its derivative in that
coordinate is bounded, uniformly on the tori, because the tori are compact.

## Main results

* `Knot.Tube.contDiffOn_flatChart_comp`: the parametrization of the tube, read in the chart, is
  smooth off the core.
* `Knot.Tube.exists_lipschitz_collarMap`: the collar map is Lipschitz in the collar coordinate,
  uniformly on the tori.
-/

open scoped Manifold EuclideanSpace ContDiff

namespace Knot.Tube

variable {n : ℕ} [NeZero n]
  {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The parametrization of the tube followed by the stereographic chart is smooth off the core
of the tube, where it avoids the pole of the chart. -/
theorem contDiffOn_flatChart_comp (T : Tube K) (i : Fin n) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => T.flatChart (T i q)) {q | q.2 ≠ 0} := by
  have h1 := contMDiffOn_of_mem_maximalAtlas
    (Manifold.stereographic'_mem_maximalAtlas (n := 3) (T 0 (0, 0)))
  have h2 : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (fun q : ℝ × ℂ => stereographic' 3 (T 0 (0, 0)) (T i q))
      {q | q.2 ≠ 0} :=
    h1.comp (T.contMDiff_self i).contMDiffOn fun q hq => by
      rw [Set.mem_preimage, stereographic'_source]
      exact T.circleMap_mem_compl_center (x := ((q.1 : AddCircle (2 * Real.pi)), q.2)) hq
  exact contMDiffOn_iff_contDiffOn.1
    ((EuclideanSpace.equiv (Fin 3) ℝ).contDiff.contMDiff.comp_contMDiffOn h2)

/-- The differential of the parametrization of the tube read in the chart is bounded on the
points whose circle coordinate lies in `[0, 2π]` and whose disc coordinate has norm between
`1 / 2` and `3 / 2`, a compact set off the core. -/
theorem exists_norm_fderiv_flatChart_comp_le (T : Tube K) (i : Fin n) :
    ∃ M : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∀ w : ℂ, 1 / 2 ≤ ‖w‖ → ‖w‖ ≤ 3 / 2 →
      ‖fderiv ℝ (fun q : ℝ × ℂ => T.flatChart (T i q)) (t, w)‖ ≤ M := by
  have hU : IsOpen {q : ℝ × ℂ | q.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
  have hd := (T.contDiffOn_flatChart_comp i).continuousOn_fderiv_of_isOpen hU (by simp)
  have hQ : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ
      (Metric.closedBall (0 : ℂ) (3 / 2) \ Metric.ball (0 : ℂ) (1 / 2))) :=
    isCompact_Icc.prod ((isCompact_closedBall 0 _).diff Metric.isOpen_ball)
  obtain ⟨M, hM⟩ := hQ.exists_bound_of_continuousOn (hd.mono fun q hq => by
    have h := hq.2.2
    rw [Metric.mem_ball, dist_zero_right, not_lt] at h
    exact norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) h))
  refine ⟨M, fun t ht w h1 h2 => hM (t, w) ⟨ht, ?_, ?_⟩⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact h2
  · rw [Metric.mem_ball, dist_zero_right, not_lt]
    exact h1

/-- The collar map is Lipschitz in the collar coordinate, uniformly on the tori. -/
theorem exists_lipschitz_collarMap (T : Tube K) :
    ∃ L : ℝ, ∀ b, ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ s' ∈ Set.Icc (-1 : ℝ) 1,
      ‖T.collarMap (b, s) - T.collarMap (b, s')‖ ≤ L * |s - s'| := by
  choose M hM using T.exists_norm_fderiv_flatChart_comp_le
  obtain ⟨M₀, hM₀⟩ := Finite.exists_le M
  refine ⟨M₀ * (1 / 2), ?_⟩
  rintro ⟨i, θ, u⟩ s hs s' hs'
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Set.Icc (0 : ℝ) (0 + 2 * Real.pi),
      (t : AddCircle (2 * Real.pi)) = θ := by
    have h : θ ∈ ((↑) : ℝ → AddCircle (2 * Real.pi)) '' Set.Icc 0 (0 + 2 * Real.pi) := by
      rw [AddCircle.coe_image_Icc_eq]
      exact Set.mem_univ θ
    exact h
  rw [zero_add] at ht
  have hU : IsOpen {q : ℝ × ℂ | q.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
  have hn : ∀ σ ∈ Set.Icc (-1 : ℝ) 1, ‖((1 + σ / 2 : ℝ) : ℂ) * (u : ℂ)‖ = 1 + σ / 2 :=
    fun σ hσ => norm_collar_mul u (by linarith [hσ.1])
  have hderiv : ∀ σ ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivWithinAt (fun σ : ℝ => T.collarMap ((i, (t : AddCircle (2 * Real.pi)), u), σ))
        (fderiv ℝ (fun q : ℝ × ℂ => T.flatChart (T i q)) (t, ((1 + σ / 2 : ℝ) : ℂ) * (u : ℂ))
          (0, ((1 / 2 : ℝ) : ℂ) * (u : ℂ))) (Set.Icc (-1) 1) σ := by
    intro σ hσ
    have hmem : ((t, ((1 + σ / 2 : ℝ) : ℂ) * (u : ℂ)) : ℝ × ℂ) ∈ {q : ℝ × ℂ | q.2 ≠ 0} := by
      show ((1 + σ / 2 : ℝ) : ℂ) * (u : ℂ) ≠ 0
      rw [← norm_pos_iff, hn σ hσ]
      linarith [hσ.1]
    have h1 : HasFDerivAt (fun q : ℝ × ℂ => T.flatChart (T i q))
        (fderiv ℝ (fun q : ℝ × ℂ => T.flatChart (T i q)) (t, ((1 + σ / 2 : ℝ) : ℂ) * (u : ℂ)))
        (t, ((1 + σ / 2 : ℝ) : ℂ) * (u : ℂ)) :=
      (((T.contDiffOn_flatChart_comp i).differentiableOn (by simp)).differentiableAt
        (hU.mem_nhds hmem)).hasFDerivAt
    have h2 : HasDerivAt (fun σ : ℝ => ((1 + σ / 2 : ℝ) : ℂ) * (u : ℂ))
        (((1 / 2 : ℝ) : ℂ) * (u : ℂ)) σ := by
      have h3 : HasDerivAt (fun σ : ℝ => 1 + σ / 2) (1 / 2) σ :=
        ((hasDerivAt_id σ).div_const 2).const_add 1
      exact h3.ofReal_comp.mul_const (u : ℂ)
    have h4 : HasDerivAt (fun σ : ℝ => ((t, ((1 + σ / 2 : ℝ) : ℂ) * (u : ℂ)) : ℝ × ℂ))
        (0, ((1 / 2 : ℝ) : ℂ) * (u : ℂ)) σ := (hasDerivAt_const σ t).prodMk h2
    exact (h1.comp_hasDerivAt σ h4).hasDerivWithinAt
  have hbound : ∀ σ ∈ Set.Icc (-1 : ℝ) 1,
      ‖fderiv ℝ (fun q : ℝ × ℂ => T.flatChart (T i q)) (t, ((1 + σ / 2 : ℝ) : ℂ) * (u : ℂ))
        (0, ((1 / 2 : ℝ) : ℂ) * (u : ℂ))‖ ≤ M₀ * (1 / 2) := by
    intro σ hσ
    have h1 := hM i t ht (((1 + σ / 2 : ℝ) : ℂ) * (u : ℂ)) (by rw [hn σ hσ]; linarith [hσ.1])
      (by rw [hn σ hσ]; linarith [hσ.2])
    have h2 : ‖((0 : ℝ), ((1 / 2 : ℝ) : ℂ) * (u : ℂ))‖ = 1 / 2 := by
      rw [Prod.norm_def, norm_zero, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
        Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact max_eq_right (by norm_num)
    calc _ ≤ ‖fderiv ℝ (fun q : ℝ × ℂ => T.flatChart (T i q))
          (t, ((1 + σ / 2 : ℝ) : ℂ) * (u : ℂ))‖ * ‖((0 : ℝ), ((1 / 2 : ℝ) : ℂ) * (u : ℂ))‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ M₀ * (1 / 2) := by
          rw [h2]
          exact mul_le_mul_of_nonneg_right (h1.trans (hM₀ i)) (by norm_num)
  have h := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    hs' hs
  rwa [Real.norm_eq_abs] at h

end Knot.Tube
