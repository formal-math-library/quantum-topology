/-
Short translations in a ball of a chart.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Stability.AdaptedChart

/-!
# Short translations in a chart

In a ball of a chart the short translations of a smaller ball are times-one maps of flows which are
at rest off the ball and move no point further than the translation.

## Main results

* `FurtherTheory.FloerNaturality.exists_chartTranslation`
-/

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace FurtherTheory.FloerNaturality

open Canon Canon.MorseDynamics

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M]
  {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}

omit [T2Space M] [CompactSpace M] in
/-- The velocity of an orbit in a chart. -/
theorem hasDerivAt_orbit_chart {Y : M → EuclideanSpace ℝ (Fin n)} {ψ : ℝ → M → M}
    (hψ : IsFlowOf ψ Y) (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) {x : M} {t : ℝ}
    (ht : ψ t x ∈ e.source) :
    HasDerivAt (fun s => e (ψ s x)) (differential (𝓡 n) (𝓡 n) e (ψ t x) (Y (ψ t x))) t := by
  have h : HasFDerivAt (fun s => e (ψ s x)) ((differential (𝓡 n) (𝓡 n) e (ψ t x)).comp
      ((1 : ℝ →L[ℝ] ℝ).smulRight (Y (ψ t x)))) t := hasMFDerivAt_iff_hasFDerivAt.1
    (((contMDiffAt_of_mem_maximalAtlas he ht).mdifferentiableAt (by simp)).hasMFDerivAt.comp t
      (hψ.isIntegralCurve x t))
  exact h.hasDerivAt.congr_deriv (by simp)

/-- A short translation of a ball of a chart is the time-one map of a flow which is at rest off a
larger ball and moves no point further. -/
theorem exists_chartTranslation (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) (hc : closedBall c (3 * r) ⊆ e.target)
    (v : EuclideanSpace ℝ (Fin n)) :
    ∃ (Y : M → EuclideanSpace ℝ (Fin n)) (ψ : ℝ → M → M),
      ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 n) M)) ∧
      IsFlowOf ψ Y ∧ (∀ x ∉ e.symm '' closedBall c (3 * r), Y x = 0) ∧
      (∀ y ∈ closedBall c (3 * r), ∃ z ∈ closedBall c (3 * r),
        ψ 1 (e.symm y) = e.symm z ∧ ‖z - y‖ ≤ ‖v‖) ∧
      (‖v‖ ≤ r → ∀ y ∈ closedBall c r, ψ 1 (e.symm y) = e.symm (y + v)) := by
  let χ : ContDiffBump c := ⟨2 * r, 3 * r, by linarith, by linarith⟩
  set w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y => χ y • v
  have hw : ContDiff ℝ ∞ w := χ.contDiff.smul contDiff_const
  have hw0 : ∀ y ∉ closedBall c (3 * r), w y = 0 := fun y hy => by
    simp only [w]
    rw [χ.zero_of_le_dist (not_le.1 fun h => hy h).le, zero_smul]
  have hY := contMDiff_chartPush he hw hc (isCompact_closedBall c (3 * r)) hw0
  obtain ⟨ψ, hψ⟩ := exists_isFlowOf hY
  have hY0 : ∀ x ∉ e.symm '' closedBall c (3 * r), chartPush e w x = 0 := fun x hx =>
    chartPush_eq_zero hw0 hx
  -- the orbits stay in the ball
  have hstay : ∀ y ∈ closedBall c (3 * r), ∀ t,
      ψ t (e.symm y) ∈ e.symm '' closedBall c (3 * r) := by
    intro y hy t
    by_contra h
    have h1 := hψ.eq_self_of_field_eq_zero hY (hY0 _ h) (-t)
    rw [hψ.neg_apply] at h1
    exact h (h1 ▸ ⟨y, hy, rfl⟩)
  have hsrc : ∀ y ∈ closedBall c (3 * r), ∀ t, ψ t (e.symm y) ∈ e.source := fun y hy t => by
    obtain ⟨z, hz, hzt⟩ := hstay y hy t
    exact hzt ▸ e.map_target (hc hz)
  have hder : ∀ y ∈ closedBall c (3 * r), ∀ t,
      HasDerivAt (fun s => e (ψ s (e.symm y))) (w (e (ψ t (e.symm y)))) t := fun y hy t => by
    have h := hasDerivAt_orbit_chart hψ he (hsrc y hy t)
    rwa [differential_chartPush he w (hsrc y hy t)] at h
  have h0 : ∀ y ∈ closedBall c (3 * r), e (ψ 0 (e.symm y)) = y := fun y hy => by
    rw [hψ.map_zero, e.right_inv (hc hy)]
  have hmove : ∀ y ∈ closedBall c (3 * r), ∀ t ∈ Icc (0 : ℝ) 1,
      ‖e (ψ t (e.symm y)) - y‖ ≤ ‖v‖ := fun y hy t ht => by
    have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => e (ψ s (e.symm y))) (C := ‖v‖)
      (fun s _ => (hder y hy s).hasDerivWithinAt) (fun s _ => by
        simp only [w]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg χ.nonneg]
        exact mul_le_of_le_one_left (norm_nonneg v) χ.le_one) (left_mem_Icc.2 zero_le_one) ht
    rw [h0 y hy, sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1] at h
    exact h.trans (mul_le_of_le_one_right (norm_nonneg v) ht.2)
  refine ⟨chartPush e w, ψ, hY, hψ, hY0, fun y hy => ?_, fun hv y hy => ?_⟩
  · obtain ⟨z, hz, hzt⟩ := hstay y hy 1
    refine ⟨z, hz, hzt.symm, ?_⟩
    have h := hmove y hy 1 (right_mem_Icc.2 zero_le_one)
    rwa [← hzt, e.right_inv (hc hz)] at h
  · have hy3 : y ∈ closedBall c (3 * r) := closedBall_subset_closedBall (by linarith) hy
    have h1 : ∀ t ∈ Icc (0 : ℝ) 1, w (e (ψ t (e.symm y))) = v := fun t ht => by
      simp only [w]
      rw [χ.one_of_mem_closedBall, one_smul]
      rw [mem_closedBall, dist_eq_norm] at hy ⊢
      calc ‖e (ψ t (e.symm y)) - c‖ = ‖(e (ψ t (e.symm y)) - y) + (y - c)‖ := by abel_nf
        _ ≤ ‖v‖ + r := (norm_add_le _ _).trans (add_le_add (hmove y hy3 t ht) hy)
        _ ≤ 2 * r := by linarith
    have h2 : e (ψ 1 (e.symm y)) = y + v := by
      have h3 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun s => e (ψ s (e.symm y)) - s • v) (f' := fun _ => 0) (C := 0)
        (fun s hs => by
          have h := ((hder y hy3 s).sub ((hasDerivAt_id s).smul_const v)).hasDerivWithinAt
            (s := Icc (0 : ℝ) 1)
          rwa [h1 s hs, one_smul, sub_self] at h) (fun s _ => by simp)
        (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
      rw [zero_mul, norm_le_zero_iff, h0 y hy3, sub_eq_zero] at h3
      simpa [sub_eq_iff_eq_add] using h3
    rw [← h2, e.left_inv (hsrc y hy3 1)]

end FurtherTheory.FloerNaturality

end
