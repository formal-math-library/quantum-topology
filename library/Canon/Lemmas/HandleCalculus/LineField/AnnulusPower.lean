/-
Functions without zeros on closed annuli.
-/
import Canon.Lemmas.HandleCalculus.LineField.PuncturedTube

/-!
# Functions without zeros on an annulus

A continuous complex function without zeros on a closed annulus about the origin is an integral
power times the exponential of a continuous function, and along curves in the annulus its
logarithm changes accordingly.

## Main statements

* `Complex.exists_zpow_mul_exp_annulus`: the decomposition.
* `Complex.logChange_zpow_mul_exp_annulus`: the change of the logarithm.
-/

open Set

namespace Complex

/-- The closed annulus about the origin with radii `δ` and `R`. -/
def closedAnnulus (δ R : ℝ) : Set ℂ :=
  {w | δ ≤ ‖w‖ ∧ ‖w‖ ≤ R}

/-- A continuous function without zeros on a closed annulus about the origin is an integral power
times the exponential of a continuous function. -/
theorem exists_zpow_mul_exp_annulus {F : ℂ → ℂ} {δ R : ℝ} (hδ : 0 < δ) (hδR : δ ≤ R)
    (hF : ContinuousOn F (closedAnnulus δ R)) (h0 : ∀ w ∈ closedAnnulus δ R, F w ≠ 0) :
    ∃ (m : ℤ) (l : ℂ → ℂ), ContinuousOn l (closedAnnulus δ R) ∧
      ∀ w ∈ closedAnnulus δ R, F w = w ^ m * exp (l w) := by
  let ψ : ℂ → ℂ := fun w => ((max δ (min R ‖w‖) / ‖w‖ : ℝ) : ℂ) * w
  let S : Set (ℂ × ℂ) := ({0} : Set ℂ) ×ˢ (Metric.ball (0 : ℂ) (R + 1) \ {0})
  have hψ : ∀ w : ℂ, w ≠ 0 → ‖ψ w‖ = max δ (min R ‖w‖) := fun w hw => by
    have hpos : 0 ≤ max δ (min R ‖w‖) := hδ.le.trans (le_max_left _ _)
    rw [norm_mul, norm_real, Real.norm_of_nonneg (div_nonneg hpos (norm_nonneg _)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hw)]
  have hmaps : MapsTo (fun p : ℂ × ℂ => ψ p.2) S (closedAnnulus δ R) := fun p hp => by
    have hw : p.2 ≠ 0 := hp.2.2
    exact ⟨by rw [hψ _ hw]; exact le_max_left _ _,
      by rw [hψ _ hw]; exact max_le hδR (min_le_left _ _)⟩
  have hψc : ContinuousOn (fun p : ℂ × ℂ => ψ p.2) S := by
    refine (continuous_ofReal.comp_continuousOn ?_).mul continuousOn_snd
    exact ((continuous_const.max (continuous_const.min continuous_snd.norm)).continuousOn).div
      continuous_snd.norm.continuousOn fun p hp => norm_ne_zero_iff.2 hp.2.2
  obtain ⟨m, l, hl, hlF⟩ := exists_zpow_mul_exp (V := ℂ) (convex_singleton (0 : ℂ))
    (show (0 : ℝ) < R + 1 by linarith) (F := fun p : ℂ × ℂ => F (ψ p.2)) (hF.comp hψc hmaps)
    fun p hp => h0 _ (hmaps hp)
  have hin : MapsTo (fun w : ℂ => ((0 : ℂ), w)) (closedAnnulus δ R) S := fun w hw =>
    ⟨rfl, mem_ball_zero_iff.2 (by linarith [hw.2]), fun e => by
      rw [show w = 0 from e] at hw
      linarith [hw.1.trans_eq norm_zero]⟩
  refine ⟨m, fun w => l (0, w), hl.comp (continuous_const.prodMk continuous_id).continuousOn hin,
    fun w hw => ?_⟩
  have e : ψ w = w := by
    simp only [ψ, min_eq_right hw.2, max_eq_right hw.1,
      div_self (hδ.trans_le hw.1).ne', ofReal_one, one_mul]
  have := hlF _ (hin hw)
  simpa [e] using this

/-- Along a curve in the annulus the logarithm of `w ^ m * exp (l w)` changes by `m` times that of
the curve and the difference of `l` at the ends. -/
theorem logChange_zpow_mul_exp_annulus {F l : ℂ → ℂ} {δ R : ℝ} (hδ : 0 < δ) {m : ℤ}
    (hl : ContinuousOn l (closedAnnulus δ R))
    (h : ∀ w ∈ closedAnnulus δ R, F w = w ^ m * exp (l w)) {γ : unitInterval → ℂ}
    (hγ : Continuous γ) (hmem : ∀ t, γ t ∈ closedAnnulus δ R) :
    logChange (fun t => F (γ t)) = m * logChange γ + (l (γ 1) - l (γ 0)) := by
  have hne : ∀ t, γ t ≠ 0 := fun t e => by
    linarith [(hmem t).1.trans_eq ((congrArg (‖·‖) e).trans norm_zero)]
  exact logChange_zpow_mul_exp (S := {p : ℂ × ℂ | p.2 ∈ closedAnnulus δ R})
    (fun p hp e => by linarith [(show δ ≤ ‖p.2‖ from hp.1).trans_eq (by rw [e, norm_zero])])
    (F := fun p => F p.2) (l := fun p => l p.2) (hl.comp continuousOn_snd fun p hp => hp)
    (fun p hp => h _ hp) (γ := fun t => ((0 : ℂ), γ t)) (continuous_const.prodMk hγ) hmem

end Complex
