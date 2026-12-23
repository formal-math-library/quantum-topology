/-
The derivatives of means at a disc near two spliced discs.
-/
import Canon.Lemmas.FloerApplications.Signs.GluedCutSign
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Glue

/-!
# Derivatives of means near two spliced discs

In chart families in which the submersions of two conditions are affine, the derivatives of the
means at a disc near the two discs moved apart are those at the two discs.

## Main results

* `SeidelSmith.MeanCondition.IsStraightenedAlong.form_eq`: the derivative of an affine submersion.
* `SeidelSmith.MeanCondition.exists_slope_fst`, `SeidelSmith.MeanCondition.exists_slope_snd`: the
  derivatives of the means.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf)

noncomputable section

namespace SeidelSmith.MeanCondition

variable {d k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {Tα Tβ : Set X}
  {x y z : X} {p : ℝ≥0∞} [Fact (1 ≤ p)] {h : MeanCondition d X k}
  {Φ Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W W₁ W₂ : Set ((ℝ × ℝ) × X)} {ρ R K : ℝ}
  {hW : GLUA.IsJetSpace (StripSections d p) GLUA.isTimeInvariant_strip K}
  {u : C(closedBall (0 : ℂ) 1, X)}

/-- An affine submersion has one derivative along the fibres of the chart family. -/
theorem IsStraightenedAlong.form_eq {u : ℝ × ℝ → X} (hL : h.IsStraightenedAlong Φ ρ u)
    (hΦ : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {q : ℝ × ℝ} (hq : q ∈ h.support) {b : Fin d → ℂ}
    (hb : b ∈ ball (0 : Fin d → ℂ) ρ) (v : Fin d → ℂ) :
    h.form q (Φ (q, b)) (GLUB.fibreDeriv Φ (q, b) v) =
      h.form q (u q) (GLUB.fibreDeriv Φ (q, 0) v) := by
  have h1 := hasFDerivAt_fibre (h := h) hΦ (hΦ.subset_source ⟨h.support_subset_strip hq, hb⟩)
    ((hL q hq).2 b hb).1
  have h2 : HasFDerivAt (fun w => h.toFun (q, Φ (q, w)))
      ((h.form q (u q)).comp (GLUB.fibreDeriv Φ (q, 0))) b :=
    (((h.form q (u q)).comp (GLUB.fibreDeriv Φ (q, 0))).hasFDerivAt.const_add
      (h.toFun (q, u q))).congr_of_eventuallyEq
        (eventually_of_mem (isOpen_ball.mem_nhds hb) fun w hw => ((hL q hq).2 w hw).2)
  exact DFunLike.congr_fun (h1.unique h2) v

/-- The derivative of the moved mean at a section of a chart family that is the moved one where the
mean is taken. -/
theorem IsStraightenedAlong.slope_moved_eq (hL : h.IsStraightenedAlong Φ₁ ρ (stripForm u))
    (hD : IsDiscChart Tα Tβ x y Φ₁ Ψ₁ V₁ W₁ ρ R) {ξ : StripSections d p} (hξ : IsSectionOf Φ₁ ρ ξ u)
    {w : C(closedBall (0 : ℂ) 1, X)} {η : StripSections d p} (hη : IsSectionOf Φ ρ η w) {c : ℝ}
    (hc : ∀ q ∈ h.support, ∀ b ∈ ball (0 : Fin d → ℂ) ρ, Φ (q + (0, c), b) = Φ₁ (q, b) ∧
      GLUB.fibreDeriv Φ (q + (0, c), b) = GLUB.fibreDeriv Φ₁ (q, b)) (κ : StripSections d p) :
    (h.moved c).slope (stripForm w)
        (fun q => GLUB.fibreDeriv Φ (q, CR.rep η q) (CR.rep κ q)) =
      h.slope (stripForm u)
        fun q => GLUB.fibreDeriv Φ₁ (q, CR.rep ξ q) (CR.rep (hW.shift c κ) q) := by
  rw [slope_moved]
  refine integral_congr_ae (h.ae_mem_support.mono fun q hq => congrArg (h.coeff q) ?_)
  have hqs := h.support_subset_strip hq
  have hqc : q + (0, c) ∈ HeegaardFloer.strip := ⟨by simpa using hqs.1, mem_univ _⟩
  have hb := hη.mem_ball (q + (0, c))
  have h0 : CR.rep ξ q = 0 := by rw [← (hξ.eq_inverse hD hqs).2, hL.inverse_eq_zero hD hq]
  simp only [hη.2 _ hqc, (hc q hq _ hb).1, (hc q hq _ hb).2, h0]
  rw [hL.form_eq hD hq hb, FarFloer.Signs.rep_shift hW c κ hqs]
  simp [Prod.add_def]

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  (hj : GLUB.IsJoinedChart Tα Tβ x y z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R)
include hj

/-- **The derivative of a mean of the first disc** near two spliced discs. -/
theorem exists_slope_fst (hL : h.IsStraightenedAlong Φ₁ ρ (stripForm u)) {ξ : StripSections d p}
    (hξ : IsSectionOf Φ₁ ρ ξ u) : ∀ᶠ T in atTop, ∀ (w : C(closedBall (0 : ℂ) 1, X))
      (η : StripSections d p), IsSectionOf (GLUB.glueTime T Φ₁ Φ₂) ρ η w → ∀ κ : StripSections d p,
        (h.moved (-T)).slope (stripForm w)
            (fun q => GLUB.fibreDeriv (GLUB.glueTime T Φ₁ Φ₂) (q, CR.rep η q) (CR.rep κ q)) =
          h.slope (stripForm u)
            fun q => GLUB.fibreDeriv Φ₁ (q, CR.rep ξ q) (CR.rep (hW.shift (-T) κ) q) := by
  obtain ⟨M, hM⟩ := h.isCompact_support.isBounded.subset_closedBall (0 : ℝ × ℝ)
  filter_upwards [eventually_gt_atTop R, eventually_ge_atTop M] with T hTR hTM w η hη κ
  refine hL.slope_moved_eq hj.fst hξ hη (fun q hq b hb => ?_) κ
  have h1 : (q + (0, -T)).2 ≤ 0 := by
    have := (le_abs_self q.2).trans ((Real.norm_eq_abs q.2 ▸ norm_snd_le q).trans
      (mem_closedBall_zero_iff.1 (hM hq)))
    simp only [Prod.snd_add]
    linarith
  have h2 : q + (0, -T) + (0, T) = q := by simp [add_assoc]
  refine ⟨?_, ?_⟩
  · simp only [GLUB.glueTime]
    rw [if_pos h1, h2]
  · rw [FarFloer.Signs.fibreDeriv_glue hj hTR ⟨by simpa using (h.support_subset_strip hq).1,
      mem_univ _⟩ hb, if_pos h1, h2]

/-- **The derivative of a mean of the second disc** near two spliced discs. -/
theorem exists_slope_snd (hL : h.IsStraightenedAlong Φ₂ ρ (stripForm u)) {ξ : StripSections d p}
    (hξ : IsSectionOf Φ₂ ρ ξ u) : ∀ᶠ T in atTop, ∀ (w : C(closedBall (0 : ℂ) 1, X))
      (η : StripSections d p), IsSectionOf (GLUB.glueTime T Φ₁ Φ₂) ρ η w → ∀ κ : StripSections d p,
        (h.moved T).slope (stripForm w)
            (fun q => GLUB.fibreDeriv (GLUB.glueTime T Φ₁ Φ₂) (q, CR.rep η q) (CR.rep κ q)) =
          h.slope (stripForm u)
            fun q => GLUB.fibreDeriv Φ₂ (q, CR.rep ξ q) (CR.rep (hW.shift T κ) q) := by
  obtain ⟨M, hM⟩ := h.isCompact_support.isBounded.subset_closedBall (0 : ℝ × ℝ)
  filter_upwards [eventually_gt_atTop R, eventually_gt_atTop M] with T hTR hTM w η hη κ
  refine hL.slope_moved_eq hj.snd hξ hη (fun q hq b hb => ?_) κ
  have h1 : ¬ (q + (0, T)).2 ≤ 0 := by
    have := (neg_le_abs q.2).trans ((Real.norm_eq_abs q.2 ▸ norm_snd_le q).trans
      (mem_closedBall_zero_iff.1 (hM hq)))
    simp only [Prod.snd_add]
    linarith
  have h2 : q + (0, T) + (0, -T) = q := by simp [add_assoc]
  refine ⟨?_, ?_⟩
  · simp only [GLUB.glueTime]
    rw [if_neg h1, h2]
  · rw [FarFloer.Signs.fibreDeriv_glue hj hTR ⟨by simpa using (h.support_subset_strip hq).1,
      mem_univ _⟩ hb, if_neg h1, h2]

end SeidelSmith.MeanCondition
