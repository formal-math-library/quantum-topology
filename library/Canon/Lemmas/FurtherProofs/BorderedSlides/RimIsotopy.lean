/-
A circle around both holes of a pair of pants is moved to the outer rim.
-/
import Canon.Lemmas.FloerAnalysis.BP.CircleIsotopyExtension
import Canon.Lemmas.FloerAnalysis.BP.DiscTheorem
import Canon.Lemmas.FloerAnalysis.ISO.Fingers
import Canon.Lemmas.FurtherProofs.BorderedSlides.RoundedCircle
import Canon.Lemmas.FurtherProofs.BorderedSlides.RoundPants

/-!
# Circles around the holes and the outer rim

A smooth circle in a pair of pants of a surface that goes around both holes is moved to the outer
rim by an isotopy of the surface that fixes a given closed set off the pants outside the circle.

## Main results

* `FurtherProofs.BorderedSlides.exists_ambientIsotopy_rim`: the isotopy.
-/

open Set Function Metric
open FloerAnalysis
open FloerAnalysis.HS (PantsShape roundForm roundCircle)
open FloerAnalysis.Isotopy (AmbientIsotopy)
open scoped Manifold ContDiff

namespace FurtherProofs.BorderedSlides

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [CompactSpace X] {f : ℂ → X} {O : Set ℂ} {p : PantsShape}

/-- **A circle around both holes** of a pair of pants is moved to the outer rim. -/
theorem exists_ambientIsotopy_rim (hf : BP.IsDisc f O) (hpO : p.pants ⊆ O) {γ : Circle → ℂ}
    (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ)
    (hin : range γ ⊆ {z | roundForm p.outLeft p.outRight z < 0})
    (hsub : {z | roundForm p.outLeft p.outRight z ≤ 0} \ Jordan.inside (range γ) ⊆ p.pants)
    {avoid : Set X} (ha : IsClosed avoid)
    (hd : Disjoint (f '' ({z | roundForm p.outLeft p.outRight z ≤ 0} \ Jordan.inside (range γ)))
      avoid) :
    ∃ Φ : AmbientIsotopy 𝓘(ℝ, ℂ) avoid,
      Φ.map 1 '' (f '' range γ) = f '' roundCircle p.outLeft p.outRight := by
  have hlt : p.outLeft < p.outRight := p.outLeft_lt.trans (p.old_lt.trans (p.oldRight_lt.trans
    (p.kept_lt.trans p.keptRight_lt)))
  have hr : 0 < (p.outRight - p.outLeft) / 2 := by linarith
  set c : ℂ := (((p.outLeft + p.outRight) / 2 : ℝ) : ℂ)
  have hball : {z | roundForm p.outLeft p.outRight z < 0} =
      ball c ((p.outRight - p.outLeft) / 2) := Set.ext fun z => by
    rw [mem_ofPred_eq, HS.roundForm_eq_norm, sub_neg, mem_ball_iff_norm,
      sq_lt_sq₀ (norm_nonneg _) hr.le]
  have hclosed : {z | roundForm p.outLeft p.outRight z ≤ 0} =
      closedBall c ((p.outRight - p.outLeft) / 2) := Set.ext fun z => by
    rw [mem_ofPred_eq, HS.roundForm_eq_norm, sub_nonpos, mem_closedBall_iff_norm,
      sq_le_sq₀ (norm_nonneg _) hr.le]
  have hsphere : roundCircle p.outLeft p.outRight = sphere c ((p.outRight - p.outLeft) / 2) :=
    Set.ext fun z => HS.roundForm_eq_zero_iff hlt.le z
  rw [hball] at hin
  rw [hclosed] at hsub hd
  obtain ⟨D, hD, hD', hD0, hDfix, hDc⟩ := BP.exists_diffeotopy_of_isSmoothCircleIsotopy ha
    isCompact_univ (subset_univ _) (isSmoothCircleIsotopy_rim (κ := fun _ : Fin 1 => f ∘ γ)
      (κ' := fun _ : Fin 1 => f ∘ HS.roundCurve p.outLeft p.outRight) (j := 0) hf.isOpen
      hf.contMDiffOn (fun z hz => (BP.bijective_of_det_ne_zero (hf.det_pos z hz).ne').1) hf.injOn
      hγ hin (hsub.trans hpO) hd (fun l hl => absurd (Subsingleton.elim l 0) hl)
      (fun l m h => absurd (Subsingleton.elim l m) h)
      (fun l hl => absurd (Subsingleton.elim l 0) hl)
      (fun l hl => absurd (Subsingleton.elim l 0) hl) (range_comp f γ)
      (by rw [range_comp, HS.range_roundCurve hlt, hsphere]))
  refine ⟨⟨D, hD, hD', hD0, hDfix⟩, ?_⟩
  obtain ⟨i, hi⟩ := hDc.subset ⟨0, rfl⟩
  rw [← range_comp f γ, ← HS.range_roundCurve hlt, ← range_comp f]
  exact hi.symm

end FurtherProofs.BorderedSlides
