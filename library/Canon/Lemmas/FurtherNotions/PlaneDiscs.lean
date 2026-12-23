/-
Embeddings of the plane into itself and into surfaces.
-/
import Canon.Lemmas.RibbonGraph.Surface.Diagram
import Canon.Lemmas.RibbonGraph.Surface.Induced
import Canon.Lemmas.RibbonGraph.Surface.OrientedChart
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Embeddings of the plane into itself and into surfaces

## Main results

* `FurtherNotions.PlaneDiscs.det_mfderiv`: the determinant of the differential of a map of the plane.
* `FurtherNotions.PlaneDiscs.det_mfderiv_fst`: that of a map `(x, y) ↦ (g x, y)`.
* `FurtherNotions.PlaneDiscs.hasFDerivAt_shear`, `FurtherNotions.PlaneDiscs.contMDiff_shear`,
  `FurtherNotions.PlaneDiscs.det_mfderiv_shear_pos`, `FurtherNotions.PlaneDiscs.shear_injective`: the
  embedding `(x, y) ↦ (x e^y, y)`.
* `FurtherNotions.PlaneDiscs.exists_pos_injOn_of_norm_fderiv_sub_lt`: maps of a convex set whose
  differentials are near one linear map.
* `FurtherNotions.PlaneDiscs.det_fderiv_chart_comp_pos_iff`: orientation can be seen in a chart.
-/

open RibbonGraphB Set
open scoped ContDiff Manifold

noncomputable section

namespace FurtherNotions.PlaneDiscs

/-- The determinant of the differential of a map of the plane. -/
theorem det_mfderiv {f : ℝ × ℝ → ℝ × ℝ} {L : ℝ × ℝ →L[ℝ] ℝ × ℝ} {p : ℝ × ℝ}
    (h : HasFDerivAt f L p) : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det =
      (L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2 :=
  (congrArg ContinuousLinearMap.det (mfderiv_eq_fderiv.trans h.fderiv)).trans (det_plane L)

/-- The differential of a map `(x, y) ↦ (g x, y)`. -/
theorem hasFDerivAt_fst {g : ℝ → ℝ} {g' : ℝ} {p : ℝ × ℝ} (h : HasDerivAt g g' p.1) :
    HasFDerivAt (fun p : ℝ × ℝ => (g p.1, p.2))
      ((g' • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
  (h.comp_hasFDerivAt p _root_.hasFDerivAt_fst).prodMk hasFDerivAt_snd

/-- Its determinant is the derivative of `g`. -/
theorem det_mfderiv_fst {g : ℝ → ℝ} {g' : ℝ} {p : ℝ × ℝ} (h : HasDerivAt g g' p.1) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => (g p.1, p.2)) p :
      ℝ × ℝ →L[ℝ] ℝ × ℝ).det = g' := by
  rw [det_mfderiv (hasFDerivAt_fst h)]
  simp

/-- The differential of the map `(x, y) ↦ (x e^y, y)`. -/
theorem hasFDerivAt_shear (p : ℝ × ℝ) : HasFDerivAt
    (fun p : ℝ × ℝ => (p.1 * Real.exp p.2, p.2)) ((p.1 • Real.exp p.2 •
      ContinuousLinearMap.snd ℝ ℝ ℝ + Real.exp p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
  (_root_.hasFDerivAt_fst.mul hasFDerivAt_snd.exp).prodMk hasFDerivAt_snd

/-- The map `(x, y) ↦ (x e^y, y)` is smooth. -/
theorem contMDiff_shear : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
    fun p : ℝ × ℝ => (p.1 * Real.exp p.2, p.2) :=
  ((contDiff_fst.mul contDiff_snd.exp).prodMk contDiff_snd).contMDiff

/-- It preserves the orientation. -/
theorem det_mfderiv_shear_pos (p : ℝ × ℝ) : 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
    (fun p : ℝ × ℝ => (p.1 * Real.exp p.2, p.2)) p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det := by
  rw [det_mfderiv (hasFDerivAt_shear p)]
  simp [Real.exp_pos]

/-- It is injective. -/
theorem shear_injective {p q : ℝ × ℝ}
    (h : (p.1 * Real.exp p.2, p.2) = (q.1 * Real.exp q.2, q.2)) : p = q := by
  obtain ⟨h1, h2⟩ := Prod.mk.injEq _ _ _ _ ▸ h
  rw [h2] at h1
  exact Prod.ext (mul_right_cancel₀ (Real.exp_pos q.2).ne' h1) h2

/-- On a convex set, a map whose differentials are near one linear map that preserves the
orientation is an embedding that preserves the orientation. -/
theorem exists_pos_injOn_of_norm_fderiv_sub_lt {A : ℝ × ℝ →L[ℝ] ℝ × ℝ} (hA : 0 < A.det) :
    ∃ κ > 0, ∀ (h : ℝ × ℝ → ℝ × ℝ) (Q : Set (ℝ × ℝ)), Convex ℝ Q →
      (∀ p ∈ Q, DifferentiableAt ℝ h p) → (∀ p ∈ Q, ‖fderiv ℝ h p - A‖ < κ) →
        InjOn h Q ∧ ∀ p ∈ Q, 0 < (fderiv ℝ h p).det := by
  obtain ⟨κ, hκ, hdet⟩ := Metric.isOpen_iff.1 (isOpen_lt continuous_const
    (ContinuousLinearMap.continuous_det (𝕜 := ℝ) (E := ℝ × ℝ))) A hA
  obtain ⟨K, hK, hAK⟩ := LinearMap.exists_antilipschitzWith (A : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)
    (LinearMap.ker_eq_bot.2 (LinearMap.equivOfDetNeZero A.toLinearMap hA.ne').injective)
  refine ⟨min κ (1 / (2 * K)), by positivity, fun h Q hQ hd hb => ⟨fun p hp q hq hpq => ?_,
    fun p hp => hdet (mem_ball_iff_norm.2 ((hb p hp).trans_le (min_le_left _ _)))⟩⟩
  have h1 := hQ.norm_image_sub_le_of_norm_fderiv_le' hd (fun p hp => (hb p hp).le) hp hq
  have h2 := hAK.le_mul_dist q p
  rw [hpq, sub_self, zero_sub, norm_neg, map_sub] at h1
  rw [dist_eq_norm, dist_eq_norm] at h2
  have h3 : (K : ℝ) * (min κ (1 / (2 * K)) * ‖q - p‖) ≤ 1 / 2 * ‖q - p‖ := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) K.coe_nonneg).trans_eq ?_
    have : (K : ℝ) ≠ 0 := (NNReal.coe_pos.2 hK).ne'
    field_simp
  have h4 := h2.trans ((mul_le_mul_of_nonneg_left h1 K.coe_nonneg).trans h3)
  exact (eq_of_sub_eq_zero (norm_le_zero_iff.1 (by linarith))).symm

section Chart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {c : OpenPartialHomeomorph M (ℝ × ℝ)} (hc : c ∈ atlas (ℝ × ℝ) M)

include hc

/-- Charts of an oriented surface preserve the orientation. -/
theorem det_mfderiv_chart_pos {x : M} (hx : x ∈ c.source) :
    0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) c x : ℝ × ℝ →L[ℝ] ℝ × ℝ).det := by
  refine (det_fderiv_chartAt_symm_trans_pos hc hx).trans_eq (congrArg ContinuousLinearMap.det ?_)
  rw [MDifferentiableAt.mfderiv ((contMDiffAt_of_mem_maximalAtlas (n := ∞)
    (IsManifold.subset_maximalAtlas hc) hx).mdifferentiableAt (by simp))]
  simp [writtenInExtChartAt, fderivWithin_univ]
  rfl

/-- So a map from the plane to the surface preserves the orientation when it does so in a chart. -/
theorem det_fderiv_chart_comp_pos_iff {f : ℝ × ℝ → M} {p : ℝ × ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p) (hp : f p ∈ c.source) :
    0 < (fderiv ℝ (c ∘ f) p).det ↔
      0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det := by
  have h : (fderiv ℝ (c ∘ f) p).det = _ := (congrArg ContinuousLinearMap.det
    mfderiv_eq_fderiv.symm).trans (det_mfderiv_comp (f := f) (g := c)
      ((contMDiffAt_of_mem_maximalAtlas (n := ∞) (IsManifold.subset_maximalAtlas hc)
        hp).mdifferentiableAt (by simp)) hf)
  rw [h]
  exact mul_pos_iff_of_pos_left (det_mfderiv_chart_pos hc hp)

end Chart

end FurtherNotions.PlaneDiscs
