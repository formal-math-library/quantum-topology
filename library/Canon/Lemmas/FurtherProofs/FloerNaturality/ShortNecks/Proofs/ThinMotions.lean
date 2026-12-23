/-
Isotopies of the torus that carry coordinate circles to the circles of a thin triple.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.MultiNecks
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.TorusShear
import Canon.Lemmas.FurtherProofs.LightFloer.FloerAnalysis.Grid.TorusDiagram
import Canon.Lemmas.FurtherProofs.NeckTriangles.ImageSystem

/-!
# Thin circles in standard position

The first two circles of a thin triple are the lower circle of the torus and its image at the end
of an isotopy that keeps the upper circle and rests on the disc at the puncture.  With the two
coordinate circles exchanged the same holds for the upper circle.

## Main results

* `FurtherProofs.FloerNaturality.IsTorusMotion.conj`: isotopies through another diffeomorphism.
* `FurtherProofs.FloerNaturality.exists_lowerMotion`: two lower circles and an upper one.
* `FurtherProofs.FloerNaturality.exists_upperMotion`: a lower circle and two upper ones.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Stab FloerAnalysis.OneHandle
open FurtherProofs.NeckTriangles
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {σ ρ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus} {T : MarkedCircles}

/-- The end of an isotopy fixes the disc at the puncture. -/
theorem IsTorusMotion.eq_self (h : IsTorusMotion σ) (y : AngleTorus)
    (hy : y ∈ (torusCoordinates.coord 0).source) : σ y = y := by
  obtain ⟨Φ, -, -, h1, h2⟩ := h
  exact (h1 y).symm.trans (h2 1 y hy)

/-- An isotopy read through a diffeomorphism that fixes the disc at the puncture. -/
theorem IsTorusMotion.conj (h : IsTorusMotion σ)
    (hρ : ∀ y ∈ (torusCoordinates.coord 0).source, ρ y = y) :
    IsTorusMotion (ρ.trans (σ.trans ρ.symm)) := by
  obtain ⟨Φ, hΦ, h0, h1, h2⟩ := h
  refine ⟨fun t => ρ.trans ((Φ t).trans ρ.symm), ρ.symm.contMDiff.comp
    (hΦ.comp (contMDiff_fst.prodMk (ρ.contMDiff.comp contMDiff_snd))), fun y => ?_, fun y => ?_,
    fun t y hy => ?_⟩
  · exact (congrArg ρ.symm (h0 _)).trans (ρ.symm_apply_apply y)
  · exact congrArg ρ.symm (h1 _)
  · refine (congrArg ρ.symm ((congrArg (Φ t) (hρ y hy)).trans ((h2 t y hy).trans
      (hρ y hy).symm))).trans (ρ.symm_apply_apply y)

/-- **Two lower circles**: a thin circle is the image of the lower circle at the end of an isotopy
that keeps the upper circle. -/
theorem exists_lowerMotion {h : ℝ} (hh : |h| < 1 / 2) :
    ∃ σ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus, IsTorusMotion σ ∧
      σ ∘ torusLower = thinLower h ∧ σ '' range torusUpper = range torusUpper := by
  have hf : ContDiff ℝ ∞ fun x => h * OneHandle.profile (Circle.exp x : ℂ).re := by
    have e : (fun x => h * OneHandle.profile (Circle.exp x : ℂ).re) = fun x => h * thinHeight x :=
      funext fun x => by rw [thinHeight_eq, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    rw [e]
    exact contDiff_const.mul contDiff_thinHeight
  obtain ⟨Φ, hΦ, hΦ0, hfst, hrest, hmove⟩ :=
    exists_torusShear (f := fun t => h * OneHandle.profile (t : ℂ).re) hf
  refine ⟨Φ 1, ⟨Φ, hΦ, hΦ0, fun _ => rfl, fun t y hy => hrest t y
    (disjoint_left.1 disjoint_torusCoord_source_handleCore hy)⟩, funext fun t => ?_, ?_⟩
  · have ht : |OneHandle.profile (t : ℂ).re| ≤ 1 := by
      have := abs_thinHeight_le_one (t : ℂ).arg
      rwa [thinHeight_eq, Complex.cos_arg (Circle.coe_ne_zero t), Circle.norm_coe, div_one] at this
    rw [comp_apply, hmove, one_mul]
    · rfl
    · rw [one_mul, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg h) ht).trans_lt hh
  · have hu : range torusUpper = (fun y : AngleTorus => y.1) ⁻¹' {1} := by
      ext y
      exact ⟨by rintro ⟨t, rfl⟩; rfl, fun hy => ⟨y.2, Prod.ext (Eq.symm hy) rfl⟩⟩
    rw [hu]
    ext y
    refine ⟨?_, fun hy => ⟨(Φ 1).symm y, ?_, (Φ 1).apply_symm_apply y⟩⟩
    · rintro ⟨z, hz, rfl⟩
      exact (hfst 1 z).trans hz
    · have := hfst 1 ((Φ 1).symm y)
      rw [(Φ 1).apply_symm_apply] at this
      exact this.symm.trans hy

/-- **Two upper circles**: a diffeomorphism that fixes the disc at the puncture carries the upper
circle, its image at the end of an isotopy that keeps the lower circle, and the lower circle to the
circles of a thin triple. -/
theorem exists_upperMotion (hT : T.IsThinTriple) :
    ∃ σ ρ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus, IsTorusMotion σ ∧
      IsTorusSystem ![torusLower, torusUpper, σ ∘ torusUpper] ∧
      σ '' range torusLower = range torusLower ∧
      (∀ y ∈ (torusCoordinates.coord 0).source, ρ y = y) ∧
      ρ '' range torusUpper = range (T.circle 0) ∧
      ρ '' range (σ ∘ torusUpper) = range (T.circle 1) ∧
      ρ '' range torusLower = range (T.circle 2) := by
  obtain ⟨h, R, q, h0, h1, hq, hTh⟩ := hT.exists_eq
  obtain ⟨σ, hσ, hl, hu⟩ := exists_lowerMotion (h := h) (by rw [abs_of_pos h0]; linarith)
  have hc0 : T.circle 0 = torusLower := by rw [hTh]; rfl
  have hc1 : T.circle 1 = σ ∘ torusLower := by rw [hTh, hl]; rfl
  have hc2 : T.circle 2 = torusUpper := by rw [hTh]; rfl
  obtain ⟨ρ, h1, h2, h3⟩ := exists_diffeomorph_of_isTorusSystem T.isTorusSystem
    hT.range_circle_subset (i := 2) (j := 0) (by decide) (e := AngleTorus.mk 1 1) (by
      rw [hc0, hc2]
      ext y
      constructor
      · rintro ⟨⟨s, rfl⟩, t, ht⟩
        exact Prod.ext rfl (congrArg Prod.snd ht).symm
      · rintro rfl
        exact ⟨⟨1, rfl⟩, 1, rfl⟩)
  have hρ : ∀ y ∈ (torusCoordinates.coord 0).source, ρ y = y := fun y hy =>
    h3 y ((PairBlend.mem_torusCoordinates_source y).1 hy).le
  rw [hc0] at h2
  rw [hc2] at h1
  have h4 : ρ '' range ((ρ.trans (σ.trans ρ.symm)) ∘ torusUpper) = range (T.circle 1) := by
    rw [hc1, range_comp, range_comp, ← h2, image_image, image_image]
    exact image_congr fun y _ => ρ.apply_symm_apply _
  refine ⟨ρ.trans (σ.trans ρ.symm), ρ, hσ.conj hρ, ?_, ?_, hρ, hc0 ▸ h2, h4, hc2 ▸ h1⟩
  · have hemb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (T.circle i) := fun i =>
      Grid.isSmoothEmbedding_of_velocity' (T.isTorusSystem.injective i)
        (T.isTorusSystem.contMDiff i)
        (T.isTorusSystem.velocity_ne_zero i)
    have hl := hc0 ▸ hemb 0
    have hu := hc2 ▸ hemb 2
    refine isTorusSystem_of_image T.isTorusSystem hρ (e := ![2, 0, 1]) (fun i => ?_) (by decide)
      fun i => ?_
    · fin_cases i
      exacts [hl, hu, hu.diffeomorph_comp _]
    · fin_cases i
      exacts [h1.trans (by rw [← hc2]; rfl), h2.trans (by rw [← hc0]; rfl), h4]
  · have h5 : (ρ.trans (σ.trans ρ.symm)) '' range torusLower =
        ρ.symm '' (σ '' (ρ '' range torusLower)) := by
      rw [image_image, image_image]
      rfl
    rw [h5, h1, hu, ← h1, image_image]
    simp

end FurtherProofs.FloerNaturality

end
