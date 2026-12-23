/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.BadArcs.RiseMap
import Canon.Lemmas.Skein.SLnTriangle.ModelBand

/-!
# Raising the three sides of the model triangle

The model triangle lies over the half-plane without two boundary points, and its sides are the three
parts of the boundary.  If they are raised by numbers that are far apart, then an embedding of the
triangle carries webs to webs, even if it takes different sides to one wall.

## Main definitions

* `FurtherTheorems.SLnInjective.bandPoly c`: a polynomial that has the values `c` at the three sides.

## Main results

* `FurtherTheorems.SLnInjective.isRise_of_isBandModel`: the sides are raised apart.
-/

open scoped Manifold ContDiff Topology
open Set Function Skein SLnTriangle

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 2) B]
  [IsManifold (𝓡∂ 2) ∞ B] {o₀ : Manifold.Orientation (𝓡∂ 2) B} {ι : B → EuclideanHalfSpace 2}
  {g : B → ℝ} {β : ℝ → ℝ}

/-- Numbers for the three bands that are at least `π` apart raise the walls apart. -/
theorem isRise_of_isBandModel {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] {e : B → S}
    (he : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ e) (hinj : Injective e)
    (hb : ∀ z, e z ∈ (𝓡∂ 2).boundary S ↔ z ∈ (𝓡∂ 2).boundary B) (hι : IsBandModel o₀ ι)
    (hg : IsBandHeight (𝓡∂ 2) ι g) (hβ : ContDiff ℝ ∞ β)
    (hβ' : ∀ s t, |β (bandValue s) - β (bandValue t)| < Real.pi → bandValue s = bandValue t) :
    IsRise e fun x => β (g x) where
  isLocalDiffeomorph := he
  injective := hinj
  mem_boundary_iff := hb
  contMDiff := hβ.contMDiff.comp hg.contMDiff
  separated x hx y hy _ hxy := by
    rw [hg.eq_bandValue x hx, hg.eq_bandValue y hy] at hxy ⊢
    have h := hβ' _ _ hxy
    exact ⟨hι.connected x hx y hy h, by rw [h]⟩

/-- The numbers can be made constant near a half-disc. -/
theorem exists_eventually_eq_of_isBandModel (hι : IsBandModel o₀ ι) (hg : IsBandHeight (𝓡∂ 2) ι g)
    (hβ : ContDiff ℝ ∞ β) {χ : EuclideanHalfSpace 2 → B} (hχ : IsOrientedHalfDisc o₀ χ) :
    ∃ (G : B → ℝ) (c : ℝ), ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ G ∧
      (∀ x ∈ (𝓡∂ 2).boundary B, G x = β (g x)) ∧
        ∀ z ∈ standardHalfDisc, ∀ᶠ y in 𝓝 (χ z), G y = c := by
  obtain ⟨hχ, -, -, hbd⟩ := hχ
  have h0 : (0 : EuclideanHalfSpace 2) ∈ {z ∈ standardHalfDisc | z.1 0 = 0} :=
    ⟨fun k => by show |(0 : ℝ)| ≤ 3; norm_num, rfl⟩
  have hχb : χ '' {z ∈ standardHalfDisc | z.1 0 = 0} ⊆ (𝓡∂ 2).boundary B := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hbd z).2 hz.2
  obtain ⟨g', hg', hc⟩ := hι.exists_bandHeight_eq (c := bandValue ((ι (χ 0)).1 1))
    (TwoPunctures.isCompact_standardHalfDisc.image (hι.contMDiff.continuous.comp hχ.continuous)) (by
      rintro _ ⟨z, hz, rfl⟩ h1
      have hz0 := (hbd z).1 ((hι.boundary_iff _).2 h1)
      exact ⟨(hι.ne_puncture _ h1).1, (hι.ne_puncture _ h1).2,
        hι.bandValue_eq (isPreconnected_halfDisc_wall.image _ hχ.continuous.continuousOn) hχb
          (mem_image_of_mem χ ⟨hz, hz0⟩) (mem_image_of_mem χ h0)⟩)
  refine ⟨fun x => β (g' x), β (bandValue ((ι (χ 0)).1 1)), hβ.contMDiff.comp hg'.contMDiff,
    fun x hx => ?_, fun z hz => ?_⟩
  · exact congrArg β ((hg'.eq_bandValue x hx).trans (hg.eq_bandValue x hx).symm)
  · filter_upwards [hc _ (mem_image_of_mem _ hz)] with y hy
    rw [hy]

/-- The polynomial with given values at the bands of the sides. -/
def bandPoly (c : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  c 1 + (c 0 - c 2) / (2 * Real.pi) * t + (c 0 + c 2 - 2 * c 1) / (2 * Real.pi ^ 2) * t ^ 2

theorem bandPoly_sideBand (c : Fin 3 → ℝ) (i : Fin 3) : bandPoly c (sideBand i) = c i := by
  have hp := Real.pi_ne_zero
  fin_cases i <;> simp [bandPoly, sideBand] <;> field_simp <;> ring

theorem exists_bandValue_eq (t : ℝ) : ∃ i, bandValue t = sideBand i := by
  unfold bandValue sideBand
  split_ifs
  exacts [⟨2, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩]

theorem bandPoly_separated {c : Fin 3 → ℝ} (hc : ∀ i j, i ≠ j → Real.pi ≤ |c i - c j|) (s t : ℝ)
    (h : |bandPoly c (bandValue s) - bandPoly c (bandValue t)| < Real.pi) :
    bandValue s = bandValue t := by
  obtain ⟨i, hi⟩ := exists_bandValue_eq s
  obtain ⟨j, hj⟩ := exists_bandValue_eq t
  rw [hi, hj, bandPoly_sideBand, bandPoly_sideBand] at h
  rw [hi, hj, not_imp_comm.1 (hc i j) h.not_ge]

end FurtherTheorems.SLnInjective
