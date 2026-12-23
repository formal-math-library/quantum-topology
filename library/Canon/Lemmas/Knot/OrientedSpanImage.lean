/-
The image of a two-sided spanning surface under a diffeomorphism of open sets of `ℝ³`.
-/
import Canon.Lemmas.Knot.OrientedSpan
import Canon.Lemmas.Knot.SeifertCap
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Images of two-sided spanning surfaces under charts

A chart `φ` of the smooth structure of `ℝ³`, that is a diffeomorphism between two open subsets
of `ℝ³`, whose domain contains a two-sided spanning surface `F` of a knot `K`, carries `F` to a
two-sided spanning surface of every knot whose image is `φ '' K`, and the restriction of `φ` is
a homeomorphism between the two surfaces (`Knot.IsOrientedSpan.image_chart`).

The charts that straighten `F` are read through the inverse of `φ`
(`Knot.IsSurfaceAt.image_of_mem_groupoid`, `Knot.IsSurfaceWithEdgeAt.image_of_mem_groupoid`).
The normal field of the image is the normalised image of the normal field `ν` of `F` under the
inverse transpose of the derivative: at `φ p` it is the unit vector proportional to
`(D φ⁻¹ (φ p))† (ν p)`, which is orthogonal to the velocity `w` of a curve of `φ '' F` because
`ν p` is orthogonal to the velocity `D φ⁻¹ (φ p) w` of the curve of `F` that it comes from.
-/

open scoped Manifold ContDiff
open Set

namespace Knot

variable {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {F : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- The image of a two-sided spanning surface under a diffeomorphism between open subsets of
`ℝ³` (a chart of the smooth structure of `ℝ³`) whose domain contains the surface is a two-sided
spanning surface of the image knot, homeomorphic to the given one. -/
theorem IsOrientedSpan.image_chart
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    (h : IsOrientedSpan K F ν) (hF : F ⊆ φ.source)
    {K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hK' : K'.carrier = φ '' K.carrier) :
    (∃ ν' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      IsOrientedSpan K' (φ '' F) ν') ∧ Nonempty (↥(φ '' F) ≃ₜ ↥F) := by
  refine ⟨?_, ⟨(φ.homeomorphOfImageSubsetSource hF rfl).symm⟩⟩
  -- a chart of the smooth structure of `ℝ³` is a smooth transformation of `ℝ³`
  have he : φ ∈ contDiffGroupoid ∞ (𝓡 3) := by
    simpa using (contDiffGroupoid ∞ (𝓡 3)).compatible_of_mem_maximalAtlas
      ((contDiffGroupoid ∞ (𝓡 3)).id_mem_maximalAtlas) hφ
  have hF' : φ.source ∩ F = F := inter_eq_right.2 hF
  have hC' : φ.source ∩ K.carrier = K.carrier := inter_eq_right.2 (h.carrier_subset.trans hF)
  -- the image of the normal under the inverse transpose of the derivative
  set n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun q =>
    ContinuousLinearMap.adjoint (fderiv ℝ φ.symm q) (ν (φ.symm q)) with hn
  have hsub : φ '' F ⊆ φ.target := (image_mono hF).trans φ.image_source_eq_target.subset
  have hmaps : MapsTo φ.symm (φ '' F) F := by
    rintro _ ⟨x, hx, rfl⟩
    rw [φ.left_inv (hF hx)]
    exact hx
  have hcont : ContinuousOn n (φ '' F) := by
    have hsymm : ContDiffOn ℝ ∞ φ.symm φ.target := by
      have := contMDiffOn_symm_of_mem_maximalAtlas hφ
      rwa [contMDiffOn_iff_contDiffOn] at this
    have hd : ContinuousOn (fderiv ℝ φ.symm) φ.target :=
      hsymm.continuousOn_fderiv_of_isOpen φ.open_target (by simp)
    have hadj : ContinuousOn (fun q => ContinuousLinearMap.adjoint (fderiv ℝ φ.symm q))
        (φ '' F) :=
      ContinuousLinearMap.adjoint.continuous.comp_continuousOn (hd.mono hsub)
    exact hadj.clm_apply (h.continuousOn.comp (φ.symm.continuousOn.mono hsub) hmaps)
  have hne : ∀ q ∈ φ '' F, n q ≠ 0 := by
    rintro _ ⟨p, hp, rfl⟩ h0
    have h1 : inner ℝ (n (φ p)) (fderiv ℝ φ p (ν p)) = inner ℝ (ν p) (ν p) := by
      rw [hn]
      simp only
      rw [ContinuousLinearMap.adjoint_inner_left, φ.left_inv (hF hp),
        fderiv_chart_symm_comp hφ (hF hp)]
    rw [h0, inner_zero_left] at h1
    have h2 : ν p = 0 := inner_self_eq_zero.1 h1.symm
    have h3 := h.norm_eq_one p hp
    rw [h2, norm_zero] at h3
    exact zero_ne_one h3
  have horth : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ φ '' F) → HasDerivWithinAt γ w (Ici 0) 0 →
      inner ℝ (n (γ 0)) w = 0 := by
    intro γ w hγ hw
    have hq : γ 0 ∈ φ.target := hsub (hγ 0 le_rfl)
    have hder : HasDerivWithinAt (φ.symm ∘ γ) (fderiv ℝ φ.symm (γ 0) w) (Ici 0) 0 :=
      (differentiableAt_chart_symm hφ hq).hasFDerivAt.comp_hasDerivWithinAt 0 hw
    have := h.inner_eq_zero (φ.symm ∘ γ) _ (fun s hs => hmaps (hγ s hs)) hder
    rw [hn]
    simp only
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact this
  refine ⟨fun q => ‖n q‖⁻¹ • n q, ?_⟩
  exact
    { isCompact := h.isCompact.image_of_continuousOn (φ.continuousOn.mono hF)
      isConnected := h.isConnected.image _ (φ.continuousOn.mono hF)
      isSurfaceAt := by
        rintro _ ⟨⟨p, hp, rfl⟩, hq⟩
        have hpK : p ∉ K.carrier := fun hpK => hq (hK' ▸ mem_image_of_mem _ hpK)
        have := (h.isSurfaceAt p ⟨hp, hpK⟩).image_of_mem_groupoid he (hF hp)
        rwa [hF'] at this
      isSurfaceWithEdgeAt := by
        rw [hK']
        rintro _ ⟨p, hp, rfl⟩
        have := (h.isSurfaceWithEdgeAt p hp).image_of_mem_groupoid he
          (hF (h.carrier_subset hp))
        rwa [hF', hC'] at this
      continuousOn := ((continuous_norm.comp_continuousOn hcont).inv₀
        fun q hq => norm_ne_zero_iff.2 (hne q hq)).smul hcont
      norm_eq_one := fun q hq => norm_smul_inv_norm (hne q hq)
      inner_eq_zero := fun γ w hγ hw => by
        rw [real_inner_smul_left, horth γ w hγ hw, mul_zero] }

end Knot
