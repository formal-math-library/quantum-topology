/-
The image of a spanning surface under a diffeomorphism of open sets of `ℝ³`.
-/
import Canon.Lemmas.Knot.Spanning
import Canon.Lemmas.Knot.SeifertCap
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Images of spanning surfaces under charts

A chart `φ` of the smooth structure of `ℝ³`, that is a diffeomorphism between two open subsets
of `ℝ³`, whose domain contains a spanning surface `F` with edge `C` (`Knot.IsSpanning C F`),
carries `F` to a spanning surface with edge `φ '' C` (`Knot.IsSpanning.image_chart`).  In
particular a diffeomorphism of `ℝ³` carries spanning surfaces to spanning surfaces
(`Knot.IsSpanning.image_diffeomorph`).

The field of unit normals of the image is the normalised image of a field of unit normals `ν`
of `F` under the inverse transpose of the derivative: at `φ p` it is the unit vector
proportional to `(D φ⁻¹ (φ p))† (ν p)`, which is orthogonal to the velocity `w` of a curve of
`φ '' F` because `ν p` is orthogonal to the velocity `D φ⁻¹ (φ p) w` of the curve of `F` that it
comes from.
-/

open scoped Manifold ContDiff
open Set

namespace Knot

variable {C F : Set (EuclideanSpace ℝ (Fin 3))}

/-- The image of a field of unit normals under a chart: if `ν` is a continuous field of unit
normals along a set `F` in the domain of a chart `φ` of the smooth structure of `ℝ³`, the
normalised vectors `(D φ⁻¹ q)† (ν (φ⁻¹ q))` form a continuous field of unit normals along
`φ '' F`. -/
theorem IsUnitNormal.image_chart
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (h : IsUnitNormal F ν)
    (hF : F ⊆ φ.source) :
    ∃ ν' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), IsUnitNormal (φ '' F) ν' := by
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
  exact ⟨fun q => ‖n q‖⁻¹ • n q,
    ((continuous_norm.comp_continuousOn hcont).inv₀
      fun q hq => norm_ne_zero_iff.2 (hne q hq)).smul hcont,
    fun q hq => norm_smul_inv_norm (hne q hq),
    fun γ w hγ hw => by rw [real_inner_smul_left, horth γ w hγ hw, mul_zero]⟩

/-- **The image of a spanning surface under a chart.**  A diffeomorphism between open subsets of
`ℝ³` (a chart of the smooth structure of `ℝ³`) whose domain contains a spanning surface `F` with
edge `C` carries it to a spanning surface with edge the image of `C`. -/
theorem IsSpanning.image_chart
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    (h : IsSpanning C F) (hF : F ⊆ φ.source) : IsSpanning (φ '' C) (φ '' F) := by
  -- a chart of the smooth structure of `ℝ³` is a smooth transformation of `ℝ³`
  have he : φ ∈ contDiffGroupoid ∞ (𝓡 3) := by
    simpa using (contDiffGroupoid ∞ (𝓡 3)).compatible_of_mem_maximalAtlas
      ((contDiffGroupoid ∞ (𝓡 3)).id_mem_maximalAtlas) hφ
  have hF' : φ.source ∩ F = F := inter_eq_right.2 hF
  have hC' : φ.source ∩ C = C := inter_eq_right.2 (h.subset.trans hF)
  obtain ⟨ν, hν⟩ := h.twoSided
  exact
    { isCompact := h.isCompact.image_of_continuousOn (φ.continuousOn.mono hF)
      isConnected := h.isConnected.image _ (φ.continuousOn.mono hF)
      interior := by
        rintro _ ⟨⟨p, hp, rfl⟩, hq⟩
        have hpC : p ∉ C := fun hpC => hq (mem_image_of_mem _ hpC)
        have := (h.interior p ⟨hp, hpC⟩).image_of_mem_groupoid he (hF hp)
        rwa [hF'] at this
      edge := by
        rintro _ ⟨p, hp, rfl⟩
        have := (h.edge p hp).image_of_mem_groupoid he (hF (h.subset hp))
        rwa [hF', hC'] at this
      twoSided := hν.image_chart hφ hF }

/-- **The image of a spanning surface under a diffeomorphism of `ℝ³`** is a spanning surface of
the image of the edge. -/
theorem IsSpanning.image_diffeomorph (h : IsSpanning C F)
    (Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)) :
    IsSpanning (Φ '' C) (Φ '' F) := by
  have h1 : ContDiff ℝ ∞ Φ := contMDiff_iff_contDiff.1 Φ.contMDiff
  have h2 : ContDiff ℝ ∞ Φ.symm := contMDiff_iff_contDiff.1 Φ.symm.contMDiff
  have he : Φ.toHomeomorph.toOpenPartialHomeomorph ∈ contDiffGroupoid ∞ (𝓡 3) :=
    toOpenPartialHomeomorph_mem_contDiffGroupoid Φ.toHomeomorph h1 h2
  have hφ : Φ.toHomeomorph.toOpenPartialHomeomorph ∈
      IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)) :=
    (contDiffGroupoid ∞ (𝓡 3)).mem_maximalAtlas_of_mem_groupoid he
  exact h.image_chart hφ (by simp)

end Knot
