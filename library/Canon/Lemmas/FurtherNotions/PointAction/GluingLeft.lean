import Canon.Lemmas.Bordism.GluingRegroup

/-!
# Gluings with the first part outside

`BordismB.ExtendedBordismB.IsGluing.assoc` puts the brackets of a gluing of three extended bordisms
to the right.  Here they go to the left: a gluing of a first bordism with a gluing of two further
ones is a gluing of three pieces, the first two of which are glued before.

## Main statements

* `FurtherNotions.PointAction.exists_isGluing_left`.
-/

open scoped Manifold ContDiff
open BordismB Set

noncomputable section

namespace FurtherNotions.PointAction

/-- **A gluing of `W` with a gluing of `M` and `N` is a gluing of `N` to one of `W` and `M`**, every
piece in its place. -/
theorem exists_isGluing_left {R S T U : ExtendedSurface} {W : ExtendedBordismB R S}
    {M : ExtendedBordismB S T} {N : ExtendedBordismB T U} {MN : ExtendedBordismB S U}
    {Z : ExtendedBordismB R U} {l₂ : M.toBordismB.carrier → MN.toBordismB.carrier}
    {l₃ : N.toBordismB.carrier → MN.toBordismB.carrier}
    {j₁ : W.toBordismB.carrier → Z.toBordismB.carrier}
    {j₂ : MN.toBordismB.carrier → Z.toBordismB.carrier}
    (h₂ : M.IsGluing N MN l₂ l₃) (h : W.IsGluing MN Z j₁ j₂) :
    ∃ (WM : ExtendedBordismB R T) (i₁ : W.toBordismB.carrier → WM.toBordismB.carrier)
      (i₂ : M.toBordismB.carrier → WM.toBordismB.carrier)
      (k₁ : WM.toBordismB.carrier → Z.toBordismB.carrier),
      W.IsGluing M WM i₁ i₂ ∧ WM.IsGluing N Z k₁ (j₂ ∘ l₃) ∧ k₁ ∘ i₁ = j₁ ∧ k₁ ∘ i₂ = j₂ ∘ l₂ := by
  obtain ⟨WM, i₁, i₂, hWM⟩ := ExtendedBordismB.exists_extendedGluing W M
  obtain ⟨Y, a₁, a₂, hY⟩ := ExtendedBordismB.exists_extendedGluing WM N
  obtain ⟨hg, β, hβ, hw⟩ := hWM.assoc h₂ hY
  obtain ⟨hg', β', hβ', hw'⟩ := h
  obtain ⟨ψ, hψ₁, hψ₂⟩ := hg.exists_comparison hg'
  have hseam : ∀ m, ψ (a₁ (i₂ m)) = j₂ (l₂ m) := fun m => by
    rw [← hψ₂, h₂.1.desc_left, Function.comp_apply]
  have hlast : ∀ n, ψ (a₂ n) = j₂ (l₃ n) := fun n => by
    rw [← hψ₂, h₂.1.desc_right (BordismB.IsGluing.assoc_compat hWM.1 hY.1)]
  set φ := (hg.isLocalDiffeomorph_comparison hg' hψ₁ hψ₂).diffeomorphOfBijective
    (hg.bijective_comparison hg' hψ₁ hψ₂)
  have hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × R.surface.carrier, p.1.1 0 < ε →
      φ (Y.toBordismB.inCollar p) = Z.toBordismB.inCollar p := by
    obtain ⟨ε, hε, hc⟩ := hg.exists_inCollar
    obtain ⟨ε', hε', hc'⟩ := hg'.exists_inCollar
    refine ⟨min ε ε', lt_min hε hε', fun p hp => ?_⟩
    rw [← hc p (hp.trans_le (min_le_left _ _)), ← hc' p (hp.trans_le (min_le_right _ _))]
    exact hψ₁ _
  have hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × U.surface.carrier, p.1.1 0 < ε →
      φ (Y.toBordismB.outCollar p) = Z.toBordismB.outCollar p := by
    obtain ⟨ε, hε, hc⟩ := hg.exists_outCollar
    obtain ⟨ε', hε', hc'⟩ := hg'.exists_outCollar
    refine ⟨min ε ε', lt_min hε hε', fun p hp => ?_⟩
    rw [← hc p (hp.trans_le (min_le_left _ _)), ← hc' p (hp.trans_le (min_le_right _ _))]
    exact hψ₂ _
  have hk := hY.1.of_equiv_target φ (hg.preserves_comparison hg' hψ₁ hψ₂) hin hout
  obtain ⟨-, γ, hγ, hv⟩ := hY
  refine ⟨WM, i₁, i₂, φ ∘ a₁, hWM, ⟨?_, γ, hγ, ?_⟩, funext hψ₁, funext hseam⟩
  · rwa [show j₂ ∘ l₃ = φ ∘ a₂ from (funext hlast).symm]
  · rw [← hv, hw, hw', hβ.eq (k := 1) hβ']

end FurtherNotions.PointAction
