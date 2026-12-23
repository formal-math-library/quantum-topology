/-
Bijective maps of complexes induce bijections on homology.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.LevelMapLaws
import Canon.Lemmas.FloerAnalysis.Naturality.InducedOnHomology

/-!
# Bijective maps of complexes

A bijective map of complexes that commutes with `U` induces a bijective map of homology modules,
the inverse being induced by the inverse.  So do bijective maps given by coefficients whose
convolutions with those of the differentials agree.

## Main results

* `FloerTheory.InducesOnHomology.bijective_of_bijective`: the induced map is bijective.
* `FloerTheory.InducesOnHomology.exists_bijective_of_convolve_eq`: maps given by coefficients.
-/

open HeegaardFloer FloerAnalysis
open scoped Polynomial

noncomputable section

namespace FloerTheory.InducesOnHomology

variable {R : Type*} [CommRing R] {G G' : Type*} {L : Set ℤ} {cG : G → G → ℤ → R}
  {cG' : G' → G' → ℤ → R}

/-- The map induced by a bijective map of complexes is bijective. -/
theorem bijective_of_bijective {φ : (G × L →₀ R) →ₗ[R] (G' × L →₀ R)}
    {m : levelHomology cG L →ₗ[R[X]] levelHomology cG' L}
    (h : FloerAnalysis.InducesOnHomology φ m) (hφ : Function.Bijective φ) :
    Function.Bijective m := by
  set e := LinearEquiv.ofBijective φ hφ
  have hsymm : ∀ (u : (G × L →₀ R) →ₗ[R] (G × L →₀ R))
      (u' : (G' × L →₀ R) →ₗ[R] (G' × L →₀ R)), φ ∘ₗ u = u' ∘ₗ φ →
      e.symm.toLinearMap ∘ₗ u' = u ∘ₗ e.symm.toLinearMap := fun u u' hu =>
    LinearMap.ext fun v => e.injective <| (e.apply_symm_apply _).trans <|
      ((congrArg u' (e.apply_symm_apply v)).symm.trans (LinearMap.congr_fun hu (e.symm v)).symm)
  obtain ⟨m', hm'⟩ := exists_inducesOnHomology (hsymm _ _ h.1) (hsymm _ _ h.2.1)
  have h₁ : m' ∘ₗ m = LinearMap.id := (hm'.comp h).unique <| by
    rw [show e.symm.toLinearMap ∘ₗ φ = LinearMap.id from LinearMap.ext e.symm_apply_apply]
    exact FloerAnalysis.InducesOnHomology.id
  have h₂ : m ∘ₗ m' = LinearMap.id := (h.comp hm').unique <| by
    rw [show φ ∘ₗ e.symm.toLinearMap = LinearMap.id from LinearMap.ext e.apply_symm_apply]
    exact FloerAnalysis.InducesOnHomology.id
  exact Function.bijective_iff_has_inverse.2
    ⟨m', fun v => LinearMap.congr_fun h₁ v, fun v => LinearMap.congr_fun h₂ v⟩

variable {p : G → G' → ℤ → R}

/-- A bijective map given by coefficients that vanish for negative multiplicities and commute
with those of the differentials induces a bijection. -/
theorem exists_bijective_of_convolve_eq [Finite G] [Finite G'] (f : Flavour)
    (hc : ∀ x y n, n < 0 → cG x y n = 0) (hc' : ∀ x y n, n < 0 → cG' x y n = 0)
    (hp : ∀ x y n, n < 0 → p x y n = 0) (hcL : FlavourLevels.IsSummable cG f.levels)
    (hcL' : FlavourLevels.IsSummable cG' f.levels) (hpL : FlavourLevels.IsSummable p f.levels)
    (hs : FlavourLevels.IsSummable (FlavourLevels.convolve cG p) f.levels)
    (hcomm : FlavourLevels.convolve p cG' = FlavourLevels.convolve cG p)
    (hbij : Function.Bijective (levelMap p f.levels)) :
    ∃ m : levelHomology cG f.levels →ₗ[R[X]] levelHomology cG' f.levels,
      FloerAnalysis.InducesOnHomology (levelMap p f.levels) m ∧ Function.Bijective m := by
  have := FlavourLevels.ordConnected_levels f
  have hδ : levelMap p f.levels ∘ₗ levelDifferential cG f.levels =
      levelDifferential cG' f.levels ∘ₗ levelMap p f.levels :=
    show levelMap p f.levels ∘ₗ levelMap cG f.levels = levelMap cG' f.levels ∘ₗ levelMap p f.levels by
      rw [FlavourLevels.levelMap_comp hc hp hcL hpL hs,
        FlavourLevels.levelMap_comp hp hc' hpL hcL' (hcomm ▸ hs), hcomm]
  obtain ⟨m, hm⟩ := exists_inducesOnHomology hδ
    (LinearMap.ext fun v => (FlavourLevels.lowerLevel_levelMap f hpL hp v).symm)
  exact ⟨m, hm, bijective_of_bijective hm hbij⟩

end FloerTheory.InducesOnHomology

end
