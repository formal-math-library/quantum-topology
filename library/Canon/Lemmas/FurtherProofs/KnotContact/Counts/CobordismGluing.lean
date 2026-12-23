/-
The setting of gluing of a cobordism.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.Retraction
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.GrowingCylinders
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.CobordismSetting
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Regular
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.SettingRates

/-!
# The setting of gluing of a cobordism

The discs of a cobordism tend to their ends with one exponent, and there are displacements along
their boundary.

## Main results

* `KnotContact.Cobordism.exists_isGluingSetting`,
  `KnotContact.Cobordism.IsCountSetting.exists_isGluingSetting`.
-/

noncomputable section

namespace KnotContact.Cobordism

open Compactness Gluing

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
  {C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁} {X Y : Type} {M₁ : CountData K₁ p₁ X} {M₀ : CountData K₀ p₀ Y}
  {τ : M₁.coordinates.FramedChord → M₀.coordinates.FramedChord} {f : Phase → ℝ} {κ R : ℝ}

/-- **The setting of gluing of a cobordism.** -/
theorem exists_isGluingSetting (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁) (hJ₀ : IsCylindrical J₀)
    (hJ₁ : IsCylindrical J₁) (h₀ : HasMorseLinkChords K₀ p₀)
    (h₁ : HasMorseLinkChords K₁ p₁)
    (hS : IsSetting (cobordismTargets C f κ) (conormalCone K₀ ∪ fibreCone p₀) R
      (cobordismCylinders C κ))
    (hR : IsConfined (cobordismTargets C f κ) (conormalCone K₀ ∪ fibreCone p₀) R
      (cobordismCylinders C κ)) :
    ∃ N δ, IsGluingSetting (cobordismTargets C f κ) (conormalCone K₀ ∪ fibreCone p₀) R
      (cobordismCylinders C κ) N δ := by
  have := finite_chord_union h₀
  have := finite_chord_union h₁
  obtain ⟨δ, hδ, hrate⟩ := exists_hasRate_cobordism C hJ₀ hJ₁ (isLagrangianCone_union h₀.notMem)
    (isLagrangianCone_union h₁.notMem) (Chord.isNondegenerate_union h₀)
    (Chord.isNondegenerate_union h₁) f κ R
  obtain ⟨N, hN⟩ := exists_isRetraction K₀ h₀.notMem
  exact ⟨N, δ, hS, hR, hN, hδ, hrate, hS.exists_exponent_pos⟩

/-- **The setting of gluing of a generic cobordism.** -/
theorem IsCountSetting.exists_isGluingSetting (hs : C.IsCountSetting M₁ M₀ τ f κ R)
    (h : C.IsGeneric M₁ M₀ τ) : ∃ N δ, IsGluingSetting (cobordismTargets C f κ)
      (conormalCone K₀ ∪ fibreCone p₀) R (cobordismCylinders C κ) N δ :=
  C.exists_isGluingSetting h.lower.isAdmissible.1 h.upper.isAdmissible.1
    h.lower.hasMorseLinkChords h.upper.hasMorseLinkChords
    hs.isFramedSetting.toIsSetting hs.isConfined

end KnotContact.Cobordism

end
