import Canon.Lemmas.CobordismGeneral.Localisation.Components

/-!
# Localizations onto a retract

Let `p : A ⟶ B` be a map of quasicategories with a section `s`. If `p` inverts a class of edges
and the identity of `A` is joined to `p ≫ s` by a transformation with components in the class,
then `p` is the localization of `A` at the class.

## Main results

* `SSet.isLocalizationAt_of_retraction`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

noncomputable section

namespace SSet

open CobordismGeneral.Localisation InfinityCat.LocalizationExistence

variable {A B : SSet.{u}}

/-- A map with a section is a localization at a class of edges that it inverts, when a
transformation from the composite with the section to the identity has components in the
class. -/
theorem isLocalizationAt_of_retraction [Quasicategory A] [Quasicategory B] {S : A _⦋1⦌ → Prop}
    (p : A ⟶ B) (s : B ⟶ A) (hs : s ≫ p = 𝟙 B)
    (hp : ∀ e, S e → B.IsInvertibleEdge (p.app _ e))
    (h : A ⊗ Δ[1] ⟶ A) (h₀ : ι₀ ≫ h = p ≫ s) (h₁ : ι₁ ≫ h = 𝟙 A)
    (hS : ∀ a : A _⦋0⦌, S (yonedaEquiv (lift (const a) (𝟙 Δ[1]) ≫ h))) :
    IsLocalizationAt S p := by
  obtain ⟨L, i, hL, hi⟩ := InfinityCat.exists_isLocalizationAt S
  have : Quasicategory L := hL
  have hpi : NatEquiv (p ≫ s ≫ i) i := by
    refine natEquiv_of_areNaturallyEquivalent ⟨h ≫ i, ?_, ?_, fun a => ?_⟩
    · rw [← Category.assoc, h₀, Category.assoc]
    · rw [← Category.assoc, h₁, Category.id_comp]
    · rw [← Category.assoc, yonedaEquiv_comp]
      exact isInvertibleEdge_mk' (hi.1 _ (hS a))
  obtain ⟨e, he⟩ := exists_extension hi ‹Quasicategory B› p hp
  have hLL : NatEquiv (e ≫ s ≫ i) (𝟙 L) := by
    refine natEquiv_of_comp hi hL ?_
    rw [Category.comp_id, ← Category.assoc]
    exact natEquiv_trans (natEquiv_comp_right he (s ≫ i)) hpi
  have hBB : NatEquiv ((s ≫ i) ≫ e) (𝟙 B) := by
    have := natEquiv_comp_left s he
    rw [hs] at this
    rwa [Category.assoc]
  exact isLocalizationAt_of_natEquiv ‹Quasicategory A› ‹Quasicategory B›
    (InfinityCat.isLocalizationAt_comp_of_isEquivalence hi
      ⟨hL, ‹Quasicategory B›, s ≫ i, areNaturallyEquivalent_of_natEquiv (natEquiv_symm hLL),
        areNaturallyEquivalent_of_natEquiv hBB⟩) he

end SSet
