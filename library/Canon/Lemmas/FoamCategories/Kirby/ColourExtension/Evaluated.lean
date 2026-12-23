/-
Extensions to colours with values in a category with filtered colimits.
-/
import Canon.Lemmas.FoamCategories.Kirby.ColourExtension.Extension
import Canon.Lemmas.FoamCategories.Kirby.KirbyValue.IndEvaluation

/-!
# Extensions to colours into a category with filtered colimits

A functor of tuples of shifted tensor powers that is additive in each variable, with values in an
additive category with filtered colimits, has an extension to colours with values in that
category: its extension among ind-objects, followed by taking colimits.

## Main results

* `FoamCat.exists_isColourExtension_of_hasFilteredColimits`: existence.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

attribute [local instance] FoamCat.Indization.preadditive

namespace FoamCat

variable {k : Type} [CommRing k] {r : ℕ} {D : Type 1} [Category.{0} D] [Preadditive D]
  [HasFiniteBiproducts D] [HasFilteredColimitsOfSize.{0, 0} D]

/-- A functor additive in each variable extends to colours in its own target. -/
theorem exists_isColourExtension_of_hasFilteredColimits (Φ : (Fin r → ShiftedDottedTL k) ⥤ D)
    (hΦ : ∀ i X, (Prod.sectR X (ShiftedDottedTL k) ⋙ colourInsert i ⋙ Φ).Additive) :
    ∃ Ψ : (Fin r → AnnularColour k) ⥤ D, IsColourExtension Φ Ψ := by
  obtain ⟨Ψ, hΨ⟩ := exists_isColourExtension Φ hΦ
  have := Indization.yoneda_additive (A := D)
  have : HasFiniteCoproducts (Ind D) := hasFiniteCoproducts_of_hasCoproducts.{0} _
  have : HasFiniteBiproducts (Ind D) := HasFiniteBiproducts.of_hasFiniteCoproducts
  have : PreservesFiniteCoproducts (Indization.indExtend (𝟭 D)) :=
    Functor.preservesFiniteCoproductsOfAdditive _
  obtain ⟨e⟩ := hΨ.restriction
  refine ⟨Ψ ⋙ Indization.indExtend (𝟭 D), fun i X => ?_, fun i X => ?_, ⟨?_⟩⟩
  · have := hΨ.preservesFiniteCoproducts i X
    exact inferInstanceAs (PreservesFiniteCoproducts
      ((Prod.sectR X (AnnularColour k) ⋙ colourInsert i ⋙ Ψ) ⋙ Indization.indExtend (𝟭 D)))
  · have := hΨ.preservesFilteredColimits i X
    exact inferInstanceAs (PreservesFilteredColimitsOfSize.{0, 0}
      ((Prod.sectR X (AnnularColour k) ⋙ colourInsert i ⋙ Ψ) ⋙ Indization.indExtend (𝟭 D)))
  · exact Functor.isoWhiskerRight e (Indization.indExtend (𝟭 D)) ≪≫
      Functor.isoWhiskerLeft Φ (Indization.indExtendYonedaIso (𝟭 D)) ≪≫ Φ.rightUnitor

end FoamCat
