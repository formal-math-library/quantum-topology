import Canon.Lemmas.CobordismGeneral.Localisation.HomotopyFunctor
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.LocalizationDeformation
import Canon.Lemmas.InfinityCat.NerveToHomotopy
import Mathlib.CategoryTheory.Localization.Equivalence

/-!
# Descent of equivalences from localisations of nerves to localised categories

Let `iA : N A ⟶ DA` and `iB : N B ⟶ DB` be localisations of nerves at classes of morphisms `WA`
and `WB`, and let `Φ` be an equivalence of quasicategories that agrees with a functor `F : A ⥤ B`
along them up to natural equivalence.  Then every functor between localised categories that `F`
descends to is an equivalence.

## Main results

* `InfinityCat.nerveToHo_comp_nerveMap`: naturality of `InfinityCat.nerveToHo`.
* `InfinityCat.isLocalization_nerveToHo_comp`: the functor to the homotopy category of a
  localisation is a localisation.
* `InfinityCat.isEquivalence_of_isLocalizationAt`: the descent.
-/

universe v₁ v₂ w₁ w₂ u

open CategoryTheory SSet Simplicial Opposite
open SSet.Truncated (mapHomotopyCategory)

noncomputable section

namespace InfinityCat

/-- The functor to the homotopy category of the nerve is natural. -/
theorem nerveToHo_comp_nerveMap {A : Type w₁} [Category.{v₁} A] {B : Type w₁} [Category.{v₁} B]
    (F : A ⥤ B) :
    nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map (nerveMap F)) = F ⋙ nerveToHo :=
  Arrow.functor_ext fun _ _ f => Truncated.HomotopyCategory.congr_arrowMk_homMk
    ((nerve.edgeMk f).map (nerveMap F)).toTruncated (nerve.edgeMk (F.map f)).toTruncated
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

variable {A B : Type (u + 1)} [Category.{u} A] [Category.{u} B] {WA : MorphismProperty A}
  {WB : MorphismProperty B} {DA DB : SSet.{u + 1}}

/-- The functor from a category to the homotopy category of a localisation of its nerve is a
localisation. -/
theorem isLocalization_nerveToHo_comp [Quasicategory DA] {iA : nerve A ⟶ DA}
    (hA : IsLocalizationAt (nerveEdges WA) iA) :
    (nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map iA)).IsLocalization WA :=
  CobordismGeneral.Localisation.isLocalization_of_isLocalizationAt WA iA hA _ fun _ => rfl

/-- An equivalence that agrees with a functor on localisations of nerves descends to an
equivalence of localised categories. -/
theorem isEquivalence_of_isLocalizationAt [Quasicategory DA] [Quasicategory DB]
    {iA : nerve A ⟶ DA} (hA : IsLocalizationAt (nerveEdges WA) iA)
    {iB : nerve B ⟶ DB} (hB : IsLocalizationAt (nerveEdges WB) iB) (F : A ⥤ B) {Φ : DA ⟶ DB}
    (hΦ : IsEquivalence Φ) (h : AreNaturallyEquivalent (iA ≫ Φ) (nerveMap F ≫ iB))
    {A' : Type w₁} [Category.{v₁} A'] {B' : Type w₂} [Category.{v₂} B']
    (QA : A ⥤ A') [QA.IsLocalization WA] (QB : B ⥤ B') [QB.IsLocalization WB]
    (F' : A' ⥤ B') (e : QA ⋙ F' ≅ F ⋙ QB) : F'.IsEquivalence := by
  let GA := nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map iA)
  let GB := nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map iB)
  let H := mapHomotopyCategory ((truncation 2).map Φ)
  have : H.IsEquivalence := isEquivalence_hoFunctor_map hΦ
  have : GA.IsLocalization WA := isLocalization_nerveToHo_comp hA
  have : GB.IsLocalization WB := isLocalization_nerveToHo_comp hB
  obtain ⟨θ⟩ := h.nonempty_iso_hoFunctor
  rw [hoFunctor.map_comp, hoFunctor.map_comp] at θ
  let EA := Localization.uniq GA QA WA
  let EB := Localization.uniq GB QB WB
  let i : QA ⋙ F' ≅ QA ⋙ EA.inverse ⋙ H ⋙ EB.functor :=
    e ≪≫ Functor.isoWhiskerLeft F (Localization.compUniqFunctor GB QB WB).symm ≪≫
      Functor.isoWhiskerRight (eqToIso (congrArg (· ⋙ mapHomotopyCategory ((truncation 2).map iB))
        (nerveToHo_comp_nerveMap F).symm)) EB.functor ≪≫
      Functor.isoWhiskerRight (Functor.isoWhiskerLeft nerveToHo θ.symm) EB.functor ≪≫
      Functor.isoWhiskerRight (Localization.compUniqInverse GA QA WA).symm (H ⋙ EB.functor)
  have : Localization.Lifting QA WA (QA ⋙ F') F' := ⟨Iso.refl _⟩
  have : Localization.Lifting QA WA (QA ⋙ EA.inverse ⋙ H ⋙ EB.functor)
      (EA.inverse ⋙ H ⋙ EB.functor) := ⟨Iso.refl _⟩
  have : (H ⋙ EB.functor).IsEquivalence := Functor.isEquivalence_trans _ _
  have : (EA.inverse ⋙ H ⋙ EB.functor).IsEquivalence := Functor.isEquivalence_trans _ _
  exact Functor.isEquivalence_of_iso
    (Localization.liftNatIso QA WA _ _ F' (EA.inverse ⋙ H ⋙ EB.functor) i).symm

end InfinityCat

end
