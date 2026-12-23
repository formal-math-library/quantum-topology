import Canon.Lemmas.InfinityCat.ContractibleFibres
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.SegalOfLocalization
import Canon.Lemmas.InfinityCat.StronglyInitialEquivalence

/-!
# Localisations of categories in which every object is initial

## Main results

* `DerivedGeometry.FurtherTheory.trivialFibrations_toUnit_of_isLocalizationAt`: if every object
  of a category is initial, the localisations of its nerve are contractible.
-/

universe u

open InfinityCat CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory
  Opposite SSet
  CobordismGeneral.Localisation

namespace DerivedGeometry.FurtherTheory

/-- A localisation of the nerve of a nonempty category in which every object is initial is
contractible. -/
theorem trivialFibrations_toUnit_of_isLocalizationAt {D : Type (u + 1)} [Category.{u} D]
    [Nonempty D] (hD : ∀ a : D, Nonempty (IsInitial a)) {T : MorphismProperty D}
    {E₀ : SSet.{u + 1}} [Quasicategory E₀] {l : nerve D ⟶ E₀}
    (hl : IsLocalizationAt (nerveEdges T) l) : trivialFibrations (toUnit E₀) := by
  have hinv : ∀ e, nerveEdges T e → (nerve D).IsInvertibleEdge e := fun e _ => by
    obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    have : IsIso f := ⟨(hD b).some.to a, (hD a).some.hom_ext _ _, (hD b).some.hom_ext _ _⟩
    exact isInvertibleEdge_nerve_mk₁ f
  obtain ⟨F, hF, -⟩ := exists_isEquivalence_of_isLocalizationAt
    (isLocalizationAt_id_of_invertible hinv) hl
  obtain ⟨hX, hY, G, hH, hG⟩ := id hF
  have hG' : IsEquivalence G := ⟨hY, hX, F, hG.symm, hH.symm⟩
  refine trivialFibrations_toUnit_of_forall_isStronglyInitial
    (F.app _ (nerveEquiv.symm (Classical.arbitrary D))) fun y => hG'.isStronglyInitial_of_app ?_
  obtain ⟨a, ha⟩ := nerveEquiv.symm.surjective (G.app _ y)
  rw [← ha]
  exact fun n σ hσ => nerve_boundary_extension_of_isInitial (hD a).some n σ hσ

end DerivedGeometry.FurtherTheory
