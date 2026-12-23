import Canon.Lemmas.InfinityCat.AdjunctionTransport

/-!
# Equivalences of infinity-categories in Mathlib's bicategory of quasicategories

Mathlib has a strict bicategory `SSet.QCat` of quasicategories: its 1-cells are the maps of
simplicial sets and its 2-cells the morphisms of the homotopy category of functors.

* `FurtherNotions.MathlibLinks.areNaturallyEquivalent_iff`: two functors are naturally equivalent
  exactly when they are isomorphic as 1-cells of this bicategory.
* `FurtherNotions.MathlibLinks.isEquivalence_iff`: a functor is an equivalence exactly when it is the
  functor of an equivalence in this bicategory.
-/

universe u

open CategoryTheory SSet

namespace FurtherNotions.MathlibLinks

open InfinityCat InfinityCat.TwoCells

attribute [local instance] homCategoryQCat

variable {C D : SSet.QCat.{u}}

/-- Two functors of quasicategories are naturally equivalent exactly when they are isomorphic
1-cells of Mathlib's bicategory of quasicategories. -/
theorem areNaturallyEquivalent_iff (f g : C ⟶ D) :
    AreNaturallyEquivalent f.hom g.hom ↔ Nonempty (f ≅ g) := by
  refine ⟨nonempty_iso_of_areNaturallyEquivalent, fun ⟨i⟩ => ?_⟩
  obtain ⟨h, h₀, h₁, hh⟩ := exists_twoCell_eq i.hom
  have : IsIso (twoCell h h₀ h₁) := hh ▸ i.isIso_hom
  exact ⟨h, h₀, h₁, isInvertibleTransformation_of_isIso_twoCell h h₀ h₁⟩

/-- A functor of quasicategories is an equivalence exactly when it is the functor of an
equivalence in Mathlib's bicategory of quasicategories. -/
theorem isEquivalence_iff (F : C ⟶ D) :
    IsEquivalence F.hom ↔ ∃ e : Bicategory.Equivalence C D, e.hom = F := by
  constructor
  · rintro ⟨-, -, G, h₁, h₂⟩
    let Ψ : D ⟶ C := ObjectProperty.homMk G
    obtain ⟨η⟩ := (areNaturallyEquivalent_iff (𝟙 C) (F ≫ Ψ)).1 h₁
    obtain ⟨ε⟩ := (areNaturallyEquivalent_iff (Ψ ≫ F) (𝟙 D)).1 h₂
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η ε, rfl⟩
  · rintro ⟨e, rfl⟩
    exact ⟨C.property, D.property, e.inv.hom,
      (areNaturallyEquivalent_iff (𝟙 C) (e.hom ≫ e.inv)).2 ⟨e.unit⟩,
      (areNaturallyEquivalent_iff (e.inv ≫ e.hom) (𝟙 D)).2 ⟨e.counit⟩⟩

end FurtherNotions.MathlibLinks
