import Canon.Lemmas.InfinityCat.AdjointCriteria
import Canon.Lemmas.InfinityCat.FamilyColimitExistence.Colimit

/-!
# Right adjoints after a left adjoint

Let `L` be left adjoint to `m` and `F` to `c`.  Then the composite of `L` and `F` is left adjoint to
that of `c` and `m`, and to no other functor.  Left adjoints of equivalent functors are equivalent.

See more: Lurie, *Higher topos theory*, Section 5.2.2.

## Main results

* `InfinityCat.IsLeftAdjoint.comp_iff`
* `InfinityCat.IsLeftAdjoint.areNaturallyEquivalent`
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

attribute [local instance] TwoCells.homCategoryQCat

/-- **A composite of left adjoints** is left adjoint to that of the right adjoints alone. -/
theorem IsLeftAdjoint.comp_iff {A B C : SSet.{u}} [Quasicategory A] [Quasicategory B]
    [Quasicategory C] {L : A ⟶ B} {m : B ⟶ A} {F : B ⟶ C} {c : C ⟶ B} {n : C ⟶ A}
    (h : IsLeftAdjoint L m) (h' : IsLeftAdjoint F c) :
    IsLeftAdjoint (L ≫ F) n ↔ AreNaturallyEquivalent (c ≫ m) n := by
  let A' : SSet.QCat.{u} := ⟨A, inferInstance⟩
  let B' : SSet.QCat.{u} := ⟨B, inferInstance⟩
  let C' : SSet.QCat.{u} := ⟨C, inferInstance⟩
  obtain ⟨a⟩ := IsLeftAdjoint.nonempty_adjunction (F := (ObjectProperty.homMk L : A' ⟶ B'))
    (G := ObjectProperty.homMk m) h
  obtain ⟨b⟩ := IsLeftAdjoint.nonempty_adjunction (F := (ObjectProperty.homMk F : B' ⟶ C'))
    (G := ObjectProperty.homMk c) h'
  obtain ⟨d⟩ := (Adjunction.nonempty_iff_bicategory _ _).1 (Adjunction.nonempty_comp a b)
  refine ⟨fun hn => ?_, fun hn => ?_⟩
  · obtain ⟨e⟩ := IsLeftAdjoint.nonempty_adjunction (F := (ObjectProperty.homMk (L ≫ F) : A' ⟶ C'))
      (G := ObjectProperty.homMk n) hn
    obtain ⟨e'⟩ := (Adjunction.nonempty_iff_bicategory _ _).1 ⟨e⟩
    let i := Bicategory.conjugateIsoEquiv d e' (Iso.refl _)
    obtain ⟨h, h₀, h₁, hh⟩ := TwoCells.exists_twoCell_eq i.hom
    have : IsIso (TwoCells.twoCell h h₀ h₁) := hh ▸ i.isIso_hom
    exact ⟨h, h₀, h₁, TwoCells.isInvertibleTransformation_of_isIso_twoCell h h₀ h₁⟩
  · obtain ⟨i⟩ := nonempty_iso_of_areNaturallyEquivalent
      (f := (ObjectProperty.homMk c : C' ⟶ B') ≫ (ObjectProperty.homMk m : B' ⟶ A'))
      (g := (ObjectProperty.homMk n : C' ⟶ A')) hn
    obtain ⟨e⟩ := Bicategory.Adjunction.nonempty_of_isoRight d i
    exact ((Adjunction.nonempty_iff_bicategory _ _).2 ⟨e⟩).some.isLeftAdjoint

/-- **Left adjoints of equivalent functors** are equivalent. -/
theorem IsLeftAdjoint.areNaturallyEquivalent {A B : SSet.{u}} [Quasicategory A] [Quasicategory B]
    {F F' : A ⟶ B} {G G' : B ⟶ A} (h : IsLeftAdjoint F G) (h' : IsLeftAdjoint F' G')
    (e : AreNaturallyEquivalent G G') : AreNaturallyEquivalent F F' := by
  let A' : SSet.QCat.{u} := ⟨A, inferInstance⟩
  let B' : SSet.QCat.{u} := ⟨B, inferInstance⟩
  obtain ⟨a⟩ := (Adjunction.nonempty_iff_bicategory _ _).1
    (IsLeftAdjoint.nonempty_adjunction (F := (ObjectProperty.homMk F : A' ⟶ B'))
      (G := ObjectProperty.homMk G) h)
  obtain ⟨a'⟩ := (Adjunction.nonempty_iff_bicategory _ _).1
    (IsLeftAdjoint.nonempty_adjunction (F := (ObjectProperty.homMk F' : A' ⟶ B'))
      (G := ObjectProperty.homMk G') h')
  obtain ⟨i⟩ := nonempty_iso_of_areNaturallyEquivalent
    (f := (ObjectProperty.homMk G : B' ⟶ A')) (g := ObjectProperty.homMk G') e
  let j := (Bicategory.conjugateIsoEquiv a' a).symm i.symm
  obtain ⟨t, t₀, t₁, ht⟩ := TwoCells.exists_twoCell_eq j.hom
  have : IsIso (TwoCells.twoCell t t₀ t₁) := ht ▸ j.isIso_hom
  exact ⟨t, t₀, t₁, TwoCells.isInvertibleTransformation_of_isIso_twoCell t t₀ t₁⟩

end InfinityCat
