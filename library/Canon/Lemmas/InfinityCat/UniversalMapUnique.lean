import Canon.InfinityCat.EquivalenceOver
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.LocalAlongInjective
import Canon.Lemmas.InfinityCat.UniversalMapFactor

/-!
# Universal maps are unique up to equivalence over the base

Two maps out of one object that are universal among maps to left fibrations with a property differ
by an equivalence over the base, up to natural equivalence over the base.

## Main result

* `SSet.IsUniversalMapTo.exists_isEquivalenceOver`
-/

universe u

open CategoryTheory Simplicial InfinityCat InfinityCat.CatTransfer

noncomputable section

namespace SSet

variable {B : SSet.{u}} [Quasicategory B]

/-- Two universal maps out of one object differ by an equivalence over the base. -/
theorem IsUniversalMapTo.exists_isEquivalenceOver {P : ObjectProperty (Over B)} {T U U' : Over B}
    {η : T ⟶ U} {η' : T ⟶ U'} (hη : IsUniversalMapTo P η) (hη' : IsUniversalMapTo P η') :
    ∃ e : U ⟶ U', IsEquivalenceOver U.hom U'.hom e.left ∧
      AreNaturallyEquivalentOver U'.hom (η ≫ e).left η'.left := by
  obtain ⟨e, he⟩ :=
    (hη.2.2 U' hη'.1 hη'.2.1).exists_comp_areNaturallyEquivalentOver hη'.1 η'
  obtain ⟨g, hg⟩ :=
    (hη'.2.2 U hη.1 hη.2.1).exists_comp_areNaturallyEquivalentOver hη.1 η
  have hU : IsCoCartesianFibration U.hom := hη.1.isCoCartesianFibration
  have hU' : IsCoCartesianFibration U'.hom := hη'.1.isCoCartesianFibration
  have := hη.1.innerFibration
  have := hη'.1.innerFibration
  refine ⟨e, ⟨Over.w e, g.left, Over.w g, ?_, ?_⟩, he⟩
  · refine hη.areNaturallyEquivalentOver hη.1 hη.2.1 (f := 𝟙 U) (f' := e ≫ g) ?_
    refine areNaturallyEquivalentOver_symm hU (areNaturallyEquivalentOver_trans hU ?_
      ((Category.comp_id η).symm ▸ hg))
    have h := areNaturallyEquivalentOver_comp_right (r := U.hom) g.left (Over.w g) he
    exact Category.assoc η e g ▸ h
  · refine hη'.areNaturallyEquivalentOver hη'.1 hη'.2.1 (f := g ≫ e) (f' := 𝟙 U') ?_
    refine areNaturallyEquivalentOver_trans hU' ?_ ((Category.comp_id η').symm ▸ he)
    have h := areNaturallyEquivalentOver_comp_right (r := U'.hom) e.left (Over.w e) hg
    exact Category.assoc η' g e ▸ h

end SSet
