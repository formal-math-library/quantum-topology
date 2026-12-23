import Canon.AlgebraicTopology.Quasicategory.CoherentNerve
import Canon.AlgebraicTopology.Quasicategory.IndCompletion
import Canon.Lemmas.InfinityCat.Slice
import Canon.Lemmas.InfinityCat.SolutionSet.UnderObjectsEdge
import Canon.Lemmas.InfinityCat.UniversalArrowRestriction

/-!
# Representable presheaves by universal points

## Main results

* `FurtherNotions.AccessibleNerve.exists_isHomInitial_comma_iff`: initial objects of commas are
  universal arrows.
* `FurtherNotions.AccessibleNerve.isRepresentable_iff`: a presheaf is representable exactly when it has
  a universal point.
-/

universe w u

open CategoryTheory Simplicial Opposite SSet InfinityCat

namespace FurtherNotions.AccessibleNerve

/-- A comma object under `x` has an initial object exactly when there is a universal arrow out of
`x`. -/
theorem exists_isHomInitial_comma_iff {C D : SSet.{u}} [Quasicategory C] [Quasicategory D]
    (G : D ⟶ C) (x : C _⦋0⦌) :
    (∃ v, IsHomInitial (comma (SSet.const (X := (Δ[0] : SSet.{u})) x) G) v) ↔
      ∃ (d : D _⦋0⦌) (e : Edge x (G.app _ d)), IsUniversalArrow G e := by
  obtain ⟨σ, hσ, -⟩ := exists_isIso_underObjects_to_comma G x
  have := underObjects.quasicategory G x
  have : Quasicategory (comma (SSet.const (X := (Δ[0] : SSet.{u})) x) G) :=
    quasicategory_of_iso (asIso σ)
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨d, e, he⟩ := underObjects.exists_ofEdge_eq ((inv σ).app _ v)
    refine ⟨d, e, underObjects.isUniversalArrow_of_isStronglyInitial ?_⟩
    rw [he, isStronglyInitial_app_iff_of_isIso]
    exact isStronglyInitial_of_isHomInitial hv
  · rintro ⟨d, e, he⟩
    exact ⟨σ.app _ (underObjects.ofEdge e), IsStronglyInitial.isHomInitial
      ((isStronglyInitial_app_iff_of_isIso σ _).2
        (underObjects.isStronglyInitial_of_isUniversalArrow he))⟩

/-- A presheaf is representable exactly when it has a universal point. -/
theorem isRepresentable_iff {D : SSet.{w + 1}} [Quasicategory D] {F : (presheaves.{w} D) _⦋0⦌} :
    presheaves.IsRepresentable F ↔ ∃ (d : D.op _⦋0⦌)
      (e : Edge kanComplexNerve.point ((presheaves.toHom F).app _ d)),
        IsUniversalArrow (presheaves.toHom F) e := by
  have : Quasicategory kanComplexNerve.{w} := quasicategory_infinityCategoryOfSpaces
  have : Quasicategory D.op := JoyalHorn.quasicategory_op
  exact exists_isHomInitial_comma_iff _ _

end FurtherNotions.AccessibleNerve
