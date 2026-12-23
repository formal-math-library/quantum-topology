import Canon.Lemmas.InfinityCat.CoreKanComplex
import Canon.Lemmas.InfinityCat.FunctorNerve
import Canon.Lemmas.InfinityCat.NerveUniversalArrow
import Canon.Lemmas.InfinityCat.RepresentableTwoPoints
import Canon.Lemmas.InfinityCat.UniversalArrowCancellation
import Canon.Lemmas.LanglandsSpectral.SL.FullInclusionUniversal

/-!
# Universal points of corepresentable functors to sets

## Main results

* `FurtherNotions.AccessibleNerve.exists_isUniversalArrow_of_isInvertibleEdge`: universal arrows out of
  equivalent objects.
* `FurtherNotions.AccessibleNerve.exists_isUniversalArrow_discrete`: a corepresentable functor to sets
  has a universal point as a functor to spaces.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat InfinityCat.FunctorNerve
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace FurtherNotions.AccessibleNerve

/-- A universal arrow out of an object gives one out of every object that is connected with it by
an invertible edge. -/
theorem exists_isUniversalArrow_of_isInvertibleEdge {C D : SSet.{u}} [Quasicategory C]
    [Quasicategory D] {G : D ⟶ C} {c c' : C _⦋0⦌} {d : D _⦋0⦌} {e : Edge c (G.app _ d)}
    (he : IsUniversalArrow G e) {g : Edge c' c} (hg : IsInvertibleEdge g) :
    ∃ e' : Edge c' (G.app _ d), IsUniversalArrow G e' := by
  have := (CoreKan.isInvertibleEdge_iff_isIso g).1 hg
  obtain ⟨h, hh⟩ := TwoCells.exists_homMk_eq (E := C) (inv (HomotopyCategory.homMk g.toTruncated))
  obtain ⟨e', he'⟩ := TwoCells.exists_homMk_eq (E := C)
    (HomotopyCategory.homMk g.toTruncated ≫ HomotopyCategory.homMk e.toTruncated)
  have hi : IsInvertibleEdge h := (CoreKan.isInvertibleEdge_iff_isIso h).2 (hh ▸ inferInstance)
  have h₁ : IsUniversalArrow (𝟙 C) (d := c') h :=
    (RepresentableExamples.isUniversalArrow_iso (Iso.refl C) c).of_isInvertibleEdge h hi
      (Edge.CompStruct.idComp h)
  have he₂ : IsUniversalArrow (G ≫ 𝟙 C) (d := d) (e.map (𝟙 C)) :=
    he.of_isos (Iso.refl D) (Iso.refl C) (Category.id_comp _) (e.map (𝟙 C)) rfl
  refine ⟨e', h₁.of_comp_of_compStruct (H := G) he₂ ?_⟩
  refine ((TwoCells.nonempty_compStruct_iff _ _ _).2 ?_).some
  refine (congrArg (· ≫ _) hh).trans ((IsIso.inv_comp_eq _).2 ?_)
  exact he'

attribute [local instance] uliftCategory

/-- The nerve of a small category, with the morphisms left in their universe. -/
def smallNerveIso (A : Type) [Category.{u} A] : smallNerve.{u} A ≅ nerve (ULift.{u + 1} A) where
  hom := { app _ := ↾fun x ↦ x ⋙ AsSmall.down ⋙ ULift.upFunctor }
  inv := { app _ := ↾fun x ↦ x ⋙ ULift.downFunctor ⋙ AsSmall.up }

variable {A : Type} [Category.{u} A] {T : A ⥤ Type u} {a : A}

/-- A corepresentable functor to sets has a universal element. -/
theorem exists_isUniversalArrow_mapOfFunctor (h : T.CorepresentableBy a) :
    ∃ e : Edge (nerveEquiv.symm PUnit.{u + 1}) ((mapOfFunctor T).app _
      (nerveEquiv.symm ((AsSmall.up (C := A)).obj a))), IsUniversalArrow (mapOfFunctor T) e := by
  let R : ULift.{u + 1} A ⥤ Type u := ULift.downFunctor ⋙ T
  let η : PUnit.{u + 1} ⟶ R.obj ⟨a⟩ := ↾fun _ ↦ h.homEquiv (𝟙 a)
  have hη : IsUniversalArrow (nerveMap R) (nerveArrow R η) := by
    refine isUniversalArrow_nerveArrow R η fun w ↦ ?_
    let c : T.obj w.down ≃ (PUnit.{u + 1} ⟶ R.obj w) :=
      { toFun t := ↾fun _ ↦ t
        invFun φ := φ PUnit.unit
        left_inv _ := rfl
        right_inv _ := rfl }
    refine (congrArg Function.Bijective (funext fun g ↦ ?_)).mpr
      (c.bijective.comp (h.homEquiv (Y := w.down)).bijective)
    exact congrArg c (h.homEquiv_eq (Y := w.down) g).symm
  have hR : (smallNerveIso A).inv ≫ mapOfFunctor T = nerveMap R := rfl
  let e : Edge (nerveEquiv.symm PUnit.{u + 1}) ((mapOfFunctor T).app _
      (nerveEquiv.symm ((AsSmall.up (C := A)).obj a))) :=
    Edge.mk (nerveArrow R η).edge (nerveArrow R η).src_eq ((nerveArrow R η).tgt_eq.trans rfl)
  exact ⟨e, hη.of_isos (G := nerveMap R) (G' := mapOfFunctor T) (smallNerveIso A).symm (Iso.refl _)
    hR e rfl⟩

/-- A corepresentable functor to discrete spaces has a universal point. -/
theorem exists_isUniversalArrow_discrete (h : T.CorepresentableBy a) :
    ∃ e : Edge kanComplexNerve.point.{u} ((mapOfFunctor T ≫ discreteMap).app _
      (nerveEquiv.symm ((AsSmall.up (C := A)).obj a))),
        IsUniversalArrow (mapOfFunctor T ≫ discreteMap) e := by
  have := quasicategory_infinityCategoryOfSpaces.{u}
  obtain ⟨e, he⟩ := exists_isUniversalArrow_mapOfFunctor h
  obtain ⟨g, hg⟩ := RepresentableTwoPoints.exists_isInvertibleEdge_point.{u}
  exact exists_isUniversalArrow_of_isInvertibleEdge
    (LanglandsSpectral.isUniversalArrow_map_fullyFaithful he
      RepresentableTwoPoints.isFullyFaithful_discreteMap) hg

end FurtherNotions.AccessibleNerve

end
