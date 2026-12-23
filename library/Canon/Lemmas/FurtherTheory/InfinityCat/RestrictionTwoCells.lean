import Canon.Lemmas.InfinityCat.LocalizationTwoCells
import Canon.Lemmas.InfinityCat.RestrictionWhisker

/-!
# Restriction of functors on homotopy categories

Let `i : A ⟶ B` be a functor of quasicategories and `f, g : B ⟶ E` functors in a class.  If
whiskering with `i` is bijective on the 2-cells from `f` to `g`, then restriction along `i`, from
this class to any other, is bijective on the arrows from `f` to `g` in the homotopy categories.

## Main results

* `InfinityCat.TwoCells.bijective_map_restriction`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed (pre)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace InfinityCat.TwoCells

attribute [local instance] homCategoryQCat

variable {A B E : SSet.QCat.{u}} (i : A ⟶ B)

/-- Restriction of the class of a 2-cell is the class of the whiskered 2-cell, read between equal
vertices. -/
theorem conj_pre_map_base {f g : B ⟶ E} (m : f ⟶ g) :
    eqToHom (congrArg (HomotopyCategory.mk (V := (truncation 2).obj ((ihom A.obj).obj E.obj)))
        (pre_app_vertex i f).symm) ≫
      (mapHomotopyCategory ((truncation 2).map ((pre i.hom).app E.obj))).map
        (CatEnrichedOrdinary.Hom.base m) ≫
      eqToHom (congrArg (HomotopyCategory.mk (V := (truncation 2).obj ((ihom A.obj).obj E.obj)))
        (pre_app_vertex i g)) =
    CatEnrichedOrdinary.Hom.base (Bicategory.whiskerLeft i m) := by
  obtain ⟨h, h₀, h₁, rfl⟩ := exists_twoCell_eq m
  rw [whiskerLeft_twoCell h h₀ h₁ i (by rw [ι₀_comp_assoc, h₀]; rfl)
    (by rw [ι₁_comp_assoc, h₁]; rfl)]
  exact conj_pre_map_homMk (i := i) h h₀ h₁ _ _

/-- Restriction on the infinity-categories of all functors. -/
theorem bijective_map_pre {f g : B ⟶ E}
    (h : Function.Bijective fun m : f ⟶ g => Bicategory.whiskerLeft i m) :
    Function.Bijective fun m : HomotopyCategory.mk (V := (truncation 2).obj
        ((ihom B.obj).obj E.obj)) (vertex f) ⟶ HomotopyCategory.mk (vertex g) =>
      (mapHomotopyCategory ((truncation 2).map ((pre i.hom).app E.obj))).map m := by
  have hc := eqToHom_conj_bijective
    (congrArg (HomotopyCategory.mk (V := (truncation 2).obj ((ihom A.obj).obj E.obj)))
      (pre_app_vertex i f).symm)
    (congrArg (HomotopyCategory.mk (V := (truncation 2).obj ((ihom A.obj).obj E.obj)))
      (pre_app_vertex i g))
  refine ⟨fun m m' e => ?_, fun n => ?_⟩
  · exact congrArg CatEnrichedOrdinary.Hom.base (h.1 (CatEnrichedOrdinary.Hom.ext _ _
      ((conj_pre_map_base i (CatEnrichedOrdinary.Hom.mk m : f ⟶ g)).symm.trans
        ((congrArg (fun n => eqToHom _ ≫ n ≫ eqToHom _) e).trans
          (conj_pre_map_base i (CatEnrichedOrdinary.Hom.mk m' : f ⟶ g))))))
  · obtain ⟨m, hm⟩ := h.2 (CatEnrichedOrdinary.Hom.mk (eqToHom _ ≫ n ≫ eqToHom _))
    exact ⟨CatEnrichedOrdinary.Hom.base m, hc.1 ((conj_pre_map_base i m).trans
      (congrArg CatEnrichedOrdinary.Hom.base hm))⟩

/-- **Restriction between classes of functors.** -/
theorem bijective_map_restriction {P : Set (((ihom B.obj).obj E.obj) _⦋0⦌)}
    {Q : Set (((ihom A.obj).obj E.obj) _⦋0⦌)}
    {R : (InfinityCat.fullSubcomplex _ P : SSet.{u}) ⟶ InfinityCat.fullSubcomplex _ Q}
    (hR : R ≫ (InfinityCat.fullSubcomplex _ Q).ι =
      (InfinityCat.fullSubcomplex _ P).ι ≫ (pre i.hom).app E.obj)
    {f g : B ⟶ E} {a b : (InfinityCat.fullSubcomplex _ P : SSet.{u}) _⦋0⦌} (ha : a.1 = vertex f)
    (hb : b.1 = vertex g) (h : Function.Bijective fun m : f ⟶ g => Bicategory.whiskerLeft i m) :
    Function.Bijective fun m : HomotopyCategory.mk (V := (truncation 2).obj
        (InfinityCat.fullSubcomplex _ P : SSet.{u})) a ⟶ HomotopyCategory.mk b =>
      (mapHomotopyCategory ((truncation 2).map R)).map m := by
  have : Quasicategory E.obj := E.property
  obtain ⟨a, ha'⟩ := a
  obtain ⟨b, hb'⟩ := b
  obtain rfl : a = vertex f := ha
  obtain rfl : b = vertex g := hb
  have hv (v : (InfinityCat.fullSubcomplex _ P : SSet.{u}) _⦋0⦌) :
      ((pre i.hom).app E.obj).app _ v.1 = (InfinityCat.fullSubcomplex _ Q).ι.app _ (R.app _ v) :=
    (congrArg (fun φ => φ.app (op ⦋0⦌) v) hR).symm
  have hc := eqToHom_conj_bijective
    (congrArg (HomotopyCategory.mk (V := (truncation 2).obj ((ihom A.obj).obj E.obj)))
      (hv ⟨vertex f, ha'⟩))
    (congrArg (HomotopyCategory.mk (V := (truncation 2).obj ((ihom A.obj).obj E.obj)))
      (hv ⟨vertex g, hb'⟩).symm)
  refine (Function.Bijective.of_comp_iff' (hc.comp (bijective_map_ι_fullSubcomplex _ _)) _).1
    ((congrArg Function.Bijective (funext fun m => ?_)).mpr
      ((bijective_map_pre i h).comp (bijective_map_ι_fullSubcomplex _ _)))
  obtain ⟨e, rfl⟩ := exists_homMk_eq m
  exact conj_map_map_homMk R (InfinityCat.fullSubcomplex _ Q).ι e (hv _) (hv _).symm
    ((e.map (InfinityCat.fullSubcomplex _ P).ι).map ((pre i.hom).app E.obj))
    (congrArg (fun φ => φ.app (op ⦋1⦌) e.edge) hR)

end InfinityCat.TwoCells
