/-
The classes of 1-morphisms of a linear Gray category form monoidal categories.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Cells
import Canon.Lemmas.ShortProofs.WeakEquivalence.Biessential
import Canon.Lemmas.StatementNotions.HomotopyOneCategory

/-!
# Classes of 1-morphisms of a linear Gray category

The objects of `D.hom i i` and the isomorphism classes of their 1-morphisms form a monoidal
category: the interchange of two 1-morphisms becomes an equation. Dual pairs are its exact pairings.

## Main definitions

* `leftClass D x`, `rightClass D y`: tensoring classes with an object.
* `monoidalClasses D i`: the monoidal category.

## Main results

* `isDualPair_iff`: dual pairs are exact pairings of classes.
-/

universe w u

open CategoryTheory Bicategory HigherFusion StatementNotions HomotopyOneCategory
open ShortProofs.WeakEquivalence

namespace FurtherProofs.MultifusionClassification

section Bicategory

variable {B : Type*} [Bicategory B] {a b c d : B}

/-- The class of an equality of objects. -/
theorem homMk_eqToHom (h : a = b) :
    homMk (eqToHom h) = eqToHom (congrArg HomotopyOneCategory.mk h) := by
  subst h; rfl

/-- Equal 1-morphisms have one class, after equalities of their ends. -/
theorem homMk_comp_eqToHom {f : a ⟶ b} {g : c ⟶ d} (hb : b = d) (ha : a = c) (h : arr f = arr g) :
    homMk f ≫ eqToHom (congrArg HomotopyOneCategory.mk hb) =
      eqToHom (congrArg HomotopyOneCategory.mk ha) ≫ homMk g := by
  cases h
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- A composite with equalities at the ends and in the middle is isomorphic to an identity when its
class is one. -/
theorem nonempty_iso_id_iff {a' b' : B} {p : a' ⟶ b} {q : b' ⟶ c} (h₁ : a = a') (h₂ : b = b')
    (h₃ : c = a) : Nonempty (eqToHom h₁ ≫ p ≫ eqToHom h₂ ≫ q ≫ eqToHom h₃ ≅ 𝟙 a) ↔
      homMk p ≫ eqToHom (congrArg HomotopyOneCategory.mk h₂) ≫ homMk q =
        eqToHom (congrArg HomotopyOneCategory.mk h₁.symm) ≫
          eqToHom (congrArg HomotopyOneCategory.mk h₃.symm) := by
  subst h₁ h₂ h₃
  rw [← homMk_eq_iff]
  change homMk _ ≫ homMk p ≫ homMk _ ≫ homMk q ≫ homMk _ = 𝟙 _ ↔ _
  simp only [homMk_eqToHom]
  simp

end Bicategory

variable {k : Type w} [Field k] {ι : Type} (D : LinearGrayCat.{w, u} k ι) {i j l : ι}

/-- Tensoring classes on the left with an object. -/
abbrev leftClass (x : D.hom i j) :
    HomotopyOneCategory (D.hom j l) ⥤ HomotopyOneCategory (D.hom i l) where
  obj y := ⟨D.tensor x y.as⟩
  map f := (HomotopyOneCategory.map (toPseudofunctor (D.left x))).map f
  map_id y := (HomotopyOneCategory.map (toPseudofunctor (D.left x))).map_id y
  map_comp f g := (HomotopyOneCategory.map (toPseudofunctor (D.left x))).map_comp f g

/-- Tensoring classes on the right with an object. -/
abbrev rightClass (y : D.hom j l) :
    HomotopyOneCategory (D.hom i j) ⥤ HomotopyOneCategory (D.hom i l) where
  obj x := ⟨D.tensor x.as y⟩
  map f := (HomotopyOneCategory.map (toPseudofunctor (D.right y))).map f
  map_id x := (HomotopyOneCategory.map (toPseudofunctor (D.right y))).map_id x
  map_comp f g := (HomotopyOneCategory.map (toPseudofunctor (D.right y))).map_comp f g

/-- The interchange of two classes is an equation. -/
theorem rightClass_leftClass {a a' : HomotopyOneCategory (D.hom i j)}
    {b b' : HomotopyOneCategory (D.hom j l)} (f : a ⟶ a') (g : b ⟶ b') :
    (rightClass D b.as).map f ≫ (leftClass D a'.as).map g =
      (leftClass D a.as).map g ≫ (rightClass D b'.as).map f := by
  induction f using Quotient.inductionOn with | _ f
  induction g using Quotient.inductionOn with | _ g
  exact Quotient.sound ⟨D.interchange f g⟩

/-- **The monoidal category of the classes of 1-morphisms of a linear Gray category at an
object.** -/
abbrev monoidalClasses (i : ι) : MonoidalCategory (HomotopyOneCategory (D.hom i i)) where
  tensorObj x y := ⟨D.tensor x.as y.as⟩
  whiskerLeft x _ _ f := (leftClass D x.as).map f
  whiskerRight f y := (rightClass D y.as).map f
  tensorUnit := ⟨D.unit i⟩
  associator x y z := eqToIso (congrArg HomotopyOneCategory.mk (D.tensor_assoc x.as y.as z.as))
  leftUnitor x := eqToIso (congrArg HomotopyOneCategory.mk (D.unit_tensor x.as))
  rightUnitor x := eqToIso (congrArg HomotopyOneCategory.mk (D.tensor_unit x.as))
  tensorHom_def _ _ := rfl
  id_tensorHom_id x y := (congrArg₂ (· ≫ ·) ((rightClass D y.as).map_id x)
    ((leftClass D x.as).map_id y)).trans (Category.comp_id _)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    change (_ ≫ _) ≫ (_ ≫ _) = (rightClass D _).map (f₁ ≫ g₁) ≫ (leftClass D _).map (f₂ ≫ g₂)
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) (((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (rightClass_leftClass D g₁ f₂).symm)).trans (Category.assoc _ _ _))
  whiskerLeft_id x y := (leftClass D x.as).map_id y
  id_whiskerRight x y := (rightClass D y.as).map_id x
  associator_naturality f₁ f₂ f₃ := by
    induction f₁ using Quotient.inductionOn with | _ f₁
    induction f₂ using Quotient.inductionOn with | _ f₂
    induction f₃ using Quotient.inductionOn with | _ f₃
    refine homMk_comp_eqToHom (f := ((D.right _).map _ _).obj
      (((D.right _).map _ _).obj f₁ ≫ ((D.left _).map _ _).obj f₂) ≫ ((D.left _).map _ _).obj f₃)
      (g := ((D.right _).map _ _).obj f₁ ≫ ((D.left _).map _ _).obj
        (((D.right _).map _ _).obj f₂ ≫ ((D.left _).map _ _).obj f₃)) (D.tensor_assoc _ _ _)
        (D.tensor_assoc _ _ _) ?_
    rw [(D.right _).map_comp, (D.left _).map_comp, Strict.assoc]
    exact arr_comp (rightArr_rightArr D _ _ (arr f₁)) (arr_comp
      (leftArr_rightArr D _ _ (arr f₂)).symm (leftArr_leftArr D _ _ (arr f₃)).symm)
  leftUnitor_naturality f := by
    induction f using Quotient.inductionOn with | _ f
    exact homMk_comp_eqToHom (D.unit_tensor _) (D.unit_tensor _) (leftArr_unit D (arr f))
  rightUnitor_naturality f := by
    induction f using Quotient.inductionOn with | _ f
    exact homMk_comp_eqToHom (D.tensor_unit _) (D.tensor_unit _) (rightArr_unit D (arr f))
  pentagon w x y z := by
    simp only [eqToIso.hom, eqToHom_map]
    exact ((congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (eqToHom_trans _ _)).trans
      (eqToHom_trans _ _).symm
  triangle x y := by
    simp only [eqToIso.hom, eqToHom_map]
    exact eqToHom_trans _ _

/-- **Dual pairs are exact pairings of classes.** -/
theorem isDualPair_iff {x y : D.hom i i} : D.IsDualPair x y ↔
    letI := monoidalClasses D i
    Nonempty (ExactPairing (⟨x⟩ : HomotopyOneCategory (D.hom i i)) ⟨y⟩) := by
  let := monoidalClasses D i
  constructor
  · rintro ⟨ev, coev, h₁, h₂⟩
    exact ⟨⟨homMk coev, homMk ev, (nonempty_iso_id_iff _ _ _).1 h₂,
      (nonempty_iso_id_iff _ _ _).1 h₁⟩⟩
  · rintro ⟨c, e, h₂, h₁⟩
    obtain ⟨coev, rfl⟩ := Quotient.exists_rep c
    obtain ⟨ev, rfl⟩ := Quotient.exists_rep e
    exact ⟨ev, coev, (nonempty_iso_id_iff _ _ _).2 h₁, (nonempty_iso_id_iff _ _ _).2 h₂⟩

end FurtherProofs.MultifusionClassification
