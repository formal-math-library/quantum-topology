/-
A balanced pseudomonoid carried along an invertible 2-cell into its unit.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.TensorNaturality

/-!
# Changing the unit of a balanced pseudomonoid

An invertible 2-cell `s : u' ≅ u` into the unit `u` of a balanced pseudomonoid makes `u'` a unit
of the same multiplication: the unitors are composed with `s`, and the associator, the braiding
and the twist stay as they are.

## Main definitions

* `FurtherTheory.SignatureCircle.changeUnit P s`: the unit of `P` changed along `s`.

## Main results

* `FurtherTheory.SignatureCircle.triangleLaw_changeUnit`: the triangle equation.
-/

universe w v u

open CategoryTheory Bicategory BordismPresentation.Push
open scoped CategoryTheory.Prod

noncomputable section

namespace FurtherTheory.SignatureCircle

variable {B : Type u} [Bicategory.{w, v} B]

/-- The shape of the triangle equation: a 2-cell `Y` that passes through the naturality square `N`
as `X` may be put in front of both sides. -/
private theorem triangle_aux {x y z A x' y' : B} {p p' : x ⟶ y} {m₁ : y ⟶ z} {m : z ⟶ A}
    {a₀ : y ⟶ y'} {k : y' ⟶ z} {a : x ⟶ x'} {q q' : x' ⟶ y'} {t : x' ⟶ z} {w : x ⟶ z}
    (α : m₁ ≫ m ⟶ a₀ ≫ k ≫ m) (N : p ≫ a₀ ⟶ a ≫ q) (N' : p' ≫ a₀ ⟶ a ≫ q') (L : q ≫ k ⟶ t)
    (ν : a ≫ t ⟶ w) (R : p ≫ m₁ ⟶ w) (Y : p' ⟶ p) (X : q' ⟶ q)
    (hN : Y ▷ a₀ ≫ N = N' ≫ a ◁ X)
    (h : p ◁ α ⊗≫ N ▷ (k ≫ m) ⊗≫ a ◁ L ▷ m ⊗≫ ν ▷ m = 𝟙 (p ≫ m₁ ≫ m) ⊗≫ R ▷ m) :
    p' ◁ α ⊗≫ N' ▷ (k ≫ m) ⊗≫ a ◁ (X ▷ k ≫ L) ▷ m ⊗≫ ν ▷ m =
      𝟙 (p' ≫ m₁ ≫ m) ⊗≫ (Y ▷ m₁ ≫ R) ▷ m := by
  calc
    _ = p' ◁ α ⊗≫ (N' ≫ a ◁ X) ▷ (k ≫ m) ⊗≫ a ◁ L ▷ m ⊗≫ ν ▷ m := by bicategory
    _ = p' ◁ α ⊗≫ (Y ▷ a₀ ≫ N) ▷ (k ≫ m) ⊗≫ a ◁ L ▷ m ⊗≫ ν ▷ m := by rw [hN]
    _ = (p' ◁ α ≫ Y ▷ (a₀ ≫ k ≫ m)) ⊗≫ N ▷ (k ≫ m) ⊗≫ a ◁ L ▷ m ⊗≫ ν ▷ m := by bicategory
    _ = Y ▷ (m₁ ≫ m) ≫ (p ◁ α ⊗≫ N ▷ (k ≫ m) ⊗≫ a ◁ L ▷ m ⊗≫ ν ▷ m) := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [h]; bicategory

variable {S : TensorAssociator B}

/-- Tensoring with an identity on the left commutes with the whiskering of a 2-cell. -/
@[reassoc]
theorem tensorCompLeft_inv_natural (Z : B) {X X' X'' : B} {x x' : X ⟶ X'} (ξ : x ⟶ x')
    (y : X' ⟶ X'') :
    (S.tensorCompLeft Z x y).inv ≫ tensorMap₂ S.tensor (𝟙 (𝟙 Z)) (ξ ▷ y) =
      tensorMap₂ S.tensor (𝟙 (𝟙 Z)) ξ ▷ S.tensorHom (𝟙 Z) y ≫ (S.tensorCompLeft Z x' y).inv := by
  have h := tensorator_naturality S.tensor (𝟙 (𝟙 Z)) (𝟙 (𝟙 Z)) ξ (𝟙 y)
  simp only [id_whiskerRight, whiskerLeft_id, Category.comp_id, tensorMap₂_id] at h
  simp only [TensorAssociator.tensorCompLeft, TensorAssociator.tensorHomIso, Iso.trans_inv,
    Iso.symm_inv, Category.assoc]
  refine Eq.trans ?_ ((reassoc_of% h) _)
  refine congrArg ((tensorator S.tensor (𝟙 Z) (𝟙 Z) x y).hom ≫ ·) ?_
  refine (tensorMap₂_comp S.tensor _ _ _ _).symm.trans
    (Eq.trans ?_ (tensorMap₂_comp S.tensor _ _ _ _))
  simp

/-- Tensoring with an identity on the right commutes with the whiskering of a 2-cell. -/
@[reassoc]
theorem tensorCompRight_inv_natural {X X' X'' : B} {x x' : X ⟶ X'} (ξ : x ⟶ x') (y : X' ⟶ X'')
    (Z : B) :
    (S.tensorCompRight x y Z).inv ≫ tensorMap₂ S.tensor (ξ ▷ y) (𝟙 (𝟙 Z)) =
      tensorMap₂ S.tensor ξ (𝟙 (𝟙 Z)) ▷ S.tensorHom y (𝟙 Z) ≫ (S.tensorCompRight x' y Z).inv := by
  have h := tensorator_naturality S.tensor ξ (𝟙 y) (𝟙 (𝟙 Z)) (𝟙 (𝟙 Z))
  simp only [id_whiskerRight, whiskerLeft_id, Category.comp_id, tensorMap₂_id] at h
  simp only [TensorAssociator.tensorCompRight, TensorAssociator.tensorHomIso, Iso.trans_inv,
    Iso.symm_inv, Category.assoc]
  refine Eq.trans ?_ ((reassoc_of% h) _)
  refine congrArg ((tensorator S.tensor x y (𝟙 Z) (𝟙 Z)).hom ≫ ·) ?_
  refine (tensorMap₂_comp S.tensor _ _ _ _).symm.trans
    (Eq.trans ?_ (tensorMap₂_comp S.tensor _ _ _ _))
  simp

variable {A : B} {U : TensorUnit S} {ν : TwoUnitors U} {m : S.tensorObj A A ⟶ A}
  {u u' : U.unit ⟶ A} {α : S.tensorHom m (𝟙 A) ≫ m ≅ S.assocApp A A A ≫ S.tensorHom (𝟙 A) m ≫ m}
  {l : S.tensorHom u (𝟙 A) ≫ m ≅ U.lApp A} {r : S.tensorHom (𝟙 A) u ≫ m ≅ U.rApp A}

/-- The triangle equation is kept when both unitors are composed with an invertible 2-cell into
the unit. -/
theorem triangleLaw_changeUnit (h : Pseudomonoid.TriangleLaw ν m u α l r)
    (s : u' ≅ u) :
    Pseudomonoid.TriangleLaw ν m u' α
      (whiskerRightIso (S.tensorHomIso s (Iso.refl (𝟙 A))) m ≪≫ l)
      (whiskerRightIso (S.tensorHomIso (Iso.refl (𝟙 A)) s) m ≪≫ r) := by
  unfold Pseudomonoid.TriangleLaw at h ⊢
  have eR : tensorMap₂ S.tensor (tensorMap₂ S.tensor (𝟙 (𝟙 A)) s.hom ▷ m ≫ r.hom) (𝟙 (𝟙 A)) =
      tensorMap₂ S.tensor (tensorMap₂ S.tensor (𝟙 (𝟙 A)) s.hom ▷ m) (𝟙 (𝟙 A)) ≫
        tensorMap₂ S.tensor r.hom (𝟙 (𝟙 A)) := by
    rw [← tensorMap₂_comp, Category.comp_id]
  have eL : tensorMap₂ S.tensor (𝟙 (𝟙 A)) (tensorMap₂ S.tensor s.hom (𝟙 (𝟙 A)) ▷ m ≫ l.hom) =
      tensorMap₂ S.tensor (𝟙 (𝟙 A)) (tensorMap₂ S.tensor s.hom (𝟙 (𝟙 A)) ▷ m) ≫
        tensorMap₂ S.tensor (𝟙 (𝟙 A)) l.hom := by
    rw [← tensorMap₂_comp, Category.comp_id]
  have tR : ((S.tensorCompRight (S.tensorHom (𝟙 A) u') m A).symm ≪≫ S.tensorHomIso
        (whiskerRightIso (S.tensorHomIso (Iso.refl (𝟙 A)) s) m ≪≫ r) (Iso.refl (𝟙 A))).hom =
      tensorMap₂ S.tensor (tensorMap₂ S.tensor (𝟙 (𝟙 A)) s.hom) (𝟙 (𝟙 A)) ▷ S.tensorHom m (𝟙 A) ≫
        ((S.tensorCompRight (S.tensorHom (𝟙 A) u) m A).symm ≪≫
          S.tensorHomIso r (Iso.refl (𝟙 A))).hom :=
    (congrArg (_ ≫ ·) eR).trans (tensorCompRight_inv_natural_assoc _ _ _ _)
  have tL : ((S.tensorCompLeft A (S.tensorHom u' (𝟙 A)) m).symm ≪≫ S.tensorHomIso
        (Iso.refl (𝟙 A)) (whiskerRightIso (S.tensorHomIso s (Iso.refl (𝟙 A))) m ≪≫ l)).hom =
      tensorMap₂ S.tensor (𝟙 (𝟙 A)) (tensorMap₂ S.tensor s.hom (𝟙 (𝟙 A))) ▷ S.tensorHom (𝟙 A) m ≫
        ((S.tensorCompLeft A (S.tensorHom u (𝟙 A)) m).symm ≪≫
          S.tensorHomIso (Iso.refl (𝟙 A)) l).hom :=
    (congrArg (_ ≫ ·) eL).trans (tensorCompLeft_inv_natural_assoc _ _ _ _)
  rw [tR, tL]
  exact triangle_aux α.hom _ _ _ _ _ _ _ (assocNat_natural (𝟙 (𝟙 A)) s.hom (𝟙 (𝟙 A))) h

/-- The balanced pseudomonoid `P` with the unit `u` in place of its unit, along an invertible
2-cell `s` from `u`: the unitors are composed with `s` and all other cells are those of `P`. -/
def changeUnit {M : SymMonBicat.{w, v, u}} (P : BalancedPseudomonoid M)
    {u : M.monoidal.tensorUnit.unit ⟶ P.carrier} (s : u ≅ P.one) : BalancedPseudomonoid M where
  __ := P
  one := u
  leftUnit :=
    whiskerRightIso (M.monoidal.tensorHomIso s (Iso.refl (𝟙 P.carrier))) P.mul ≪≫ P.leftUnit
  rightUnit :=
    whiskerRightIso (M.monoidal.tensorHomIso (Iso.refl (𝟙 P.carrier)) s) P.mul ≪≫ P.rightUnit
  triangle := triangleLaw_changeUnit P.triangle s
  twist_one := by
    have h := whisker_exchange s.hom P.twist.hom
    rw [show P.one ◁ P.twist.hom = 𝟙 _ from P.twist_one, Category.comp_id] at h
    exact (cancel_mono (s.hom ▷ 𝟙 P.carrier)).1 (h.trans (Category.id_comp _).symm)

end FurtherTheory.SignatureCircle
