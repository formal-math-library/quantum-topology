/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.LanglandsSatake.ExternalProduct

/-!
# The external product as a tensor product

The values of the external product are tensor products of inverse images, and its pairing is the
one of the two units. Proofs move between the two forms along these equations.

## Main results

* `LanglandsSatake.externalProduct_obj_obj_eq`, `LanglandsSatake.externalPairing_heq`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite DerivedGeometry ClassicalLanglands

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra

/-- A curried functor on a product of functors, on two objects. -/
theorem curry_prod_comp_obj_obj {A B C D E : Type*} [Category* A] [Category* B] [Category* C]
    [Category* D] [Category* E] (F : A ⥤ C) (G : B ⥤ D) (T : C × D ⥤ E) {H : A ⥤ B ⥤ E}
    (hH : H = Functor.curry.obj (F.prod G ⋙ T)) (M : A) (N : B) :
    (H.obj M).obj N = T.obj (F.obj M, G.obj N) := by
  subst hH
  rfl

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))}

/-- The values of the external product are tensor products of inverse images. -/
theorem externalProduct_obj_obj_eq (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    ((externalProduct X Y).obj M).obj N = (tensorModules (X ⨯ Y)).obj
      ((transferBimodule (prod.fst : X ⨯ Y ⟶ X)).sheafTensorOnSheaves.obj M,
        (transferBimodule (prod.snd : X ⨯ Y ⟶ Y)).sheafTensorOnSheaves.obj N) :=
  curry_prod_comp_obj_obj _ _ _ externalProduct_eq M N

variable [CharZero k] [Smooth X.hom] [Smooth Y.hom]

/-- The pairing is the one of the units of the two inverse images. -/
theorem externalPairing_heq (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    HEq (externalPairing X Y M N) (pairingOfMaps (transferUnit (prod.fst : X ⨯ Y ⟶ X) M)
      (transferUnit (prod.snd : X ⨯ Y ⟶ Y) N)) :=
  HEq.refl _

end LanglandsSatake

end
