/-
Module 2-functors over the endofunctors move three half-braided endofunctors that pass each other.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.TensorBraidingExchange
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.TripleBraid

/-!
# Moving three half-braided endofunctors that pass each other

A module 2-functor `V` over the endofunctors exchanges with every endofunctor, and its exchange is
natural. It therefore carries the comparison of the two orders in which three half-braided
endofunctors pass each other at `m` to the one at `V m`.

* `FurtherProofs.EmergentFermions.overCell_tripleBraid`: the exchange lies over the comparison.
* `FurtherProofs.EmergentFermions.overId_exchangeInvAssoc`: the exchange with an inverse
  associator compares two splittings.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Pseudofunctor (OverCell)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {P : Type u₁} [Bicategory.{w₁, v₁} P] {Q : Type u₂} [Bicategory.{w₂, v₂} Q]
  {F : P ⥤ᵖ Q} {x : P} {z : Q}

/-- A square that reads as an identity square compares its sides as read. -/
theorem core_overId_split {e e' E : z ⟶ F.obj x} {u : z ⟶ z} {p : x ⟶ x} {n : u ≫ e' ≅ e ≫ F.map p}
    {eu : u ≅ 𝟙 z} {ep : p ≅ 𝟙 x} {L : e ≅ E} {R : e' ≅ E}
    (h : ReadsOver F n eu ep L R (F.idOver E)) :
    overId F (whiskerRightIso eu.symm e' ≪≫ n ≪≫ whiskerLeftIso e (F.map₂Iso ep)) =
      R ≪≫ L.symm := by
  have h' : ReadsOver F (whiskerRightIso eu.symm e' ≪≫ n ≪≫ whiskerLeftIso e (F.map₂Iso ep))
      (Iso.refl _) (Iso.refl _) L R (F.idOver E) :=
    h.congr_sides (r := eu) (r' := ep) (OppEnd.core_legsConj eu (F.map₂Iso ep) n)
      (s := Iso.refl _) (s' := Iso.refl _) (OverCell.refl _) rfl rfl
  rw [readsOver_idOver_iff] at h'
  ext
  simp only [overId, Iso.trans_hom (λ_ e').symm, Iso.trans_hom _ (_ ≪≫ ρ_ e), h']
  simp [← Bicategory.whiskerLeft_comp_assoc]

end Plain

open HigherFusion.LinearModuleEnd (cellApp)
open FarTopology.Fusion.OppEnd (core_legsConj)

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  (V : ModuleTwoFunctor (evalModule k A) (evalModule k A))

/-- The exchange square of an inverse associator. -/
def exchangeInvAssoc (G H K : LinearModuleEnd k A) (m : M) :
    𝟙 (G.1.obj (H.1.obj (K.1.obj (V.obj m)))) ≫ V.χApp ((LinearModuleEnd.monoidal k A).tensorObj
        ((LinearModuleEnd.monoidal k A).tensorObj K H) G) m ≅
      V.χApp ((LinearModuleEnd.monoidal k A).tensorObj K
        ((LinearModuleEnd.monoidal k A).tensorObj H G)) m ≫
          V.map (𝟙 (G.1.obj (H.1.obj (K.1.obj m)))) :=
  whiskerRightIso (readInvAssoc k A K H G (V.obj m)).symm _ ≪≫
    exchangeSquare V ((LinearModuleEnd.monoidal k A).assocInvApp K H G) m ≪≫
      whiskerLeftIso _ (V.map₂Iso (readInvAssoc k A K H G m))

/-- The exchange square of an inverse associator compares two splittings. -/
theorem overId_exchangeInvAssoc (G H K : LinearModuleEnd k A) (m : M) :
    overId V.toPseudofunctor (exchangeInvAssoc V G H K m) =
      exchangeSplitRight V G H K m ≪≫ (exchangeSplitLeft V G H K m).symm :=
  core_overId_split (F := V.toPseudofunctor) (readsOver_exchangeSquare_invAssoc V G H K m)

/-- Exchange squares lie over a 2-morphism between composites of three transformations. -/
theorem overCell_exchangeSquare_comp₃ {P Q R S Q' R' : LinearModuleEnd k A} {a : P ⟶ Q} {b : Q ⟶ R}
    {c : R ⟶ S} {a' : P ⟶ Q'} {b' : Q' ⟶ R'} {c' : R' ⟶ S} (δ : a ≫ b ≫ c ⟶ a' ≫ b' ≫ c') (m : M) :
    V.toPseudofunctor.OverCell
      (V.toPseudofunctor.compOver (exchangeSquare V a m)
        (V.toPseudofunctor.compOver (exchangeSquare V b m) (exchangeSquare V c m)))
      (V.toPseudofunctor.compOver (exchangeSquare V a' m)
        (V.toPseudofunctor.compOver (exchangeSquare V b' m) (exchangeSquare V c' m)))
      (cellApp k A δ (V.obj m)) (cellApp k A δ m) := by
  have h := exchangeSquare_map₂ V δ m
  rwa [exchangeSquare_comp₃, exchangeSquare_comp₃] at h

variable (X Y Z : HalfBraided (LinearModuleEnd.monoidal k A))

/-- **The exchange lies over the comparison of the two orders.** -/
theorem overCell_tripleBraid (m : M) :
    V.toPseudofunctor.OverCell
      (V.toPseudofunctor.compOver (exchangeRight V (Y.braiding.app X.obj) Z.obj m)
        (V.toPseudofunctor.compOver
          (exchangeSquare V
            (Z.braiding.app ((LinearModuleEnd.monoidal k A).tensorObj X.obj Y.obj)) m)
          (exchangeSquare V ((LinearModuleEnd.monoidal k A).assocApp X.obj Y.obj Z.obj) m)))
      (V.toPseudofunctor.compOver (exchangeInvAssoc V X.obj Y.obj Z.obj m)
        (V.toPseudofunctor.compOver (exchangeLeft V X.obj (Z.braiding.app Y.obj) m)
          (exchangeSquare V (tensorFamily Y.braiding.app Z.braiding.app X.obj) m)))
      (sharpApp Y X.obj (Z.obj.1.obj (V.obj m)) ◁ (ρ_ _).hom ≫ (tripleBraid X Y Z (V.obj m)).hom ≫
        (λ_ _).inv)
      (sharpApp Y X.obj (Z.obj.1.obj m) ◁ (ρ_ _).hom ≫ (tripleBraid X Y Z m).hom ≫ (λ_ _).inv) :=
  overCell_of_reads (F := V.toPseudofunctor)
    (overCell_exchangeSquare_comp₃ V (triplePass Z.braiding.squares Z.braiding.monoidality
      Y.braiding.app X.obj).hom m)
    (overCell_readComp (F := V.toPseudofunctor)
      (overCell_exchangeRight V (Y.braiding.app X.obj) Z.obj m)
      (overCell_readComp (F := V.toPseudofunctor) (t := Iso.refl _) (s := Iso.refl _)
        (OverCell.refl _) (t' := Iso.refl _) (s' := Iso.refl _) (OverCell.refl _)))
    (overCell_readComp (F := V.toPseudofunctor)
      (core_legsConj (readInvAssoc k A Z.obj Y.obj X.obj (V.obj m))
        (V.map₂Iso (readInvAssoc k A Z.obj Y.obj X.obj m)) _)
      (overCell_readComp (F := V.toPseudofunctor)
        (overCell_exchangeLeft V X.obj (Z.braiding.app Y.obj) m) (t' := Iso.refl _)
        (s' := Iso.refl _) (OverCell.refl _)))
    (reads_triplePass X Y Z (V.obj m)) (reads_triplePass X Y Z m)

end FurtherProofs.EmergentFermions

end
