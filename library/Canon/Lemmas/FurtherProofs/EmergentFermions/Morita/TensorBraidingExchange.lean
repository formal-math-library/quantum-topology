/-
The exchange of a module 2-functor with a composite half-braiding.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.Pass
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.TensorBraidingReading

/-!
# The exchange with a composite half-braiding

A module 2-functor `T` over the endofunctors is exchanged with the half-braidings of half-braided
endofunctors. Its exchange with the half-braiding of a tensor product is pasted from those with the
half-braidings of the factors.

* `FurtherProofs.EmergentFermions.readsOver_exchangeSquare_tensorFamily`: the exchange with the
  composite half-braiding.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Pseudofunctor (OverCell)
open HigherFusion.LinearModuleEnd (cellIso)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {D : Type u₂} [Bicategory.{w₂, v₂} D] {E : Type u₁} [Bicategory.{w₁, v₁} E] {F : D ⥤ᵖ E}
  {z w x : E} {X Y Z : D}

/-- Identity squares before, between and after two squares drop out. -/
theorem overCell_readDrop {e : z ⟶ F.obj X} {e' : w ⟶ F.obj Y} {e'' : x ⟶ F.obj Z} {u : z ⟶ w}
    {v : w ⟶ x} {p : X ⟶ Y} {q : Y ⟶ Z} (n : u ≫ e' ≅ e ≫ F.map p) (m : v ≫ e'' ≅ e' ≫ F.map q) :
    F.OverCell (F.compOver (F.idOver e) (F.compOver n (F.compOver (F.idOver e')
        (F.compOver m (F.idOver e''))))) (F.compOver n m) (readDrop u v).hom (readDrop p q).hom :=
  ((OverCell.leftUnitor_hom _).comp (((OverCell.leftUnitor_hom _).comp
    (OverCell.rightUnitor_hom m)).whiskerLeft n)).of_eq (by simp) (congrArg F.map₂ (by simp))

/-- The inverse of a counit that reads as a unitor. -/
theorem core_counitReading {o : E} {i : o ⟶ o} (c : i ≫ 𝟙 o ≅ 𝟙 o) {r : i ≅ 𝟙 o}
    (h : Reads c.hom (readComp r (Iso.refl (𝟙 o))) (Iso.refl (𝟙 o)) (λ_ (𝟙 o)).hom) :
    c.inv ≫ (readComp r (Iso.refl (𝟙 o))).hom = (λ_ (𝟙 o)).inv := by
  simpa [Reads] using Reads.inv (η' := λ_ (𝟙 o)) h

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  (T : ModuleTwoFunctor (evalModule k A) (evalModule k A))

/-- The exchanges with the two bracketings agree, along the inverse associator. -/
theorem readsOver_exchangeSquare_invAssoc (G H K : LinearModuleEnd k A) (m : M) :
    ReadsOver T.toPseudofunctor
      (exchangeSquare T ((LinearModuleEnd.monoidal k A).assocInvApp K H G) m)
      (readInvAssoc k A K H G (T.obj m)) (readInvAssoc k A K H G m)
      (exchangeSplitLeft T G H K m) (exchangeSplitRight T G H K m)
      (T.toPseudofunctor.idOver
        (G.1.map (H.1.map (T.χApp K m) ≫ T.χApp H (K.1.obj m)) ≫
          T.χApp G (H.1.obj (K.1.obj m)))) :=
  readsOver_of_inverse (F := T.toPseudofunctor) (readsOver_exchangeSquare_assocInv T G H K m)
    (overCell_exchangeSquare_inverse T ((LinearModuleEnd.monoidal k A).assocCounitIso K H G).inv m)
    (core_counitReading (cellIso k A ((LinearModuleEnd.monoidal k A).assocCounitIso K H G) _)
      (reads_endAssocCounit k A K H G (T.obj m)))
    (core_counitReading (cellIso k A ((LinearModuleEnd.monoidal k A).assocCounitIso K H G) _)
      (reads_endAssocCounit k A K H G m))

variable (X Y : HalfBraided (LinearModuleEnd.monoidal k A)) (G : LinearModuleEnd k A) (m : M)

/-- **The exchange with a composite half-braiding** is pasted from those with the factors. -/
theorem readsOver_exchangeSquare_tensorFamily :
    ReadsOver T.toPseudofunctor
      (exchangeSquare T (tensorFamily X.braiding.app Y.braiding.app G) m)
      (readTensorBraiding X Y G (T.obj m)) (readTensorBraiding X Y G m)
      (exchangeSplitRight T G Y.obj X.obj m) (exchangeSplitLeft T Y.obj X.obj G m)
      (T.toPseudofunctor.compOver (exchangedRight T (Y.braiding.app G) X.obj m)
        (exchangeImage T Y.obj (passedSquare X T G m))) := by
  have h := (readsOver_exchangeSquare_assocInv T G Y.obj X.obj m).compOver (F := T.toPseudofunctor)
    ((readsOver_exchangedRight T (Y.braiding.app G) X.obj m).compOver (F := T.toPseudofunctor)
      ((readsOver_exchangeSquare_invAssoc T Y.obj G X.obj m).compOver (F := T.toPseudofunctor)
        ((readsOver_exchangedLeft T Y.obj (X.braiding.app G) m).compOver (F := T.toPseudofunctor)
          (readsOver_exchangeSquare_assocInv T Y.obj X.obj G m))))
  have e : exchangeSquare T (tensorFamily X.braiding.app Y.braiding.app G) m = _ :=
    (exchangeSquare_comp T _ _ m).trans (congrArg (T.toPseudofunctor.compOver _)
      ((exchangeSquare_comp T _ _ m).trans (congrArg (T.toPseudofunctor.compOver _)
        ((exchangeSquare_comp T _ _ m).trans (congrArg (T.toPseudofunctor.compOver _)
          (exchangeSquare_comp T _ _ m))))))
  rw [e]
  exact (h.trans (F := T.toPseudofunctor) ((readsOver_refl_iff (F := T.toPseudofunctor)).2
    (overCell_readDrop (F := T.toPseudofunctor) (exchangedRight T (Y.braiding.app G) X.obj m)
      (exchangeImage T Y.obj (passedSquare X T G m))))).congr (F := T.toPseudofunctor)
        (congrArg Iso.hom (readTensorBraiding_eq X Y G _)).symm
        (congrArg Iso.hom (readTensorBraiding_eq X Y G m)).symm (Category.comp_id _)
        (Category.comp_id _)

end FurtherProofs.EmergentFermions

end
