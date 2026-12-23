/-
The cocycle law for half-braided endofunctors that pass each other.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.Merging
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.TripleBraidExchange
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.TriplePasting

/-!
# Four half-braided endofunctors in the opposite order

Three half-braided endofunctors of a module 2-category are brought into the opposite order in two
ways, and `tripleBraid` compares them. For four half-braided endofunctors `X`, `Y`, `Z` and `W`
these comparisons satisfy a cocycle law: the exchange of `W` moves the comparison of the other
three, and the half-braiding of a tensor product is composite.

* `FurtherProofs.EmergentFermions.readTripleBraiding`: the half-braiding of a tensor product of
  three.
* `FurtherProofs.EmergentFermions.tripleBraid_cocycle`: the cocycle law.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- A square compared with a pasting of two squares, written out. -/
theorem core_squareCommPaste {a b a' b' c c' : Q} {p : a ⟶ a'} {g' : a' ⟶ b'} {g : a ⟶ b}
    {P : b ⟶ b'} {A : p ≫ g' ≅ g ≫ P} {s : a ⟶ c} {j : c ⟶ b} {w : c ⟶ c'} {k : a' ⟶ c'}
    {l : c' ⟶ b'} {nI : p ≫ k ≅ s ≫ w} {S : w ≫ l ≅ j ≫ P} {σ : g ≅ s ≫ j} {σ' : g' ≅ k ≫ l}
    (h : SquareComm A (CategoryTheory.Bicategory.pasteNat nI S) σ.hom σ'.hom) :
    p ◁ σ'.hom ⊗≫ nI.hom ▷ l ⊗≫ s ◁ S.hom ⊗≫ 𝟙 (s ≫ j ≫ P) =
      A.hom ⊗≫ σ.hom ▷ P ⊗≫ 𝟙 (s ≫ j ≫ P) := by
  unfold SquareComm at h
  simp only [CategoryTheory.Bicategory.pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom] at h
  calc
    _ = (p ◁ σ'.hom ≫ (α_ p k l).inv ≫ nI.hom ▷ l ≫ (α_ s w l).hom ≫ s ◁ S.hom ≫
          (α_ s j P).inv) ⊗≫ 𝟙 (s ≫ j ≫ P) := by bicategory
    _ = _ := by rw [h]; bicategory

variable {P : Type u₁} [Bicategory.{w₁, v₁} P] {F : P ⥤ᵖ Q}

/-- Two splittings of a threefold composite compared. -/
theorem core_splitCompared {o₁ : Q} {p₀ p₁ p₂ : P}
    {s : p₀ ⟶ p₁} {h : p₁ ⟶ p₂} {c : p₀ ⟶ p₂} {z : F.obj p₂ ⟶ o₁} {g₀ g₀' : F.obj p₀ ⟶ o₁}
    {j : F.obj p₁ ⟶ o₁} (σ₀ : g₀ ≅ F.map s ≫ j) (κ : j ≅ F.map h ≫ z) (σ₀' : g₀' ≅ F.map c ≫ z)
    (τ : c ≅ s ≫ h) :
    (((σ₀' ≪≫ whiskerRightIso (F.map₂Iso τ) z) ≪≫ (σ₀ ≪≫ whiskerLeftIso _ κ ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (F.mapComp s h).symm z).symm).symm).hom ≫ σ₀'.hom ≫
          (F.map₂Iso τ ≪≫ F.mapComp s h).hom ▷ z ≫ (α_ _ _ _).hom = σ₀.hom ≫ F.map s ◁ κ.hom := by
  have h' : F.map₂ τ.inv ▷ z ≫ F.map₂ τ.hom ▷ z = 𝟙 _ := by
    rw [← comp_whiskerRight, ← F.map₂_comp, Iso.inv_hom_id, F.map₂_id, id_whiskerRight]
  simp [reassoc_of% h']

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  (L : CentreLaws (LinearModuleEnd.monoidal k A))
  (X Y Z W : HalfBraided (LinearModuleEnd.monoidal k A)) (m : M)

/-- The half-braiding of a tensor product of three objects bracketed to the right, read like the one
bracketed to the left. -/
def readTripleBraiding :
    (tensorFamily Y.braiding.app (L.tensor.obj (Z, W)).braiding.app X.obj).hom.trans.app m ≅
      sharpApp W X.obj (Z.obj.1.obj (Y.obj.1.obj m)) ≫
        W.obj.1.map ((tensorFamily Y.braiding.app Z.braiding.app X.obj).hom.trans.app m) :=
  readTensorBraiding Y (L.tensor.obj (Z, W)) X.obj m ≪≫
    whiskerRightIso (readTensorBraiding Z W X.obj (Y.obj.1.obj m)) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ ((W.obj.1.mapComp _ _).symm ≪≫
        W.obj.1.map₂Iso (readTensorBraiding Y Z X.obj m).symm)

/-- **The cocycle law for half-braided endofunctors that pass each other.** -/
theorem tripleBraid_cocycle : TripleCocycle (P := M) (Q := M) (G := X.obj.1.toPseudofunctor)
    (overId W.obj.1.toPseudofunctor (exchangeSquare (sharpFunctor W)
      ((LinearModuleEnd.monoidal k A).assocApp X.obj Y.obj Z.obj) m)).symm
    (tripleBraid X Y Z (W.obj.1.obj m)) (tripleBraid X (L.tensor.obj (Y, Z)) W m)
    (readTensorBraiding (L.tensor.obj (Y, Z)) W X.obj m ≪≫ (readTripleBraiding L X Y Z W m).symm)
    (tripleBraid Y Z W m) (tripleBraid (L.tensor.obj (X, Y)) Z W m)
    ((Y.braiding.app X.obj).hom.trans.naturality (sharpApp W Z.obj m)).symm
    (tripleBraid X Y (L.tensor.obj (Z, W)) m) := by
  let E := LinearModuleEnd.monoidal k A
  let V := sharpFunctor W
  have hE := core_tripleMoved (Q := M)
    (overId V.toPseudofunctor (exchangeSquare V (E.assocApp X.obj Y.obj Z.obj) m)).symm
    (tripleBraid X Y Z (V.obj m))
    (exchangeSquare V (tensorFamily Y.braiding.app Z.braiding.app X.obj) m)
    (exchangeLeft V X.obj (Z.braiding.app Y.obj) m)
    (overId V.toPseudofunctor (exchangeInvAssoc V X.obj Y.obj Z.obj m)).symm
    (exchangeSquare V (Z.braiding.app (E.tensorObj X.obj Y.obj)) m)
    (exchangeRight V (Y.braiding.app X.obj) Z.obj m)
    (V.toPseudofunctor.mapSquare (tripleBraid X Y Z m))
    (exchangeSplit V X.obj (E.tensorObj Y.obj Z.obj) m)
    (exchangeSplit V (E.tensorObj X.obj Y.obj) Z.obj m)
    (exchangeSplit V (E.tensorObj Y.obj X.obj) Z.obj m)
    (exchangeSplit V X.obj (E.tensorObj Z.obj Y.obj) m)
    (X.obj.1.map₂Iso (exchangeSplit V Y.obj Z.obj m) ≪≫ X.obj.1.mapComp _ _)
    (exchangeSplit V X.obj Y.obj (Z.obj.1.obj m))
    ((Y.braiding.app X.obj).hom.trans.naturality (V.χApp Z.obj m)).symm
    (exchangeSquare V (Y.braiding.app X.obj) (Z.obj.1.obj m))
    (X.obj.1.toPseudofunctor.mapSquare (exchangeSquare V (Z.braiding.app Y.obj) m))
    (exchangeNat V X.obj (sharpApp Z Y.obj m))
    (core_tripleOver (F := V.toPseudofunctor) _ _ _ _ _ _ _ _ (overCell_tripleBraid V X Y Z m))
    (core_squareCommPaste (Q := M) (exchangeSplit_right V (Y.braiding.app X.obj) Z.obj m))
    (core_squareCommPaste (Q := M) (exchangeSplit_left V X.obj (Z.braiding.app Y.obj) m))
    (by
      rw [overId_exchangeInvAssoc]
      exact core_splitCompared (F := X.obj.1.toPseudofunctor) _ _ _ _)
  have hC := core_tripleTensor (Q := M) (F := W.obj.1.toPseudofunctor)
    (exchangeSquare (sharpFunctor W) (Y.braiding.app X.obj) (Z.obj.1.obj m))
    (exchangeSquare (sharpFunctor Z) (Y.braiding.app X.obj) m)
    (exchangeSplit (sharpFunctor Z) X.obj Y.obj m)
    (exchangeSplit (sharpFunctor W) X.obj Y.obj (Z.obj.1.obj m))
    (exchangeNat (sharpFunctor W) X.obj (sharpApp Z Y.obj m)) (readTensorBraiding Y Z X.obj m)
    (exchangeSquare (sharpFunctor (L.tensor.obj (Z, W))) (Y.braiding.app X.obj) m)
    (exchangeSplit (sharpFunctor (L.tensor.obj (Z, W))) X.obj Y.obj m)
    (X.obj.1.map₂Iso (readTensorBraiding Z W Y.obj m)) (X.obj.1.mapComp _ _).symm
    (readTensorBraiding Z W X.obj (Y.obj.1.obj m))
    (readTensorBraiding Y (L.tensor.obj (Z, W)) X.obj m)
    (readTensorBraiding Z W (E.tensorObj X.obj Y.obj) m)
    (readTensorBraiding Z W (E.tensorObj Y.obj X.obj) m)
    (by
      rw [exchangeSquare_sharpFunctor, exchangeSquare_sharpFunctor, exchangeSquare_sharpFunctor]
      exact squareComm_tensorSquare L Z W (Y.braiding.app X.obj) m)
    (by
      rw [exchangeSplit_sharpFunctor]
      exact (sharpSplit_tensor L Z W Y.obj X.obj m).trans
        (congrArg _ (exchangeSplit_composite _ _ _ _ _)))
  exact tripleCocycle_of_split (P := M) (Q := M) (G := X.obj.1.toPseudofunctor) _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ hE hC

end FurtherProofs.EmergentFermions

end
