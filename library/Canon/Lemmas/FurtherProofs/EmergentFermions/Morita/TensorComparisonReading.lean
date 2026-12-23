/-
The comparison of tensor products for half-braided endofunctors, at an object.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.TensorComparison

/-!
# The comparison of tensor products at an object

Half-braided endofunctors of a module 2-category give module 2-functors over the endofunctors, and
the comparison of tensor products is the braiding at every object. Its naturality squares are the
squares of the half-braidings.

* `FurtherProofs.EmergentFermions.readSharpTensor`: the comparison at an object.
* `FurtherProofs.EmergentFermions.reads_sharpTensorNat`: its naturality squares.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- Naturality of a composite with an identity, read without the identity. -/
theorem core_readsMergeNat {a b c d : Q} {T : a ⟶ b} {g' : b ⟶ d} {g : a ⟶ c} {T' : c ⟶ d}
    {S S' : T ≫ g' ≅ g ≫ T'} (h : S' = S) :
    Reads (pasteNat (ρ_ T ≪≫ (λ_ T).symm) S').hom
      (readComp (Iso.refl T) (λ_ g')) (readComp (λ_ g) (Iso.refl T')) S.hom := by
  subst h
  simp [Reads, readComp, pasteNat]

/-- A read square, read again along its sides and preceded by an identity. -/
theorem core_readsNatId {a b c d : Q} {T t : a ⟶ b} {g₁ g' : b ⟶ d} {g₀ g : a ⟶ c}
    {T' t' : c ⟶ d} {i : T ≅ T} (hi : i.hom = 𝟙 T) {S : T ≫ g₁ ≅ g₀ ≫ T'} {e : g₁ ≅ g'}
    {e' : g₀ ≅ g} {K : T ≫ g' ⟶ g ≫ T'} {r : T ≅ t} {l : T' ≅ t'} {g₁' : b ⟶ d} {g₀' : a ⟶ c}
    {s : g' ≅ g₁'} {s' : g ≅ g₀'} {N : t ≫ g₁' ⟶ g₀' ≫ t'}
    (h : Reads S.hom (readComp (Iso.refl T) e) (readComp e' (Iso.refl T')) K)
    (h' : Reads K (readComp r s) (readComp s' l) N) {r' : T ≅ t} (hr : r = r')
    {e₁ : g₁ ≅ g₁'} (he : e ≪≫ s = e₁) {e₁' : g₀ ≅ g₀'} (he' : e' ≪≫ s' = e₁') :
    Reads (whiskerRightIso i g₁ ≪≫ S).hom (readComp r' e₁) (readComp e₁' l) N := by
  subst hr he he'
  have h'' := h.transComp h'
  rw [Iso.refl_trans, Iso.refl_trans] at h''
  exact h''.of_eq (by simp [hi]) rfl

variable {R : Type u₁} [Bicategory.{w₁, v₁} R] (F : R ⥤ᵖ Q)

/-- A tensor product of identities is an identity. -/
theorem core_mapTensorId {a b : R} (p : a ⟶ b) {c : Q} (q : F.obj b ⟶ c) :
    F.map₂ (𝟙 p) ▷ q ≫ F.map p ◁ 𝟙 q = 𝟙 (F.map p ≫ q) := by
  simp

/-- The image of an identity is dropped. -/
theorem core_padImage {a b : R} {p : a ⟶ b} {q : F.obj a ⟶ F.obj b} (e : q ≅ F.map p) :
    e = e ≪≫ F.map₂Iso (Iso.refl p) :=
  Iso.ext ((Category.comp_id _).symm.trans (congrArg (e.hom ≫ ·) (F.map₂_id p).symm))

end Plain

open HigherFusion.LinearModuleEnd (cellApp cellIso)

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  (L : CentreLaws (LinearModuleEnd.monoidal k A))

/-- The comparison of tensor products at an object is the braiding. -/
def readSharpTensor (X Y : HalfBraided (LinearModuleEnd.monoidal k A)) (m : M) :
    ((sharpTensor L).app (X, Y)).hom.trans.app m ≅ sharpApp Y X.obj m :=
  λ_ _

variable {X Y X' Y' : HalfBraided (LinearModuleEnd.monoidal k A)}

/-- The naturality squares of the comparison of tensor products. -/
abbrev sharpTensorNat (f : X ⟶ X') (g : Y ⟶ Y') :
    (OppEnd.monoidal k (evalModule k A)).tensorHom (sharp.map f) (sharp.map g) ≫
        (sharpTensor L).app (X', Y') ≅
      (sharpTensor L).app (X, Y) ≫ sharp.map (L.tensor.map (f ×ₘ g)) :=
  tensorComparisonNat (S := L.tensorAssociator)
    (S' := (OppEnd.monoidal k (evalModule k A)).toTensorAssociator) (sharpTensor L) f g

/-- **The naturality of the comparison of tensor products** is that of a half-braiding. -/
theorem reads_sharpTensorNat (f : X ⟶ X') (g : Y ⟶ Y') (m : M) :
    Reads (cellApp k (evalModule k A) (sharpTensorNat L f g).hom m)
      (readComp (Iso.refl (((LinearModuleEnd.monoidal k A).tensorHom (TwoHalfBraiding.Hom.hom g)
        (TwoHalfBraiding.Hom.hom f)).hom.trans.app m)) (readSharpTensor L X' Y' m))
      (readComp (readSharpTensor L X Y m) (Iso.refl (((LinearModuleEnd.monoidal k A).tensorHom
        (TwoHalfBraiding.Hom.hom f) (TwoHalfBraiding.Hom.hom g)).hom.trans.app m)))
      (cellApp k A (crossSquare Y.braiding.squares (TwoHalfBraiding.Hom.cell g)
        (TwoHalfBraiding.Hom.hom f)).hom m) :=
  core_readsMergeNat (Q := M) (S := cellIso k A (crossSquare Y.braiding.squares
      (TwoHalfBraiding.Hom.cell g) (TwoHalfBraiding.Hom.hom f)) m)
    (S' := cellIso k (evalModule k A) (sharp.mapSquare (L.braid.bNat g f)) m)
    (Iso.ext ((Category.id_comp _).trans (Category.comp_id _)))

/-- The naturality of the comparison at an identity on the right. -/
theorem reads_sharpTensorNat_right (f : X ⟶ X') (Z : HalfBraided (LinearModuleEnd.monoidal k A))
    (m : M) :
    Reads (cellApp k (evalModule k A) (whiskerRightIso
        ((OppEnd.monoidal k (evalModule k A)).tensorHomIso (Iso.refl (sharp.map f))
          (sharp.mapId Z).symm) ((sharpTensor L).app (X', Z)) ≪≫ sharpTensorNat L f (𝟙 Z)).hom m)
      (readComp (OppEnd.readRight k (evalModule k A) (sharp.map f) (sharpObj Z) m ≪≫ Iso.refl _)
        (readSharpTensor L X' Z m))
      (readComp (readSharpTensor L X Z m)
        (OppEnd.readLeft k A Z.obj (TwoHalfBraiding.Hom.hom f) m))
      (sharpSquare Z (TwoHalfBraiding.Hom.hom f) m).hom :=
  core_readsNatId (Q := M)
    (i := cellIso k (evalModule k A) ((OppEnd.monoidal k (evalModule k A)).tensorHomIso
      (Iso.refl (sharp.map f)) (sharp.mapId Z).symm) m)
    (S := cellIso k (evalModule k A) (sharpTensorNat L f (𝟙 Z)) m)
    (core_mapTensorId (Q := M) (R := M) X.obj.1.toPseudofunctor _ _)
    (reads_sharpTensorNat L f (𝟙 Z) m)
    ((core_readsSquare (Q := M) (OppEnd.readRight k A (TwoHalfBraiding.Hom.hom f) Z.obj m)
      (OppEnd.readLeft k A Z.obj (TwoHalfBraiding.Hom.hom f) m)
      (cellIso k A (Z.braiding.squares (TwoHalfBraiding.Hom.hom f)) m)).of_eq
      (congrArg (fun z : _ ≅ _ ↦ cellApp k A z.hom m)
        (crossSquare_idCell (h := Z.braiding) (TwoHalfBraiding.Hom.hom f))) rfl)
    (Iso.trans_refl _).symm (Iso.trans_refl _) (Iso.trans_refl _)

/-- The naturality of the comparison at an identity on the left. -/
theorem reads_sharpTensorNat_left (Z : HalfBraided (LinearModuleEnd.monoidal k A)) (g : Y ⟶ Y')
    (m : M) {J : Z.obj.1.obj (Y.obj.1.obj m) ⟶ Y.obj.1.obj (Z.obj.1.obj m)}
    {J' : Z.obj.1.obj (Y'.obj.1.obj m) ⟶ Y'.obj.1.obj (Z.obj.1.obj m)}
    {s : sharpApp Y Z.obj m ≅ J} {s' : sharpApp Y' Z.obj m ≅ J'}
    {N : Z.obj.1.map ((TwoHalfBraiding.Hom.hom g).hom.trans.app m) ≫ J' ⟶
      J ≫ (TwoHalfBraiding.Hom.hom g).hom.trans.app (Z.obj.1.obj m)}
    (h : Reads (cellApp k A (TwoHalfBraiding.Hom.cell g Z.obj).hom m)
      (readComp (OppEnd.readLeft k A Z.obj (TwoHalfBraiding.Hom.hom g) m) s')
      (readComp s (OppEnd.readRight k A (TwoHalfBraiding.Hom.hom g) Z.obj m)) N) :
    Reads (cellApp k (evalModule k A) (whiskerRightIso
        ((OppEnd.monoidal k (evalModule k A)).tensorHomIso (sharp.mapId Z).symm
          (Iso.refl (sharp.map g))) ((sharpTensor L).app (Z, Y')) ≪≫
            sharpTensorNat L (𝟙 Z) g).hom m)
      (readComp (OppEnd.readLeft k (evalModule k A) (sharpObj Z) (sharp.map g) m ≪≫
        Z.obj.1.map₂Iso (Iso.refl _)) (readSharpTensor L Z Y' m ≪≫ s'))
      (readComp (readSharpTensor L Z Y m ≪≫ s)
        (OppEnd.readRight k A (TwoHalfBraiding.Hom.hom g) Z.obj m)) N :=
  core_readsNatId (Q := M)
    (i := cellIso k (evalModule k A) ((OppEnd.monoidal k (evalModule k A)).tensorHomIso
      (sharp.mapId Z).symm (Iso.refl (sharp.map g))) m)
    (S := cellIso k (evalModule k A) (sharpTensorNat L (𝟙 Z) g) m)
    (core_mapTensorId (Q := M) (R := M) Z.obj.1.toPseudofunctor _ _)
    (reads_sharpTensorNat L (𝟙 Z) g m)
    (h.of_eq (congrArg (fun z : _ ≅ _ ↦ cellApp k A z.hom m) (crossSquare_id (h := Y.braiding)
      (h' := Y'.braiding) (TwoHalfBraiding.Hom.cell g) Z.obj)) rfl)
    (core_padImage (Q := M) (R := M) Z.obj.1.toPseudofunctor _) rfl rfl

end FurtherProofs.EmergentFermions

end
