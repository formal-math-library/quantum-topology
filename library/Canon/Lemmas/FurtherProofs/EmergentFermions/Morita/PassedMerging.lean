/-
Merging two half-braided endofunctors after they pass each other.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.MergingNatural
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.PassedBraiding
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.PassTransformation

/-!
# Merging after passing

Half-braided endofunctors `X` and `Y` of a module 2-category are module 2-functors over the
endofunctors. As such `X` passes `Y`, their composite merges into the tensor product, and the
braiding exchanges the factors of the tensor product. Passing and then merging is the same as
merging and then braiding: both are the half-braiding of `Y` at every object.

* `FurtherProofs.EmergentFermions.sharpPassIso`: the comparison.
* `FurtherProofs.EmergentFermions.sharpBraidIso`: the comparison followed by the braiding back.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

/-- Two readings of a cell between composites, compared. -/
theorem core_squareBetween {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {o p q r : Q} {U u : o ⟶ p}
    {T t : p ⟶ r} {T' t' : o ⟶ q} {L l : q ⟶ r} {eU : U ≅ u} {eT : T ≅ t} {eT' : T' ≅ t'}
    {eL : L ≅ l} {γ : U ≫ T ⟶ T' ≫ L} {B : u ≫ T ≅ T' ≫ l} {P : u ≫ t ≅ t' ≫ l}
    (h : Reads γ (readComp eU (Iso.refl T)) (readComp (Iso.refl T') eL) B.hom)
    (h' : Reads γ (readComp eU eT) (readComp eT' eL) P.hom) :
    B = whiskerLeftIso u eT ≪≫ P ≪≫ whiskerRightIso eT'.symm l := by
  ext
  rw [← cancel_epi (readComp eU (Iso.refl T)).hom, ← cancel_mono (eT'.hom ▷ l)]
  unfold Reads at h h'
  rw [← h]
  simp only [readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom,
    Bicategory.whiskerLeft_id, id_whiskerRight, Category.comp_id, Category.id_comp, Iso.symm_hom,
    Category.assoc, inv_hom_whiskerRight] at h' ⊢
  rw [whisker_exchange, h']

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  (L : CentreLaws (LinearModuleEnd.monoidal k A))
  (X Y : HalfBraided (LinearModuleEnd.monoidal k A))

/-- The square of the braiding is that of passing, between composite half-braidings. -/
theorem sharpHomSquare_braidApp (G : LinearModuleEnd k A) (m : M) :
    sharpHomSquare (L.braidApp Y X) G m = whiskerLeftIso _ (readTensorBraiding X Y G m) ≪≫
      invertSquare (E := M) (passedSquare X (sharpFunctor Y) G m) ≪≫
        whiskerRightIso (readTensorBraiding Y X G m).symm _ :=
  core_squareBetween (Q := M) (reads_sharpHomSquare (L.braidApp Y X) G m)
    (reads_sharpBraidingCell Y X G m)

/-- Passing, then merging, is merging followed by the braiding, at an object. -/
def sharpPassApp (m : M) :
    (passMap X (sharpObj Y) ≫ sharpMerge L X Y).hom.trans.app m ≅
      (sharpMerge L Y X ≫ sharp.map (L.braidApp Y X)).hom.trans.app m :=
  ρ_ _ ≪≫ (λ_ _).symm

/-- The comparison is natural in the object. -/
theorem squareComm_sharpPassApp {m m' : M} (x : m ⟶ m') :
    SquareComm ((passMap X (sharpObj Y) ≫ sharpMerge L X Y).hom.trans.naturality x)
      ((sharpMerge L Y X ≫ sharp.map (L.braidApp Y X)).hom.trans.naturality x)
      (sharpPassApp L X Y m).hom (sharpPassApp L X Y m').hom := by
  have h : (passMap X (sharpObj Y) ≫ sharpMerge L X Y).hom.trans.naturality x =
      pasteNat ((Y.braiding.app X.obj).hom.trans.naturality x) (idNat _) :=
    (naturality_comp_eq_pasteNat (exchange (sharpFunctor Y) X.obj)
      (𝟙 (X.obj.1.toPseudofunctor.comp Y.obj.1.toPseudofunctor)) x).trans
      (congrArg (pasteNat · _) (exchangeNat_sharpFunctor Y X.obj x))
  rw [h]
  exact (SquareComm.rightUnitor_hom (C := M) _).comp (SquareComm.leftUnitor_inv (C := M) _)

/-- The comparison is compatible with the exchange. -/
theorem legsComm_sharpPassApp (G : LinearModuleEnd k A) (m : M) :
    LegsComm (actionSquare (passMap X (sharpObj Y) ≫ sharpMerge L X Y).hom G m)
      (actionSquare (sharpMerge L Y X ≫ sharp.map (L.braidApp Y X)).hom G m)
      (G.1.map₂ (sharpPassApp L X Y m).hom) (sharpPassApp L X Y (G.1.obj m)).hom :=
  core_mergeModification (D := M) (E := M) G.1.toPseudofunctor (sharpHomSquare_braidApp L X Y G m)
    (core_legsSecond (E := M)
      (actionSquare_comp (passMap X (sharpObj Y)).hom (sharpMerge L X Y).hom G m)
      (actionSquare_passMap X (sharpObj Y) G m) (comparisonSquare_merge L X Y G m))
    (core_legsSecond (E := M)
      (actionSquare_comp (sharpMerge L Y X).hom (sharp.map (L.braidApp Y X)).hom G m)
      (comparisonSquare_merge L Y X G m) (comparisonSquare_sharpComparison (L.braidApp Y X) G m))

/-- **Passing, then merging, is merging followed by the braiding.** -/
def sharpPassIso : passMap X (sharpObj Y) ≫ sharpMerge L X Y ≅
    sharpMerge L Y X ≫ sharp.map (L.braidApp Y X) :=
  InducedBicategory.isoMk (ModuleTwoFunctor.isoMk
    (Pseudofunctor.StrongTrans.isoMk (fun m ↦ sharpPassApp L X Y m)
      fun x ↦ squareComm_sharpPassApp L X Y x)
    ((isModuleModification_iff _).2 fun G m ↦ legsComm_sharpPassApp L X Y G m))

/-- The comparison of the half-braiding with the braiding. -/
def sharpBraidIso : passMap X (sharpObj Y) ≫ sharpMerge L X Y ≫ sharp.map (L.braidApp X Y) ≅
    (sharpMerge L Y X ≫ sharp.map (L.braidApp Y X)) ≫ sharp.map (L.braidApp X Y) :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (sharpPassIso L X Y) _

end FurtherProofs.EmergentFermions

end
