/-
The cell of a braiding of half-braided module endofunctors, read at an object.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.BraidPasting
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.OmegaStar
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.TensorCell
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.SplitIso

/-!
# The cell of a braiding at an object

The braiding of two half-braided endofunctors `(a, h)` and `(c, l)` is `h` at `c`. At an object its
cell at `X` is pasted from the naturality square of `h` at `l_X` and from `h` at `c ⊗ X` and at
`X ⊗ c`, split into their factors.

* `FurtherProofs.EmergentFermions.cellSquare_braidingCell`: this comparison.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open FarTopology.Fusion.OppEnd
open HigherFusion.LinearModuleEnd (cellApp cellIso)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

/-- A read square between composites, freed of the readings of its outer sides. -/
theorem core_squareOfReads {Q : Type u₁} [Bicategory.{w₁, v₁} Q] {o p q r : Q} {U u : o ⟶ p}
    {T t : p ⟶ r} {T' t' : o ⟶ q} {L l : q ⟶ r} (eU : U ≅ u) (eT : T ≅ t) (eT' : T' ≅ t')
    (eL : L ≅ l) (γ : U ≫ T ≅ T' ≫ L) {P : u ≫ t ⟶ t' ≫ l}
    (h : Reads γ.hom (readComp eU eT) (readComp eT' eL) P) :
    (whiskerLeftIso u eT.symm ≪≫ (whiskerRightIso eU.symm T ≪≫ γ ≪≫ whiskerLeftIso T' eL) ≪≫
      whiskerRightIso eT' l).hom = P := by
  simp only [Reads, readComp, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Category.assoc] at h ⊢
  rw [whisker_exchange eT'.hom eL.hom, h]
  simp

/-- A cell between read composites, with the readings of the source in the other order. -/
theorem core_conjCell {Q : Type u₁} [Bicategory.{w₁, v₁} Q] {o p q r s : Q} {E : o ⟶ p}
    {e₁ : o ⟶ q} {e₂ : q ⟶ p} {T t : p ⟶ r} {F : o ⟶ r} {f₁ : o ⟶ s} {f₂ : s ⟶ r} {f : o ⟶ r}
    (e : E ≅ e₁ ≫ e₂) (d : T ≅ t) (N : F ≅ E ≫ T) (W : F ≅ f) (a : f ≅ f₁ ≫ f₂) :
    (α_ e₁ e₂ t).inv ≫ ((readComp e d).symm ≪≫ N.symm ≪≫ W).hom ≫ a.hom =
      ((α_ e₁ e₂ t).symm ≪≫ whiskerRightIso e.symm t ≪≫ whiskerLeftIso E d.symm ≪≫ N.symm ≪≫
        W ≪≫ a).hom := by
  simp [readComp, ← whisker_exchange_assoc e.inv]

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)
  {a c : LinearModuleEnd k A}

/-- The cell of a braiding at an object. -/
theorem cellSquare_braidingCell {h : BraidFamily (OppEnd.monoidal k A).toTensorAssociator a}
    (n : FamilySquares (OppEnd.monoidal k A).toTensorAssociator h)
    (Rh : ∀ X Y, MonoidalityCell (OppEnd.monoidal k A).toTensorAssociator h X Y)
    (l : BraidFamily (OppEnd.monoidal k A).toTensorAssociator c)
    (X : LinearModuleEnd k A) (m : M) :
    whiskerLeftIso ((h c).hom.trans.app (X.1.obj m)) (readTensorFamily k A l h X m).symm ≪≫
        cellSquare k A (braidingCell n Rh l) X m ≪≫
        whiskerRightIso (readTensorFamily k A h l X m) (X.1.map ((h c).hom.trans.app m)) =
      (α_ _ _ _).symm ≪≫
        whiskerRightIso (splitIso k A (Rh c X) m).symm ((l X).hom.trans.app (a.1.obj m)) ≪≫
        whiskerLeftIso _ (readRight k A (l X) a m).symm ≪≫
        (cellIso k A (n (l X)) m).symm ≪≫
        readComp (readLeft k A a (l X) m) (splitIso k A (Rh X c) m) ≪≫ (α_ _ _ _).symm := by
  let κ := (readComp (splitIso k A (Rh c X) m) (readRight k A (l X) a m)).symm ≪≫
    (cellIso k A (n (l X)) m).symm ≪≫
      readComp (readLeft k A a (l X) m) (splitIso k A (Rh X c) m)
  have h₀ := core_braidPasting (readAssoc k A a c X m) (splitIso k A (Rh c X) m)
    (readAssoc k A c X a m) (readAssocInv k A c X a m) (readRight k A (h c) X m)
    (readAssoc k A c a X m) (readLeft k A c (h X) m) (readRight k A (l X) a m)
    (readAssoc k A X c a m) (readLeft k A a (l X) m) (readAssocInv k A a X c m)
    (readAssoc k A a X c m) (splitIso k A (Rh X c) m) (readRight k A (h X) c m)
    (readAssoc k A X a c m) (readLeft k A X (h c) m)
    (cellIso k A (Rh c X) m) (cellIso k A ((tensorAssociator k A).assocUnitIso c X a) m)
    (cellIso k A (n (l X)) m)
    (cellIso k A ((tensorAssociator k A).assocCounitIso a X c) m)
    (cellIso k A (Rh X c) m) κ (reads_splitIso k A (Rh c X) m)
    (reads_assocUnitIso k A c X a m) ((Reads.mk _ _ _).of_eq rfl (Category.assoc _ _ _).symm)
    (reads_assocCounitIso k A a X c m) (reads_splitIso k A (Rh X c) m)
  exact Iso.ext ((core_squareOfReads (Q := M) (readRight k A (h c) X m)
    (readTensorFamily k A l h X m) (readTensorFamily k A h l X m) (readLeft k A X (h c) m)
    (cellIso k A (braidingCell n Rh l X) m) h₀).trans
      (core_conjCell (Q := M) (splitIso k A (Rh c X) m) (readRight k A (l X) a m)
        (cellIso k A (n (l X)) m) _ (α_ _ _ _).symm))

end FurtherProofs.EmergentFermions

end
