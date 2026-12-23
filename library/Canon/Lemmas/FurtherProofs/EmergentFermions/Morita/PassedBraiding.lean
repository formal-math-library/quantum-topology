/-
The cells of a half-braiding with a half-braided endofunctor, at an object.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.HexagonCell
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.PassNatural
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.TensorBraidingReading

/-!
# Half-braidings with half-braided endofunctors at an object

The half-braiding of `X` with a half-braided endofunctor `Y` is a transformation of half-braided
endofunctors. At an object its cell with an endofunctor `G` is the square by which `Y` passes the
action of `X`. The hexagonator at an object only moves identities.

* `FurtherProofs.EmergentFermions.reads_sharpBraidingCell`: the cell of the half-braiding.
* `FurtherProofs.EmergentFermions.reads_endHexagonCell`: the hexagonator.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

open HigherFusion.LinearModuleEnd (cellApp cellIso)

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  (X Y : HalfBraided (LinearModuleEnd.monoidal k A))

/-- The exchanged square of two half-braided endofunctors is a naturality square of a half-braiding
between split ends. -/
theorem passedSquare_sharpFunctor (G : LinearModuleEnd k A) (m : M) :
    passedSquare Y (sharpFunctor X) G m = Bicategory.conjSquare (B := M)
      (sharpSquare X (Y.braiding.app G) m) (sharpSplit X Y.obj G m) (sharpSplit X G Y.obj m) := by
  rw [← exchangeSquare_sharpFunctor, ← exchangeSplit_sharpFunctor, ← exchangeSplit_sharpFunctor]
  rfl

/-- **The cell of the half-braiding of a half-braided endofunctor reads as an exchanged square.** -/
theorem reads_sharpBraidingCell (G : LinearModuleEnd k A) (m : M) :
    Reads (cellApp k A
        (braidingCell X.braiding.squares X.braiding.monoidality Y.braiding.app G).hom m)
      (readComp (OppEnd.readLeft k A G (X.braiding.app Y.obj) m) (readTensorBraiding Y X G m))
      (readComp (readTensorBraiding X Y G m) (OppEnd.readRight k A (X.braiding.app Y.obj) G m))
      (invertSquare (E := M) (passedSquare Y (sharpFunctor X) G m)).hom := by
  let E := LinearModuleEnd.monoidal k A
  have hN : Reads (cellApp k A (X.braiding.squares (Y.braiding.app G)).hom m)
      (readComp (OppEnd.readRight k A (Y.braiding.app G) X.obj m) (sharpSplit X G Y.obj m))
      (readComp (sharpSplit X Y.obj G m) (OppEnd.readLeft k A X.obj (Y.braiding.app G) m))
      (passedSquare Y (sharpFunctor X) G m).symm.symm.hom := by
    rw [passedSquare_sharpFunctor]
    exact core_readsCell (Q := M) _ _ (cellIso k A (X.braiding.squares (Y.braiding.app G)) m) _ _
  have h := core_braidPasting (Q := M) (Iso.refl _) (sharpSplit X Y.obj G m) (Iso.refl _)
    (readInvAssoc k A Y.obj G X.obj m) (OppEnd.readLeft k A G (X.braiding.app Y.obj) m)
    (Iso.refl _) (OppEnd.readRight k A (X.braiding.app G) Y.obj m)
    (OppEnd.readLeft k A X.obj (Y.braiding.app G) m) (Iso.refl _)
    (OppEnd.readRight k A (Y.braiding.app G) X.obj m) (readInvAssoc k A X.obj G Y.obj m)
    (Iso.refl _) (sharpSplit X G Y.obj m) (OppEnd.readLeft k A Y.obj (X.braiding.app G) m)
    (Iso.refl _) (OppEnd.readRight k A (X.braiding.app Y.obj) G m)
    (cellIso k A (X.braiding.monoidality Y.obj G) m)
    (cellIso k A (E.assocUnitIso Y.obj G X.obj) m)
    (cellIso k A (X.braiding.squares (Y.braiding.app G)) m)
    (cellIso k A (E.assocCounitIso X.obj G Y.obj) m)
    (cellIso k A (X.braiding.monoidality G Y.obj) m)
    (passedSquare Y (sharpFunctor X) G m).symm
    (reads_sharpSplit X Y.obj G m) (reads_endAssocUnit k A Y.obj G X.obj m) hN
    (reads_endAssocCounit k A X.obj G Y.obj m) (reads_sharpSplit X G Y.obj m)
  rw [readTensorBraiding_eq, readTensorBraiding_eq]
  exact h

/-- **The hexagonator of the endofunctors reads as moving an identity.** -/
theorem reads_endHexagonCell (Z : LinearModuleEnd k A) (m : M) :
    Reads (cellApp k A (hexagonCell X.braiding.app Y.braiding.app Z).hom m)
      (readComp (readInvAssoc k A X.obj Y.obj Z m) (readComp (readTensorBraiding X Y Z m)
        (readInvAssoc k A Z X.obj Y.obj m)))
      (readComp (OppEnd.readRight k A (Y.braiding.app Z) X.obj m)
        (readComp (readInvAssoc k A X.obj Z Y.obj m)
          (OppEnd.readLeft k A Y.obj (X.braiding.app Z) m)))
      (middleUnit (sharpApp Y Z (X.obj.1.obj m)) (Y.obj.1.map (sharpApp X Z m))) :=
  core_hexagonPasting (Q := M) (readInvAssoc k A X.obj Y.obj Z m) (Iso.refl _)
    (OppEnd.readRight k A (Y.braiding.app Z) X.obj m) (readInvAssoc k A X.obj Z Y.obj m)
    (OppEnd.readLeft k A Y.obj (X.braiding.app Z) m) (Iso.refl _)
    (readInvAssoc k A Z X.obj Y.obj m)
    (cellIso k A ((LinearModuleEnd.monoidal k A).assocCounitIso X.obj Y.obj Z) m)
    (cellIso k A ((LinearModuleEnd.monoidal k A).assocUnitIso Z X.obj Y.obj) m)
    (reads_endAssocCounit k A X.obj Y.obj Z m) (reads_endAssocUnit k A Z X.obj Y.obj m)
    (readTensorBraiding_eq X Y Z m)

end FurtherProofs.EmergentFermions

end
