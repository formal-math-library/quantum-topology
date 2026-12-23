/-
Joining two actions over the endofunctors: the associativity cells are natural.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.SquareComm
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.JoinPass

/-!
# The associativity cells of joining two actions are natural

The action of a monoidal 2-category on a module `M` is a monoidal homomorphism to the endofunctors
of `M` as a module over the endofunctors of `M`. Read at an object, its associativity cells are the
cells that join three actions; so they form a modification.

* `FurtherProofs.EmergentFermions.reads_joinPass`: the cells, read at an object.
* `FurtherProofs.EmergentFermions.joinPass_natural`: the law.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion HigherFusion.Reduction
open HigherFusion.ModuleTwoFunctor (modification_ext)
open HigherFusion.LinearModuleEnd (cellApp cellIso)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

open TensorComparison

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- A cell between read sides reads as itself. -/
theorem core_reads_joinPass {a b b' c d : Q} {x x' : a ⟶ b} {y : b ⟶ c} {z : c ⟶ d}
    {w w' : a ⟶ b'} {v : b' ⟶ d} (r : x' ≅ x) (s : w' ≅ w) (J : x ≫ y ≫ z ≅ w ≫ v) {i : w ≅ w}
    (hi : i = Iso.refl w) :
    Reads (whiskerRightIso r (y ≫ z) ≪≫ J ≪≫ (readComp (Iso.refl (𝟙 a)) (whiskerRightIso s v) ≪≫
        λ_ (w ≫ v)).symm).hom
      (readComp (r ≪≫ Iso.refl x) (readComp (Iso.refl y) (Iso.refl z)))
      (readComp (Iso.refl (𝟙 a)) (readComp (s ≪≫ i) (Iso.refl v)) ≪≫ λ_ (w ≫ v)) J.hom := by
  subst hi
  simp [Reads, readComp]

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [A.IsLinear k]

/-- The source of an associativity cell, read at an object. -/
def pairSource (a b c : C) (m : M) :=
  readComp (OppEnd.readRight k (evalModule k A) (pairPass k A a b) ((comm k A).obj c) m ≪≫
      Iso.refl _)
    (readComp (Iso.refl (actInvApp A (MC.tensorObj a b) c m))
      (Iso.refl (A.actHom (MC.assocApp a b c) (𝟙 m))))

/-- The target of an associativity cell, read at an object. -/
def pairTarget (a b c : C) (m : M) :=
  readComp (OppEnd.readAssoc k (evalModule k A) ((comm k A).obj a) ((comm k A).obj b)
      ((comm k A).obj c) m)
    (readComp (OppEnd.readLeft k (evalModule k A) ((comm k A).obj a) (pairPass k A b c) m ≪≫
        ((comm k A).obj a).1.toPseudofunctor.map₂Iso (Iso.refl _))
      (Iso.refl (actInvApp A a (MC.tensorObj b c) m))) ≪≫ λ_ _

/-- At an object the associativity cells join three actions. -/
theorem reads_joinPass (a b c : C) (m : M) :
    Reads (cellApp k (evalModule k A) (joinPass k A a b c).hom m) (pairSource k A a b c m)
      (pairTarget k A a b c m) (joinCell A a b c m).hom :=
  core_reads_joinPass (Q := M) _ _ (joinCell A a b c m)
    (Iso.ext (((comm k A).obj a).1.map₂_id _))

variable {x y z x' y' z' : C} (f : x ⟶ x') (g : y ⟶ y') (h : z ⟶ z') (m : M)

/-- The squares at the source of the associativity cells, read at an object. -/
theorem pairSource_squareComm :
    SquareComm
      (pasteNat
        (cellIso k (evalModule k A) ((OppEnd.monoidal k (evalModule k A)).tensorNat
          (tensorComparisonNat (S := MC.toTensorAssociator)
            (S' := (OppEnd.monoidal k (evalModule k A)).toTensorAssociator)
            (pairPassEquivalence k A).hom f g)
          (idNat ((comm k A).map h))) m)
        (pasteNat
          (cellIso k (evalModule k A) (tensorComparisonNat (S := MC.toTensorAssociator)
            (S' := (OppEnd.monoidal k (evalModule k A)).toTensorAssociator)
            (pairPassEquivalence k A).hom (MC.tensorHom f g) h) m)
          (cellIso k (evalModule k A) ((comm k A).mapSquare (MC.assocNat f g h)) m)))
      (pasteNat (sqVPaste (assocInvIdNat A x y (A.actHom h (𝟙 m)))
          (joinNat A f g (A.actObj z' m)))
        (pasteNat (joinNat A (MC.tensorHom f g) h m)
          (A.actNat (MC.assocNat f g h) (idNat (𝟙 m)))))
      (pairSource k A x y z m).hom (pairSource k A x' y' z' m).hom := by
  let E := evalModule k A
  let α := comm k A
  let n := tensorComparisonNat (S := MC.toTensorAssociator)
    (S' := (OppEnd.monoidal k E).toTensorAssociator) (pairPassEquivalence k A).hom f g
  have a₁ := squareComm_of_reads
    (n := cellIso k E ((OppEnd.tensorAssociator k E).tensorNat n (idNat (α.map h))) m)
    (OppEnd.reads_tensorNat_idRight k E n (α.map h) m)
  have a₂ : SquareComm ((pairPass k A x y).hom.trans.naturality ((α.map h).hom.trans.app m))
      (assocInvIdNat A x y (A.actHom h (𝟙 m))) (𝟙 _) (𝟙 _) :=
    SquareComm.refl _
  have a₃ : SquareComm (cellIso k E (α.mapSquare (MC.assocNat f g h)) m)
      (A.actNat (MC.assocNat f g h) (idNat (𝟙 m))) (𝟙 _) (𝟙 _) := by
    rw [← A.free_mapSquare]
    exact SquareComm.refl _
  exact squareComm_readPaste
    (e := OppEnd.readRight k E (pairPass k A x y) (α.obj z) m ≪≫ Iso.refl _)
    (e' := OppEnd.readRight k E (pairPass k A x' y') (α.obj z') m ≪≫ Iso.refl _)
    (a₁.comp (a₂.sqVPaste (SquareComm.refl (joinNat A f g (A.actObj z' m)))))
    (squareComm_readPaste (e := Iso.refl _) (e' := Iso.refl _)
      (SquareComm.refl (joinNat A (MC.tensorHom f g) h m)) (i := Iso.refl _)
      (i' := Iso.refl _) a₃)

/-- The squares at the target of the associativity cells, read at an object. -/
theorem pairTarget_squareComm :
    SquareComm
      (pasteNat
        (cellIso k (evalModule k A) ((OppEnd.monoidal k (evalModule k A)).assocNat
          ((comm k A).map f) ((comm k A).map g) ((comm k A).map h)) m)
        (pasteNat
          (cellIso k (evalModule k A) ((OppEnd.monoidal k (evalModule k A)).tensorNat
            (idNat ((comm k A).map f))
            (tensorComparisonNat (S := MC.toTensorAssociator)
              (S' := (OppEnd.monoidal k (evalModule k A)).toTensorAssociator)
              (pairPassEquivalence k A).hom g h)) m)
          (cellIso k (evalModule k A) (tensorComparisonNat (S := MC.toTensorAssociator)
            (S' := (OppEnd.monoidal k (evalModule k A)).toTensorAssociator)
            (pairPassEquivalence k A).hom f (MC.tensorHom g h)) m)))
      (whiskerRightIso ((α_ _ _ _).symm ≪≫ whiskerRightIso ((A.actBy x).mapComp
            (A.actHom (𝟙 y) (A.actHom h (𝟙 m))) (A.actHom g (𝟙 (A.actObj z' m)))).symm _) _ ≪≫
        pasteNat
          (sqVPaste ((A.actBy x).mapSquare (joinNat A g h m))
            ((actTrans A f).naturality (actInvApp A y' z' m)).symm)
          (joinNat A f (MC.tensorHom g h) m))
      (pairTarget k A x y z m).hom (pairTarget k A x' y' z' m).hom := by
  let E := evalModule k A
  let α := comm k A
  let n := tensorComparisonNat (S := MC.toTensorAssociator)
    (S' := (OppEnd.monoidal k E).toTensorAssociator) (pairPassEquivalence k A).hom g h
  have b₁ := squareComm_of_reads
    (n := cellIso k E ((OppEnd.tensorAssociator k E).tensorNat (idNat (α.map f)) n) m)
    (OppEnd.reads_tensorNat_idLeft k E (α.map f) n m)
  have b₂ : SquareComm
      ((α.map f).hom.trans.naturality ((pairPass k A y' z').hom.trans.app m)).symm
      ((actTrans A f).naturality (actInvApp A y' z' m)).symm
      ((α.obj x).1.map₂ (𝟙 _)) ((α.obj x').1.map₂ (𝟙 _)) :=
    SquareComm.of_legsComm ((α.map f).hom.trans.naturality_naturality (𝟙 (actInvApp A y' z' m)))
  have b₃ := squareComm_readPaste
    (e := OppEnd.readLeft k E (α.obj x) (pairPass k A y z) m ≪≫
      (α.obj x).1.toPseudofunctor.map₂Iso (Iso.refl _))
    (e' := OppEnd.readLeft k E (α.obj x') (pairPass k A y' z') m ≪≫
      (α.obj x').1.toPseudofunctor.map₂Iso (Iso.refl _))
    (b₁.comp (((SquareComm.refl (joinNat A g h m)).map (α.obj x).1.toPseudofunctor).sqVPaste b₂))
    (i := Iso.refl _) (i' := Iso.refl _) (SquareComm.refl (joinNat A f (MC.tensorHom g h) m))
  let φ := OppEnd.assocRebracket k E (α.map f) (α.map g) (α.map h) m
  have ea : cellIso k E
      ((OppEnd.tensorAssociator k E).assocNat (α.map f) (α.map g) (α.map h)) m =
      ρ_ _ ≪≫ φ ≪≫ (λ_ _).symm :=
    Iso.ext (OppEnd.cellApp_assocNat_eq k E (α.map f) (α.map g) (α.map h) m)
  exact (squareComm_readPaste (e := OppEnd.readAssoc k E (α.obj x) (α.obj y) (α.obj z) m)
    (e' := OppEnd.readAssoc k E (α.obj x') (α.obj y') (α.obj z') m)
    (ea.symm ▸ SquareComm.refl (ρ_ _ ≪≫ φ ≪≫ (λ_ _).symm)) b₃).comp (squareComm_dropFirst φ _)

/-- **The associativity cells of joining two actions are natural.** -/
theorem joinPass_natural : AssocCellNatural (pairPassEquivalence k A).hom (joinPass k A) := by
  intro x y z x' y' z' f g h
  refine InducedBicategory.hom₂_ext (modification_ext fun m => ?_)
  exact squareComm_conj (pairSource_squareComm k A f g h m) (pairTarget_squareComm k A f g h m)
    (reads_joinPass k A x y z m) (reads_joinPass k A x' y' z' m)
    (joinCell_squareComm_split A f g h m)

end FurtherProofs.EmergentFermions

end
