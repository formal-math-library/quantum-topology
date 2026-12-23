/-
The naturality of a composite half-braiding of endofunctors, read at an object.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.FamilySquares
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.FamilyNaturality
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.CompositionMonoidality

/-!
# Naturality of composite half-braidings of endofunctors

At an object a composite of two half-braidings of endofunctors of a module 2-category is the
composite of those of the factors. It is natural in the object and in the endofunctor, and both
kinds of naturality squares are pasted from those of the factors.

* `FurtherProofs.EmergentFermions.squareComm_readEndFamily`: naturality in the object.
* `FurtherProofs.EmergentFermions.reads_endFamilySquares`: naturality in the endofunctor.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

open HigherFusion.ModuleTwoFunctor
open HigherFusion.LinearModuleEnd (cellApp cellIso tensorAssociator)
open FarTopology.Fusion.OppEnd (readLeft readRight)

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- Two readings of a square that differ along two opposite sides. -/
theorem core_squareComm_of_reads {a b a' b' : Q} {U u : a ⟶ a'} {V v : b ⟶ b'} {x y : a ⟶ b}
    {x' y' : a' ⟶ b'} {e : U ≅ u} {d : V ≅ v} {p : x ≅ y} {p' : x' ≅ y'} {η : U ≫ x' ⟶ x ≫ V}
    {n : u ≫ x' ≅ x ≫ v} {n' : u ≫ y' ≅ y ≫ v}
    (h : Reads η (readComp e (Iso.refl _)) (readComp (Iso.refl _) d) n.hom)
    (h' : Reads η (readComp e p') (readComp p d) n'.hom) : SquareComm n n' p.hom p'.hom := by
  unfold Reads at h h'
  unfold SquareComm
  simp only [readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom,
    Bicategory.whiskerLeft_id, Category.comp_id, id_whiskerRight, Category.id_comp] at h h'
  rw [← cancel_epi (e.hom ▷ x'), ← Category.assoc, ← h', ← reassoc_of% h, ← whisker_exchange]

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)

/-- The naturality of an associator of composition reads as an identity square. -/
theorem squareComm_readEndAssoc (F G H : LinearModuleEnd k A) {m m' : M} (u : m ⟶ m') :
    SquareComm (((tensorAssociator k A).assocApp F G H).hom.trans.naturality u)
      (idNat (H.1.map (G.1.map (F.1.map u)))) (readEndAssoc k A F G H m).hom
      (readEndAssoc k A F G H m').hom :=
  SquareComm.refl (B := M) (idNat (H.1.map (G.1.map (F.1.map u))))

/-- The naturality of an inverse associator of composition reads as an identity square. -/
theorem squareComm_readInvAssoc (F G H : LinearModuleEnd k A) {m m' : M} (u : m ⟶ m') :
    SquareComm (((LinearModuleEnd.monoidal k A).assocInvApp F G H).hom.trans.naturality u)
      (idNat (H.1.map (G.1.map (F.1.map u)))) (readInvAssoc k A F G H m).hom
      (readInvAssoc k A F G H m').hom := by
  have h := SquareComm.inv (C := M) (cellIso k A ((tensorAssociator k A).assocUnitIso F G H) m)
    (cellIso k A ((tensorAssociator k A).assocUnitIso F G H) m')
    (((tensorAssociator k A).assocUnitIso F G H).hom.hom.1.as.naturality u)
  exact (SquareComm.leftUnitor_inv (C := M) _).comp h

variable {a b : LinearModuleEnd k A}
  {h : BraidFamily (LinearModuleEnd.monoidal k A).toTensorAssociator a}
  {g : BraidFamily (LinearModuleEnd.monoidal k A).toTensorAssociator b}
  {G G' : LinearModuleEnd k A}

variable (h g G) in
/-- **The naturality of a composite half-braiding** reads as pasted from those of the factors. -/
theorem squareComm_readEndFamily {m m' : M} (u : m ⟶ m') :
    SquareComm ((tensorFamily h g G).hom.trans.naturality u)
      (CategoryTheory.Bicategory.pasteNat ((g G).hom.trans.naturality (a.1.map u))
        (b.1.toPseudofunctor.mapSquare ((h G).hom.trans.naturality u)))
      (readEndFamily k A h g G m).hom (readEndFamily k A h g G m').hom :=
  (core_squareComp (squareComm_readEndAssoc k A a b G u) (core_squareComp
    (squareComm_readRight k A (g G) a u) (core_squareComp (squareComm_readInvAssoc k A a G b u)
      (core_squareComp (squareComm_readLeft k A b (h G) u)
        (squareComm_readEndAssoc k A G a b u))))).comp
    ((SquareComm.leftUnitor_hom (C := M) _).comp (SquareComm.whiskerLeft (C := M) _
      ((SquareComm.leftUnitor_hom (C := M) _).comp (SquareComm.rightUnitor_hom (C := M) _))))

/-- **The squares of a composite half-braiding** read as pasted from those of the factors. -/
theorem reads_endFamilySquares
    (n : FamilySquares (LinearModuleEnd.monoidal k A).toTensorAssociator h)
    (n₂ : FamilySquares (LinearModuleEnd.monoidal k A).toTensorAssociator g) (θ : G ⟶ G') (m : M)
    {Sg : θ.hom.trans.app (b.1.obj (a.1.obj m)) ≫ (g G').hom.trans.app (a.1.obj m) ≅
      (g G).hom.trans.app (a.1.obj m) ≫ b.1.map (θ.hom.trans.app (a.1.obj m))}
    (hg : Reads (cellApp k A (n₂ θ).hom (a.1.obj m))
      (readComp (readRight k A θ b (a.1.obj m)) (Iso.refl _))
      (readComp (Iso.refl _) (readLeft k A b θ (a.1.obj m))) Sg.hom)
    {Sh : θ.hom.trans.app (a.1.obj m) ≫ (h G').hom.trans.app m ≅
      (h G).hom.trans.app m ≫ a.1.map (θ.hom.trans.app m)}
    (hh : Reads (cellApp k A (n θ).hom m) (readComp (readRight k A θ a m) (Iso.refl _))
      (readComp (Iso.refl _) (readLeft k A a θ m)) Sh.hom) :
    Reads (cellApp k A (tensorFamilySquares n n₂ θ).hom m)
      (readComp (readRight k A θ ((tensorAssociator k A).tensorObj a b) m)
        (readEndFamily k A h g G' m))
      (readComp (readEndFamily k A h g G m)
        (readLeft k A ((tensorAssociator k A).tensorObj a b) θ m))
      (CategoryTheory.Bicategory.pasteNat Sg (b.1.toPseudofunctor.mapSquare Sh)).hom := by
  let S := (LinearModuleEnd.monoidal k A).toTensorAssociator
  have hy : Reads _ _ _ _ := core_readsFurther (OppEnd.reads_tensorNat_right k A (n₂ θ) a m) hg
  rw [← idNat_id_eq_refl] at hy
  have hx : Reads _ _ _ _ := core_readsFurther (OppEnd.reads_tensorNat_left k A b (n θ) m)
    (core_mapSquareFurther b.1.toPseudofunctor (n := cellIso k A (n θ) m) hh)
  rw [← idNat_id_eq_refl] at hx
  have h₁ : Reads (cellIso k A (S.assocNat (𝟙 a) (𝟙 b) θ) m).hom _ _
      (ρ_ (θ.hom.trans.app (b.1.obj (a.1.obj m))) ≪≫ (λ_ _).symm).hom :=
    reads_endAssocNat_right k A a b θ m
  have h₃ : Reads (cellIso k A (S.assocInvNat (𝟙 a) θ (𝟙 b)) m).hom _ _
      (ρ_ (b.1.map (θ.hom.trans.app (a.1.obj m))) ≪≫ (λ_ _).symm).hom :=
    reads_endAssocInvNat_middle k A a θ b m
  have h₅ : Reads (cellIso k A (S.assocNat θ (𝟙 a) (𝟙 b)) m).hom _ _
      (ρ_ (b.1.map (a.1.map (θ.hom.trans.app m))) ≪≫ (λ_ _).symm).hom :=
    reads_endAssocNat_left k A θ a b m
  have hmid := h₁.pasteNat (Reads.pasteNat
    (n := cellIso k A (S.tensorNat (idNat (𝟙 a)) (n₂ θ)) m) hy (h₃.pasteNat (Reads.pasteNat
      (n := cellIso k A (S.tensorNat (n θ) (idNat (𝟙 b))) m) hx h₅)))
  have hn := core_conjLegs
    (cellIso k A (S.tensorHomIso (S.tensorIdIso a b) (Iso.refl θ)) m) _
    (cellIso k A (S.tensorHomIso (Iso.refl θ) (S.tensorIdIso a b)) m) _ _ _ hmid
  exact core_readPasteUnits _ _ _ _ _ _ hn

end FurtherProofs.EmergentFermions

end
