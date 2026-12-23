/-
The monoidality cell of a composite half-braiding of endofunctors, read at an object.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.TensorMonoidality
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.CompositionPentagon
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ExchangeComparison

/-!
# Monoidality of composite half-braidings of endofunctors

Two half-braidings of endofunctors of a module 2-category compose: an endofunctor first passes the
right factor and then the left one. At an object the monoidality cell of the composite at `G ⊗ H` is
the composite of those of the factors, with the passing of the right factor at `H` interchanged with
that of the left factor at `G`.

* `FurtherProofs.EmergentFermions.readEndFamily`: the composite half-braiding at an object.
* `FurtherProofs.EmergentFermions.readEndMonoidal`: the composite at `G ⊗ H`.
* `FurtherProofs.EmergentFermions.reads_endTensorMonoidality`: the monoidality cell.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

open HigherFusion.ModuleTwoFunctor
open HigherFusion.LinearModuleEnd (cellApp cellIso tensorAssociator)
open FarTopology.Fusion.OppEnd (readLeft readRight cohIso cohIso_inv cohThreeTwo
  reads_leftComp_via reads_rightComp_via reads_tensorLeftIso3 reads_tensorRightIso3
  core_isTriv_congr)

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- A composition constraint cancels against its inverse. -/
theorem core_cancelConstraint {a b c : Q} {E : a ⟶ c} {f : a ⟶ b} {g : b ⟶ c} (ν : E ≅ f ≫ g) :
    ν.inv ≫ (𝟙 E ⊗≫ ν.hom ⊗≫ 𝟙 (𝟙 a ≫ f ≫ 𝟙 b ≫ g ≫ 𝟙 c)) =
      𝟙 (f ≫ g) ⊗≫ 𝟙 (𝟙 a ≫ f ≫ 𝟙 b ≫ g ≫ 𝟙 c) := by
  calc
    _ = (ν.inv ≫ ν.hom) ⊗≫ 𝟙 (𝟙 a ≫ f ≫ 𝟙 b ≫ g ≫ 𝟙 c) := by bicategory
    _ = _ := by rw [Iso.inv_hom_id]

/-- The inverse reading of a composite with identities is coherence past an isomorphism. -/
theorem core_readDrop_past {a b c : Q} {E : a ⟶ c} {f : a ⟶ b} {g : b ⟶ c} (ν : E ≅ f ≫ g) :
    ν.hom ≫ (readDrop f g).inv ≫ 𝟙 _ =
      𝟙 E ⊗≫ ν.hom ⊗≫ 𝟙 (𝟙 a ≫ f ≫ 𝟙 b ≫ g ≫ 𝟙 c) := by
  rw [core_readDrop_inv]
  bicategory

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)
  {a b : LinearModuleEnd k A}
  (h : BraidFamily (LinearModuleEnd.monoidal k A).toTensorAssociator a)
  (g : BraidFamily (LinearModuleEnd.monoidal k A).toTensorAssociator b)
  (G H : LinearModuleEnd k A) (m : M)

/-- A composite half-braiding at an object: first the right factor passes and then the left one. -/
def readEndFamily : (tensorFamily h g G).hom.trans.app m ≅
    (g G).hom.trans.app (a.1.obj m) ≫ b.1.map ((h G).hom.trans.app m) :=
  readComp (readEndAssoc k A a b G m) (readComp (readRight k A (g G) a m)
    (readComp (readInvAssoc k A a G b m) (readComp (readLeft k A b (h G) m)
      (readEndAssoc k A G a b m)))) ≪≫ readDrop _ _

/-- The interchange of the passing at `H` of the right factor with that at `G` of the left
factor. -/
def readEndMiddle :
    (g H).hom.trans.app (G.1.obj (a.1.obj m)) ≫ b.1.map (H.1.map ((h G).hom.trans.app m)) ≅
      H.1.map (b.1.map ((h G).hom.trans.app m)) ≫ (g H).hom.trans.app (a.1.obj (G.1.obj m)) :=
  ((g H).hom.trans.naturality ((h G).hom.trans.app m)).symm

/-- The interchange past a pentagonator reads as a naturality square. -/
theorem reads_endInterchangePast :
    Reads (cellApp k A
        (interchangePast (LinearModuleEnd.monoidal k A).pentagonator h g G H).hom m)
      (readComp (readLeft k A H ((tensorAssociator k A).tensorHom (h G) (𝟙 b)) m ≪≫
          H.1.toPseudofunctor.map₂Iso (readLeft k A b (h G) m))
        (readComp (readLeft k A H ((tensorAssociator k A).assocApp G a b) m ≪≫ H.1.mapId _)
          (readComp (readEndAssoc k A G ((tensorAssociator k A).tensorObj a b) H m)
            (readComp (readRight k A ((tensorAssociator k A).assocApp a b H) G m ≪≫
                readEndAssoc k A a b H (G.1.obj m))
              (readRight k A ((tensorAssociator k A).tensorHom (𝟙 a) (g H)) G m ≪≫
                readRight k A (g H) a (G.1.obj m))))))
      (readComp (readEndAssoc k A ((tensorAssociator k A).tensorObj a G) b H m)
        (readComp (readRight k A (g H) ((tensorAssociator k A).tensorObj a G) m)
          (readComp (readLeft k A ((tensorAssociator k A).tensorObj H b) (h G) m)
            (readEndAssoc k A G a ((tensorAssociator k A).tensorObj H b) m))))
      (interchangeCell (readEndMiddle k A h g G H m)) := by
  exact core_interchangePast (Q := M)
    (q₀ := readLeft k A ((tensorAssociator k A).tensorObj b H) (h G) m)
    (p₀ := readRight k A (g H) ((tensorAssociator k A).tensorObj G a) m)
    (b₁ := readEndAssoc k A ((tensorAssociator k A).tensorObj G a) b H m)
    (b₂ := readEndAssoc k A G a ((tensorAssociator k A).tensorObj b H) m)
    (readEndMiddle k A h g G H m)
    (cellIso k A ((LinearModuleEnd.monoidal k A).pentagonator.app G a b H) m)
    (cellIso k A ((tensorAssociator k A).assocNat (h G) (𝟙 b) (𝟙 H) ≪≫ whiskerLeftIso _
      ((tensorAssociator k A).tensorHomIso (Iso.refl (h G))
        ((tensorAssociator k A).tensorIdIso b H))) m)
    (cellIso k A (((tensorAssociator k A).assocNat (𝟙 G) (𝟙 a) (g H)).symm ≪≫
      whiskerRightIso ((tensorAssociator k A).tensorHomIso ((tensorAssociator k A).tensorIdIso G a)
        (Iso.refl (g H))) _) m)
    (cellIso k A ((tensorAssociator k A).tensorInterchange (h G) (g H)) m)
    (reads_endPentagonator G a b H m)
    (core_natStep (Q := M)
      (T := cellIso k A ((tensorAssociator k A).tensorHomIso (Iso.refl (h G))
        ((tensorAssociator k A).tensorIdIso b H)) m)
      (N := cellIso k A ((tensorAssociator k A).assocNat (h G) (𝟙 b) (𝟙 H)) m)
      (reads_endAssocNat_left k A (h G) b H m))
    (core_natChange (Q := M)
      (T := cellIso k A ((tensorAssociator k A).tensorHomIso
        ((tensorAssociator k A).tensorIdIso G a) (Iso.refl (g H))) m)
      (N := cellIso k A ((tensorAssociator k A).assocNat (𝟙 G) (𝟙 a) (g H)) m)
      (reads_endAssocNat_right k A G a (g H) m))
    (reads_interchange (h G) (g H) m)

/-- The two passings of the right factor brought together read as coherence. -/
theorem reads_endGatherRight :
    Reads (cellApp k A
        (gatherRight (LinearModuleEnd.monoidal k A).pentagonator (a := a) g G H).hom m)
      (readComp (readLeft k A H ((tensorAssociator k A).tensorHom (𝟙 a) (g G)) m ≪≫
          H.1.toPseudofunctor.map₂Iso (readRight k A (g G) a m))
        (readComp (readLeft k A H ((tensorAssociator k A).assocInvApp a G b) m ≪≫
            H.1.map₂Iso (readInvAssoc k A a G b m) ≪≫ H.1.mapId _)
          (readComp (readEndAssoc k A ((tensorAssociator k A).tensorObj a G) b H m)
            (readRight k A (g H) ((tensorAssociator k A).tensorObj a G) m))))
      (readComp (readEndAssoc k A a ((tensorAssociator k A).tensorObj b G) H m)
        (readComp (readRight k A ((tensorAssociator k A).tensorHom (g G) (𝟙 H)) a m ≪≫
            readLeft k A H (g G) (a.1.obj m))
          (readComp (readRight k A ((tensorAssociator k A).assocApp G b H) a m ≪≫
              readEndAssoc k A G b H (a.1.obj m))
            (readComp (readRight k A ((tensorAssociator k A).tensorHom (𝟙 G) (g H)) a m ≪≫
                readRight k A (g H) G (a.1.obj m))
              (readInvAssoc k A a G ((tensorAssociator k A).tensorObj H b) m)))))
      (gatherCell (H.1.map ((g G).hom.trans.app (a.1.obj m)))
        ((g H).hom.trans.app (G.1.obj (a.1.obj m)))) := by
  exact core_gatherRight (Q := M)
    (a₁ := readEndAssoc k A a ((tensorAssociator k A).tensorObj G b) H m)
    (bi := readInvAssoc k A a G ((tensorAssociator k A).tensorObj b H) m)
    (cellIso k A (pentagonLeftIso (LinearModuleEnd.monoidal k A).pentagonator a G b H) m)
    (cellIso k A (whiskerLeftIso _ ((tensorAssociator k A).tensorHomIso
        ((tensorAssociator k A).tensorIdIso a G).symm (Iso.refl (g H))) ≪≫
      ((tensorAssociator k A).assocInvNat (𝟙 a) (𝟙 G) (g H)).symm) m)
    (cellIso k A ((tensorAssociator k A).assocNat (𝟙 a) (g G) (𝟙 H)) m)
    ((Reads.inv (η := (cellIso k A
        (pentagonLeftIso (LinearModuleEnd.monoidal k A).pentagonator a G b H) m).symm)
      (η' := cohIso (Q := M) (H.1.obj (b.1.obj (G.1.obj (a.1.obj m)))))
      (reads_endPentagonLeft k A a G b H m)).of_eq rfl (cohIso_inv (Q := M) _))
    (core_natChangeRight (Q := M)
      (T := cellIso k A ((tensorAssociator k A).tensorHomIso
        ((tensorAssociator k A).tensorIdIso a G) (Iso.refl (g H))) m)
      (T₀ := cellIso k A ((tensorAssociator k A).tensorHomIso
        ((tensorAssociator k A).tensorIdIso a G).symm (Iso.refl (g H))) m) rfl
      (N := cellIso k A ((tensorAssociator k A).assocInvNat (𝟙 a) (𝟙 G) (g H)) m)
      (reads_endAssocInvNat_right k A a G (g H) m))
    (reads_endAssocNat_middle k A a (g G) H m)

/-- The two passings of the left factor brought together read as coherence. -/
theorem reads_endGatherLeft :
    Reads (cellApp k A
        (gatherLeft (LinearModuleEnd.monoidal k A).pentagonator (b := b) h G H).hom m)
      (readComp (readLeft k A ((tensorAssociator k A).tensorObj H b) (h G) m)
        (readComp (readEndAssoc k A G a ((tensorAssociator k A).tensorObj H b) m)
          (readComp (readRight k A ((tensorAssociator k A).assocInvApp a H b) G m ≪≫
              readInvAssoc k A a H b (G.1.obj m))
            (readRight k A ((tensorAssociator k A).tensorHom (h H) (𝟙 b)) G m ≪≫
              readLeft k A b (h H) (G.1.obj m)))))
      (readComp (readInvAssoc k A ((tensorAssociator k A).tensorObj a G) H b m)
        (readComp (readLeft k A b ((tensorAssociator k A).tensorHom (h G) (𝟙 H)) m ≪≫
            b.1.toPseudofunctor.map₂Iso (readLeft k A H (h G) m))
          (readComp (readLeft k A b ((tensorAssociator k A).assocApp G a H) m ≪≫ b.1.mapId _)
            (readComp (readLeft k A b ((tensorAssociator k A).tensorHom (𝟙 G) (h H)) m ≪≫
                b.1.toPseudofunctor.map₂Iso (readRight k A (h H) G m))
              (readEndAssoc k A G ((tensorAssociator k A).tensorObj H a) b m)))))
      (gatherCell (b.1.map (H.1.map ((h G).hom.trans.app m)))
        (b.1.map ((h H).hom.trans.app (G.1.obj m)))) := by
  exact core_gatherLeft (Q := M)
    (bi := readInvAssoc k A ((tensorAssociator k A).tensorObj G a) H b m)
    (d := readEndAssoc k A G ((tensorAssociator k A).tensorObj a H) b m)
    (cellIso k A (pentagonRightIso (LinearModuleEnd.monoidal k A).pentagonator G a H b) m)
    (cellIso k A ((tensorAssociator k A).assocNat (𝟙 G) (h H) (𝟙 b)).symm m)
    (cellIso k A (whiskerRightIso ((tensorAssociator k A).tensorHomIso (Iso.refl (h G))
        ((tensorAssociator k A).tensorIdIso H b).symm) _ ≪≫
      (tensorAssociator k A).assocInvNat (h G) (𝟙 H) (𝟙 b)) m)
    (reads_endPentagonRight k A G a H b m)
    ((Reads.inv (η := cellIso k A ((tensorAssociator k A).assocNat (𝟙 G) (h H) (𝟙 b)) m)
      (η' := ρ_ (b.1.map ((h H).hom.trans.app (G.1.obj m))) ≪≫ (λ_ _).symm)
      (reads_endAssocNat_middle k A G (h H) b m)))
    (core_natStepLeft (Q := M)
      (T := cellIso k A ((tensorAssociator k A).tensorHomIso (Iso.refl (h G))
        ((tensorAssociator k A).tensorIdIso H b)) m)
      (T₀ := cellIso k A ((tensorAssociator k A).tensorHomIso (Iso.refl (h G))
        ((tensorAssociator k A).tensorIdIso H b).symm) m) rfl
      (N := cellIso k A ((tensorAssociator k A).assocInvNat (h G) (𝟙 H) (𝟙 b)) m)
      (reads_endAssocInvNat_left k A (h G) H b m))

/-- The associators between the two passings read as coherence. -/
theorem reads_endMiddleAssociators :
    Reads (cellApp k A
        (middleAssociators (LinearModuleEnd.monoidal k A).pentagonator (a := a) (b := b) G H).hom m)
      (readComp (readRight k A ((tensorAssociator k A).assocApp G H b) a m ≪≫
          readEndAssoc k A G H b (a.1.obj m))
        (readComp (readInvAssoc k A a G ((tensorAssociator k A).tensorObj H b) m)
          (readInvAssoc k A ((tensorAssociator k A).tensorObj a G) H b m)))
      (readComp (readInvAssoc k A a ((tensorAssociator k A).tensorObj G H) b m)
        (readLeft k A b ((tensorAssociator k A).assocInvApp a G H) m ≪≫
          b.1.map₂Iso (readInvAssoc k A a G H m) ≪≫ b.1.mapId _))
      (cohThreeTwo (Q := M) (b.1.obj (H.1.obj (G.1.obj (a.1.obj m))))) := by
  exact core_middleAssociators (Q := M)
    (a₀ := readEndAssoc k A a ((tensorAssociator k A).tensorObj G H) b m)
    (a₃ := readEndAssoc k A ((tensorAssociator k A).tensorObj a G) H b m)
    (cellIso k A ((tensorAssociator k A).assocCounitIso a
      ((tensorAssociator k A).tensorObj G H) b).symm m)
    (cellIso k A (pentagonLeftIso (LinearModuleEnd.monoidal k A).pentagonator a G H b).symm m)
    (cellIso k A ((tensorAssociator k A).assocUnitIso
      ((tensorAssociator k A).tensorObj a G) H b).symm m)
    (Reads.inv (η := cellIso k A ((tensorAssociator k A).assocCounitIso a
        ((tensorAssociator k A).tensorObj G H) b) m)
      (reads_endAssocCounit k A a ((tensorAssociator k A).tensorObj G H) b m))
    (reads_endPentagonLeft k A a G H b m)
    (Reads.inv (η := cellIso k A ((tensorAssociator k A).assocUnitIso
        ((tensorAssociator k A).tensorObj a G) H b) m)
      (η' := (λ_ (𝟙 (b.1.obj (H.1.obj (G.1.obj (a.1.obj m)))))).symm)
      (reads_endAssocUnit k A ((tensorAssociator k A).tensorObj a G) H b m))

/-- The constraint of a composite tensored on the right reads along further readings. -/
theorem reads_endRightComp {F F' F'' : LinearModuleEnd k A} (f : F ⟶ F') (f' : F' ⟶ F'')
    (H : LinearModuleEnd k A) (m : M) {u : F.1.obj m ⟶ F'.1.obj m} {v : F'.1.obj m ⟶ F''.1.obj m}
    (e : f.hom.trans.app m ≅ u) (e' : f'.hom.trans.app m ≅ v) :
    Reads (cellApp k A
        (rightComp (S := (LinearModuleEnd.monoidal k A).toTensorAssociator) f f' H).hom m)
      (readLeft k A H (f ≫ f') m ≪≫ H.1.map₂Iso (readComp e e'))
      (readComp (readLeft k A H f m ≪≫ H.1.map₂Iso e) (readLeft k A H f' m ≪≫ H.1.map₂Iso e'))
      (H.1.mapComp u v).hom :=
  (reads_leftComp_via k A H f f' m e e').of_eq
    (congrArg (fun e : _ ≅ _ ↦ cellApp k A e.hom m) (tensorRightBy_mapComp H f f')) rfl

/-- The constraint of a composite tensored on the left reads along further readings. -/
theorem reads_endLeftComp {F F' F'' : LinearModuleEnd k A} (H : LinearModuleEnd k A) (f : F ⟶ F')
    (f' : F' ⟶ F'') (m : M) {u : F.1.obj (H.1.obj m) ⟶ F'.1.obj (H.1.obj m)}
    {v : F'.1.obj (H.1.obj m) ⟶ F''.1.obj (H.1.obj m)} (e : f.hom.trans.app (H.1.obj m) ≅ u)
    (e' : f'.hom.trans.app (H.1.obj m) ≅ v) :
    Reads (cellApp k A
        (leftComp (S := (LinearModuleEnd.monoidal k A).toTensorAssociator) H f f').hom m)
      (readRight k A (f ≫ f') H m ≪≫ readComp e e')
      (readComp (readRight k A f H m ≪≫ e) (readRight k A f' H m ≪≫ e')) (𝟙 (u ≫ v)) :=
  (reads_rightComp_via k A f f' H m e e').of_eq
    (congrArg (fun e : _ ≅ _ ↦ cellApp k A e.hom m) (tensorLeftBy_mapComp H f f')) rfl

variable {k A h g G H m}

/-- The monoidality cell of the right factor, tensored on the left, reads as unitors. -/
theorem reads_endTensorLeft
    (Rg : MonoidalityCell (LinearModuleEnd.monoidal k A).toTensorAssociator g G H)
    (rg : (g ((tensorAssociator k A).tensorObj G H)).hom.trans.app (a.1.obj m) ≅
      H.1.map ((g G).hom.trans.app (a.1.obj m)) ≫ (g H).hom.trans.app (G.1.obj (a.1.obj m)))
    (hg : Reads (cellApp k A Rg.hom (a.1.obj m))
      (readComp (readEndAssoc k A b G H (a.1.obj m))
        (readComp rg (readEndAssoc k A G H b (a.1.obj m))))
      (readComp (readLeft k A H (g G) (a.1.obj m))
        (readComp (readEndAssoc k A G b H (a.1.obj m)) (readRight k A (g H) G (a.1.obj m))))
      (passTensorCell (H.1.map ((g G).hom.trans.app (a.1.obj m)))
        ((g H).hom.trans.app (G.1.obj (a.1.obj m))))) :
    Reads (cellApp k A ((tensorAssociator k A).tensorLeftIso3 a Rg.symm).hom m)
      (readComp (readRight k A ((tensorAssociator k A).tensorHom (g G) (𝟙 H)) a m ≪≫
            readLeft k A H (g G) (a.1.obj m))
        (readComp (readRight k A ((tensorAssociator k A).assocApp G b H) a m ≪≫
              readEndAssoc k A G b H (a.1.obj m))
          (readRight k A ((tensorAssociator k A).tensorHom (𝟙 G) (g H)) a m ≪≫
                readRight k A (g H) G (a.1.obj m))))
      (readComp (readRight k A ((tensorAssociator k A).assocApp b G H) a m ≪≫
          readEndAssoc k A b G H (a.1.obj m))
        (readComp (readRight k A (g ((tensorAssociator k A).tensorObj G H)) a m ≪≫ rg)
          (readRight k A ((tensorAssociator k A).assocApp G H b) a m ≪≫
            readEndAssoc k A G H b (a.1.obj m))))
      (passTensorCellIso (H.1.map ((g G).hom.trans.app (a.1.obj m)))
        ((g H).hom.trans.app (G.1.obj (a.1.obj m)))).inv := by
  exact Reads.transComp₃ (Q := M) (reads_tensorRightIso3 k A Rg.symm a m)
    (Reads.inv (η := cellIso k A Rg (a.1.obj m))
      (η' := passTensorCellIso (Q := M) (H.1.map ((g G).hom.trans.app (a.1.obj m)))
        ((g H).hom.trans.app (G.1.obj (a.1.obj m)))) hg)

/-- The monoidality cell of the left factor, tensored on the right, reads as unitors. -/
theorem reads_endTensorRight
    (Rh : MonoidalityCell (LinearModuleEnd.monoidal k A).toTensorAssociator h G H)
    (rh : (h ((tensorAssociator k A).tensorObj G H)).hom.trans.app m ≅
      H.1.map ((h G).hom.trans.app m) ≫ (h H).hom.trans.app (G.1.obj m))
    (hh : Reads (cellApp k A Rh.hom m)
      (readComp (readEndAssoc k A a G H m) (readComp rh (readEndAssoc k A G H a m)))
      (readComp (readLeft k A H (h G) m)
        (readComp (readEndAssoc k A G a H m) (readRight k A (h H) G m)))
      (passTensorCell (H.1.map ((h G).hom.trans.app m)) ((h H).hom.trans.app (G.1.obj m)))) :
    Reads (cellApp k A ((tensorAssociator k A).tensorRightIso3 Rh.symm b).hom m)
      (readComp (readLeft k A b ((tensorAssociator k A).tensorHom (h G) (𝟙 H)) m ≪≫
            b.1.toPseudofunctor.map₂Iso (readLeft k A H (h G) m))
        (readComp (readLeft k A b ((tensorAssociator k A).assocApp G a H) m ≪≫ b.1.mapId _)
          (readLeft k A b ((tensorAssociator k A).tensorHom (𝟙 G) (h H)) m ≪≫
            b.1.toPseudofunctor.map₂Iso (readRight k A (h H) G m))))
      (readComp (readLeft k A b ((tensorAssociator k A).assocApp a G H) m ≪≫ b.1.mapId _)
        (readComp (readLeft k A b (h ((tensorAssociator k A).tensorObj G H)) m ≪≫
            (b.1.toPseudofunctor.map₂Iso rh ≪≫ b.1.mapComp _ _))
          (readLeft k A b ((tensorAssociator k A).assocApp G H a) m ≪≫ b.1.mapId _)))
      (passTensorCellIso (b.1.map (H.1.map ((h G).hom.trans.app m)))
        (b.1.map ((h H).hom.trans.app (G.1.obj m)))).inv := by
  have h₀ := core_imageThree (Q := M) (P := M) b.1.toPseudofunctor
    (Reads.inv (η := cellIso k A Rh m)
      (η' := passTensorCellIso (Q := M) (H.1.map ((h G).hom.trans.app m))
        ((h H).hom.trans.app (G.1.obj m))) hh)
  have h₁ := Reads.transComp₃ (Q := M) (reads_tensorLeftIso3 k A b Rh.symm m) h₀
  refine core_reads_congr (Q := M) h₁
    (congrArg₂ readComp rfl (congrArg₂ readComp ?_ rfl))
    (congrArg₂ readComp ?_ (congrArg₂ readComp rfl ?_)) <;>
  exact core_refl_map₂' (Q := M) (P := M) b.1.toPseudofunctor _ _ rfl

variable (k A h g G H m)

/-- The composite half-braiding at `G ⊗ H` read as the composite of those at `G` and at `H`, along
readings of the families of the factors. -/
def readEndMonoidal
    (rh : (h ((tensorAssociator k A).tensorObj G H)).hom.trans.app m ≅
      H.1.map ((h G).hom.trans.app m) ≫ (h H).hom.trans.app (G.1.obj m))
    (rg : (g ((tensorAssociator k A).tensorObj G H)).hom.trans.app (a.1.obj m) ≅
      H.1.map ((g G).hom.trans.app (a.1.obj m)) ≫ (g H).hom.trans.app (G.1.obj (a.1.obj m))) :
    (tensorFamily h g ((tensorAssociator k A).tensorObj G H)).hom.trans.app m ≅
      (H.1.map ((g G).hom.trans.app (a.1.obj m)) ≫ H.1.map (b.1.map ((h G).hom.trans.app m))) ≫
        (g H).hom.trans.app (a.1.obj (G.1.obj m)) ≫ b.1.map ((h H).hom.trans.app (G.1.obj m)) :=
  readEndFamily k A h g ((tensorAssociator k A).tensorObj G H) m ≪≫
    readComp rg (b.1.toPseudofunctor.map₂Iso rh ≪≫ b.1.mapComp _ _) ≪≫
      mergeIso (readEndMiddle k A h g G H m) (Iso.refl _)

set_option maxHeartbeats 1000000 in
/-- **The monoidality cell of a composite half-braiding reads as unitors.** -/
theorem reads_endTensorMonoidality
    (Rh : ∀ G H, MonoidalityCell (LinearModuleEnd.monoidal k A).toTensorAssociator h G H)
    (Rg : ∀ G H, MonoidalityCell (LinearModuleEnd.monoidal k A).toTensorAssociator g G H)
    (rh : (h ((tensorAssociator k A).tensorObj G H)).hom.trans.app m ≅
      H.1.map ((h G).hom.trans.app m) ≫ (h H).hom.trans.app (G.1.obj m))
    (rg : (g ((tensorAssociator k A).tensorObj G H)).hom.trans.app (a.1.obj m) ≅
      H.1.map ((g G).hom.trans.app (a.1.obj m)) ≫ (g H).hom.trans.app (G.1.obj (a.1.obj m)))
    (hh : Reads (cellApp k A (Rh G H).hom m)
      (readComp (readEndAssoc k A a G H m) (readComp rh (readEndAssoc k A G H a m)))
      (readComp (readLeft k A H (h G) m)
        (readComp (readEndAssoc k A G a H m) (readRight k A (h H) G m)))
      (passTensorCell (H.1.map ((h G).hom.trans.app m)) ((h H).hom.trans.app (G.1.obj m))))
    (hg : Reads (cellApp k A (Rg G H).hom (a.1.obj m))
      (readComp (readEndAssoc k A b G H (a.1.obj m))
        (readComp rg (readEndAssoc k A G H b (a.1.obj m))))
      (readComp (readLeft k A H (g G) (a.1.obj m))
        (readComp (readEndAssoc k A G b H (a.1.obj m)) (readRight k A (g H) G (a.1.obj m))))
      (passTensorCell (H.1.map ((g G).hom.trans.app (a.1.obj m)))
        ((g H).hom.trans.app (G.1.obj (a.1.obj m))))) :
    Reads (cellApp k A
        (tensorMonoidality (LinearModuleEnd.monoidal k A).pentagonator Rh Rg G H).hom m)
      (readComp (readEndAssoc k A ((tensorAssociator k A).tensorObj a b) G H m)
        (readComp (readEndMonoidal k A h g G H m rh rg)
          (readEndAssoc k A G H ((tensorAssociator k A).tensorObj a b) m)))
      (readComp (readLeft k A H (tensorFamily h g G) m ≪≫
            H.1.toPseudofunctor.map₂Iso (readEndFamily k A h g G m) ≪≫ H.1.mapComp _ _)
        (readComp (readEndAssoc k A G ((tensorAssociator k A).tensorObj a b) H m)
          (readRight k A (tensorFamily h g H) G m ≪≫ readEndFamily k A h g H (G.1.obj m))))
      (passTensorCell
        (H.1.map ((g G).hom.trans.app (a.1.obj m)) ≫ H.1.map (b.1.map ((h G).hom.trans.app m)))
        ((g H).hom.trans.app (a.1.obj (G.1.obj m)) ≫
          b.1.map ((h H).hom.trans.app (G.1.obj m)))) := by
  let S := (LinearModuleEnd.monoidal k A).toTensorAssociator
  let am := a.1.obj m
  let gm := G.1.obj m
  let f₁ := readEndAssoc k A a b G m
  let f₂ := readRight k A (g G) a m
  let f₃ := readInvAssoc k A a G b m
  let f₄ := readLeft k A b (h G) m
  let f₅ := readEndAssoc k A G a b m
  have hL₀ := (reads_endRightComp k A (S.assocApp a b G)
      (S.tensorHom (𝟙 a) (g G) ≫ S.assocInvApp a G b ≫ S.tensorHom (h G) (𝟙 b) ≫
        S.assocApp G a b) H m f₁ (readComp f₂ (readComp f₃ (readComp f₄ f₅)))).comp
    (Reads.whiskerLeft ((reads_endRightComp k A (S.tensorHom (𝟙 a) (g G))
        (S.assocInvApp a G b ≫ S.tensorHom (h G) (𝟙 b) ≫ S.assocApp G a b) H m f₂
        (readComp f₃ (readComp f₄ f₅))).comp
      (Reads.whiskerLeft ((reads_endRightComp k A (S.assocInvApp a G b)
          (S.tensorHom (h G) (𝟙 b) ≫ S.assocApp G a b) H m f₃ (readComp f₄ f₅)).comp
        (Reads.whiskerLeft (reads_endRightComp k A (S.tensorHom (h G) (𝟙 b))
          (S.assocApp G a b) H m f₄ f₅))))))
  have hL₁ := core_imageFactors (Q := M) (P := M) H.1.toPseudofunctor hL₀
  have hL := core_reads_congr (Q := M) hL₁ rfl
    (congrArg₂ readComp
      (show (readLeft k A H (S.assocApp a b G) m ≪≫ H.1.map₂Iso f₁) ≪≫ H.1.mapId _ =
          readLeft k A H (S.assocApp a b G) m ≪≫ H.1.mapId _ from
        core_refl_map₂ (Q := M) (P := M) H.1.toPseudofunctor _ _ rfl)
      (congrArg₂ readComp rfl (congrArg₂ readComp (Iso.trans_assoc _ _ _)
        (congrArg₂ readComp rfl
          (show (readLeft k A H (S.assocApp G a b) m ≪≫ H.1.map₂Iso f₅) ≪≫ H.1.mapId _ =
              readLeft k A H (S.assocApp G a b) m ≪≫ H.1.mapId _ from
            core_refl_map₂ (Q := M) (P := M) H.1.toPseudofunctor _ _ rfl)))))
  have hF := (core_reads_congr (Q := M) (core_reads_pre (Q := M) hL (H.1.mapComp _ _))
    (Iso.trans_assoc _ _ _) rfl).of_eq rfl (core_cancelConstraint (Q := M) (H.1.mapComp _ _))
  let g₁ := readEndAssoc k A a b H gm
  let g₂ := readRight k A (g H) a gm
  let g₃ := readInvAssoc k A a H b gm
  let g₄ := readLeft k A b (h H) gm
  let g₅ := readEndAssoc k A H a b gm
  have hR₀ := (reads_endLeftComp k A G (S.assocApp a b H)
      (S.tensorHom (𝟙 a) (g H) ≫ S.assocInvApp a H b ≫ S.tensorHom (h H) (𝟙 b) ≫
        S.assocApp H a b) m g₁ (readComp g₂ (readComp g₃ (readComp g₄ g₅)))).comp
    (Reads.whiskerLeft ((reads_endLeftComp k A G (S.tensorHom (𝟙 a) (g H))
        (S.assocInvApp a H b ≫ S.tensorHom (h H) (𝟙 b) ≫ S.assocApp H a b) m g₂
        (readComp g₃ (readComp g₄ g₅))).comp
      (Reads.whiskerLeft ((reads_endLeftComp k A G (S.assocInvApp a H b)
          (S.tensorHom (h H) (𝟙 b) ≫ S.assocApp H a b) m g₃ (readComp g₄ g₅)).comp
        (Reads.whiskerLeft (reads_endLeftComp k A G (S.tensorHom (h H) (𝟙 b))
          (S.assocApp H a b) m g₄ g₅))))))
  have hR₁ := core_reads_pre (Q := M) (hR₀.of_eq rfl (core_idChain (Q := M)))
    (readDrop ((g H).hom.trans.app (a.1.obj gm)) (b.1.map ((h H).hom.trans.app gm)))
  have hR := (core_reads_congr (Q := M) hR₁ (Iso.trans_assoc _ _ _) rfl).of_eq rfl
    ((Category.id_comp _).symm.trans (core_readDrop_past (Q := M) (Iso.refl _)))
  have hw : Reads (cellApp k A ((tensorAssociator k A).whiskerTensorRight
      ((tensorAssociator k A).assocCounitIso a G H).symm b).symm.hom m)
      (readComp (readLeft k A b ((tensorAssociator k A).assocInvApp a G H) m ≪≫
          b.1.map₂Iso (readInvAssoc k A a G H m) ≪≫ b.1.mapId _)
        (readLeft k A b ((tensorAssociator k A).assocApp a G H) m ≪≫ b.1.mapId _))
      (Iso.refl (𝟙 _)) (λ_ (𝟙 (b.1.obj (H.1.obj (G.1.obj (a.1.obj m)))))).hom :=
    core_reads_cancel (Q := M)
      (η := cellIso k A ((tensorAssociator k A).whiskerTensorRight
        ((tensorAssociator k A).assocCounitIso a G H).symm b) m)
      (core_isTriv_congr (Q := M) (isTriv_endWhiskerRight k A a G H b m) rfl
        (congrArg₂ trivComp (readLeft_invAssoc_eq k A a G H b m).symm
          (readLeft_endAssoc_eq a G H b m).symm))
  have key := core_tensorMonoidality (Q := M)
    (eF := readLeft k A H (tensorFamily h g G) m ≪≫
      H.1.toPseudofunctor.map₂Iso (readEndFamily k A h g G m) ≪≫ H.1.mapComp _ _)
    (eG := readRight k A (tensorFamily h g H) G m ≪≫ readEndFamily k A h g H gm)
    (readEndMiddle k A h g G H m) (Iso.refl _)
    (cellIso k A (rightComp (S := S) ((tensorAssociator k A).assocApp a b G) _ H ≪≫
      whiskerLeftIso _ (rightComp (S := S) ((tensorAssociator k A).tensorHom (𝟙 a) (g G)) _ H ≪≫
      whiskerLeftIso _ (rightComp (S := S) ((tensorAssociator k A).assocInvApp a G b) _ H ≪≫
      whiskerLeftIso _ (rightComp (S := S) ((tensorAssociator k A).tensorHom (h G) (𝟙 b))
        ((tensorAssociator k A).assocApp G a b) H)))) m)
    (cellIso k A (leftComp (S := S) G _ _ ≪≫ whiskerLeftIso _ (leftComp (S := S) G _ _ ≪≫
      whiskerLeftIso _ (leftComp (S := S) G _ _ ≪≫
        whiskerLeftIso _ (leftComp (S := S) G _ _)))) m)
    (cellIso k A (interchangePast (LinearModuleEnd.monoidal k A).pentagonator h g G H) m)
    (cellIso k A (gatherRight (LinearModuleEnd.monoidal k A).pentagonator g G H) m)
    (cellIso k A ((tensorAssociator k A).tensorLeftIso3 a (Rg G H).symm) m)
    (cellIso k A ((LinearModuleEnd.monoidal k A).pentagonator.app a b G H) m)
    (cellIso k A (gatherLeft (LinearModuleEnd.monoidal k A).pentagonator h G H) m)
    (cellIso k A (middleAssociators (LinearModuleEnd.monoidal k A).pentagonator G H) m)
    (cellIso k A ((tensorAssociator k A).tensorRightIso3 (Rh G H).symm b) m)
    (cellIso k A ((tensorAssociator k A).whiskerTensorRight
      ((tensorAssociator k A).assocCounitIso a G H).symm b).symm m)
    (cellIso k A ((LinearModuleEnd.monoidal k A).pentagonator.app G H a b) m)
    hF hR (reads_endInterchangePast k A h g G H m) (reads_endGatherRight k A g G H m)
    (reads_endTensorLeft (Rg G H) rg hg) (reads_endPentagonator a b G H m)
    (reads_endGatherLeft k A h G H m) (reads_endMiddleAssociators k A G H m)
    (reads_endTensorRight (Rh G H) rh hh) hw (reads_endPentagonator G H a b m)
  have e := core_readDropFurther (Q := M)
    (readEndAssoc k A a b ((tensorAssociator k A).tensorObj G H) m)
    (readRight k A (g ((tensorAssociator k A).tensorObj G H)) a m)
    (readInvAssoc k A a ((tensorAssociator k A).tensorObj G H) b m)
    (readLeft k A b (h ((tensorAssociator k A).tensorObj G H)) m)
    (readEndAssoc k A ((tensorAssociator k A).tensorObj G H) a b m)
    rg (b.1.toPseudofunctor.map₂Iso rh ≪≫ b.1.mapComp _ _)
  have et : readEndMonoidal k A h g G H m rh rg = _ := (Iso.trans_assoc _ _ _).symm.trans
    ((congrArg (· ≪≫ mergeIso (readEndMiddle k A h g G H m) (Iso.refl _)) e).trans
      (Iso.trans_assoc _ _ _))
  rw [et]
  exact Reads.inv (η' := (passTensorCellIso (Q := M) _ _).symm) key

end FurtherProofs.EmergentFermions

end
