/-
The associators and pentagonators of the composition of endofunctors, read at an object.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.Pentagon
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ExchangeCocycle

/-!
# Associativity of the composition of endofunctors at an object

The endofunctors of a module 2-category have composition as tensor product. At an object its
associators and their inverses are trivial, and the cells between them are coherence: the naturality
of the inverse associators, and the comparisons at the pentagons with one inverted associator.

* `FurtherProofs.EmergentFermions.readInvAssoc`: the inverse associator at an object.
* `FurtherProofs.EmergentFermions.reads_endAssocInvNat_left`,
  `FurtherProofs.EmergentFermions.reads_endAssocInvNat_middle`,
  `FurtherProofs.EmergentFermions.reads_endAssocInvNat_right`: its naturality.
* `FurtherProofs.EmergentFermions.reads_endPentagonLeft`,
  `FurtherProofs.EmergentFermions.reads_endPentagonRight`: the comparisons at the pentagons.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

open HigherFusion.ModuleTwoFunctor
open HigherFusion.LinearModuleEnd (cellApp cellIso tensorAssociator pentagonator_cellApp
  cellApp_tensorIdIso)
open FarTopology.Fusion.OppEnd (readLeft readRight readLeftPair readRightPair core_readCancel
  core_readCancel_counit core_invNat core_trivFirst core_trivSecond core_isTriv_unit
  core_isTriv_counit core_isTriv_of_eq core_isTriv_congr core_isTriv_hom core_isTriv_whisker
  core_isTriv_whiskerImage core_isTriv_pentagonMate core_isTriv_pentagonMate' reads_of_isTriv
  reads_of_isTriv' cohThreeTwo cohTwoThree)

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- The trivialisation of an inverse of an identity. -/
theorem core_trivInverse {o : Q} {q : o ⟶ o} (u : 𝟙 o ≅ 𝟙 o ≫ q) :
    (λ_ q).symm ≪≫ whiskerRightIso (Iso.refl (𝟙 o)).symm q ≪≫ u.symm = (λ_ q).symm ≪≫ u.symm := by
  ext
  simp

/-- The inverse of an identity reads through the comparison with a composite. -/
theorem core_readTrivUnit {o : Q} {q : o ⟶ o} (u : 𝟙 o ≅ 𝟙 o ≫ q) :
    Reads u.hom (Iso.refl (𝟙 o)) (readComp (Iso.refl (𝟙 o)) ((λ_ q).symm ≪≫ u.symm))
      (λ_ (𝟙 o)).inv := by
  have h := core_readCancel (Iso.refl (𝟙 o)) u
  rwa [core_trivInverse] at h

/-- The same for the counit of an adjoint equivalence with an identity. -/
theorem core_readTrivCounit {o : Q} {q : o ⟶ o} (u : 𝟙 o ≅ 𝟙 o ≫ q) (ε : q ≫ 𝟙 o ≅ 𝟙 o)
    (h : leftZigzag u.hom ε.hom = (λ_ (𝟙 o)).hom ≫ (ρ_ (𝟙 o)).inv) :
    Reads ε.hom (readComp ((λ_ q).symm ≪≫ u.symm) (Iso.refl (𝟙 o))) (Iso.refl (𝟙 o))
      (λ_ (𝟙 o)).hom := by
  have h' := core_readCancel_counit (Iso.refl (𝟙 o)) u ε h
  rwa [core_trivInverse] at h'

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)
  {F F' G G' H H' : LinearModuleEnd k A}

/-- The associator of composition at an object. -/
def readEndAssoc (F G H : LinearModuleEnd k A) (m : M) :
    ((tensorAssociator k A).assocApp F G H).hom.trans.app m ≅
      𝟙 (H.1.obj (G.1.obj (F.1.obj m))) :=
  Iso.refl _

/-- The inverse associator of composition at an object. -/
def readInvAssoc (F G H : LinearModuleEnd k A) (m : M) :
    ((LinearModuleEnd.monoidal k A).assocInvApp F G H).hom.trans.app m ≅
      𝟙 (H.1.obj (G.1.obj (F.1.obj m))) :=
  (λ_ _).symm ≪≫ (cellIso k A ((LinearModuleEnd.monoidal k A).assocUnitIso F G H) m).symm

/-- The unit of the associators reads as a unitor. -/
theorem reads_endAssocUnit (F G H : LinearModuleEnd k A) (m : M) :
    Reads (cellApp k A ((tensorAssociator k A).assocUnitIso F G H).hom m) (Iso.refl (𝟙 _))
      (readComp (readEndAssoc k A F G H m) (readInvAssoc k A F G H m))
      (λ_ (𝟙 (H.1.obj (G.1.obj (F.1.obj m))))).inv := by
  exact core_readTrivUnit (Q := M) (cellIso k A ((tensorAssociator k A).assocUnitIso F G H) m)

/-- The counit of the associators reads as a unitor. -/
theorem reads_endAssocCounit (F G H : LinearModuleEnd k A) (m : M) :
    Reads (cellApp k A ((tensorAssociator k A).assocCounitIso F G H).hom m)
      (readComp (readInvAssoc k A F G H m) (readEndAssoc k A F G H m)) (Iso.refl (𝟙 _))
      (λ_ (𝟙 (H.1.obj (G.1.obj (F.1.obj m))))).hom := by
  exact core_readTrivCounit (Q := M) (cellIso k A ((tensorAssociator k A).assocUnitIso F G H) m)
    (cellIso k A ((tensorAssociator k A).assocCounitIso F G H) m)
    (congrArg (fun t => cellApp k A t m)
      ((tensorAssociator k A).assocAdjunction F G H).left_triangle)

/-- The components of the modification law of the units of the associators. -/
theorem squareComm_endAssocUnit (u : F ⟶ F') (v : G ⟶ G') (x : H ⟶ H') (m : M) :
    SquareComm (idNat (((tensorAssociator k A).tensorHom
        ((tensorAssociator k A).tensorHom u v) x).hom.trans.app m))
      (pasteNat (cellIso k A ((tensorAssociator k A).assocNat u v x) m)
        (cellIso k A ((tensorAssociator k A).assocInvNat u v x) m))
      (cellIso k A ((tensorAssociator k A).assocUnitIso F G H) m).hom
      (cellIso k A ((tensorAssociator k A).assocUnitIso F' G' H') m).hom :=
  congrArg (fun z => cellApp k A z m) ((tensorAssociator k A).assocUnitIso_squareComm u v x)

/-- **The naturality of the inverse associators at the first factor.** -/
theorem reads_endAssocInvNat_left (f : F ⟶ F') (G H : LinearModuleEnd k A) (m : M) :
    Reads (cellApp k A ((tensorAssociator k A).assocInvNat f (𝟙 G) (𝟙 H)).hom m)
      (readComp (readLeftPair k A H G f m) (readInvAssoc k A F' G H m))
      (readComp (readInvAssoc k A F G H m)
        (readLeft k A H ((OppEnd.tensorAssociator k A).tensorHom (𝟙 G) f) m ≪≫
          H.1.toPseudofunctor.map₂Iso (readLeft k A G f m)))
      ((ρ_ _).hom ≫ (λ_ _).inv) :=
  core_invNat _ (cellIso k A ((tensorAssociator k A).assocInvNat f (𝟙 G) (𝟙 H)) m) _ _
    (squareComm_endAssocUnit k A f (𝟙 G) (𝟙 H) m) _ _ _ _ _ _
    (reads_endAssocNat_left k A f G H m) (reads_endAssocUnit k A F G H m)
    (reads_endAssocUnit k A F' G H m)

/-- **The naturality of the inverse associators at the second factor.** -/
theorem reads_endAssocInvNat_middle (F : LinearModuleEnd k A) (g : G ⟶ G')
    (H : LinearModuleEnd k A) (m : M) :
    Reads (cellApp k A ((tensorAssociator k A).assocInvNat (𝟙 F) g (𝟙 H)).hom m)
      (readComp (readRight k A ((OppEnd.tensorAssociator k A).tensorHom (𝟙 H) g) F m ≪≫
          readLeft k A H g (F.1.obj m)) (readInvAssoc k A F G' H m))
      (readComp (readInvAssoc k A F G H m)
        (readLeft k A H ((OppEnd.tensorAssociator k A).tensorHom g (𝟙 F)) m ≪≫
          H.1.toPseudofunctor.map₂Iso (readRight k A g F m)))
      ((ρ_ _).hom ≫ (λ_ _).inv) :=
  core_invNat _ (cellIso k A ((tensorAssociator k A).assocInvNat (𝟙 F) g (𝟙 H)) m) _ _
    (squareComm_endAssocUnit k A (𝟙 F) g (𝟙 H) m) _ _ _ _ _ _
    (reads_endAssocNat_middle k A F g H m) (reads_endAssocUnit k A F G H m)
    (reads_endAssocUnit k A F G' H m)

/-- **The naturality of the inverse associators at the third factor.** -/
theorem reads_endAssocInvNat_right (F G : LinearModuleEnd k A) (h : H ⟶ H') (m : M) :
    Reads (cellApp k A ((tensorAssociator k A).assocInvNat (𝟙 F) (𝟙 G) h).hom m)
      (readComp (readRight k A ((OppEnd.tensorAssociator k A).tensorHom h (𝟙 G)) F m ≪≫
          readRight k A h G (F.1.obj m)) (readInvAssoc k A F G H' m))
      (readComp (readInvAssoc k A F G H m) (readRightPair k A h G F m))
      ((ρ_ _).hom ≫ (λ_ _).inv) :=
  core_invNat _ (cellIso k A ((tensorAssociator k A).assocInvNat (𝟙 F) (𝟙 G) h) m) _ _
    (squareComm_endAssocUnit k A (𝟙 F) (𝟙 G) h m) _ _ _ _ _ _
    (reads_endAssocNat_right k A F G h m) (reads_endAssocUnit k A F G H m)
    (reads_endAssocUnit k A F G H' m)

section Pentagon

variable (F G H K : LinearModuleEnd k A) (m : M)

/-- An inverse associator tensored on the right, as a trivialisation. -/
theorem readLeft_invAssoc_eq : readLeft k A K ((tensorAssociator k A).assocInvApp F G H) m ≪≫
      K.1.map₂Iso (readInvAssoc k A F G H m) ≪≫ K.1.mapId _ =
    trivComp (trivMap K.1.toPseudofunctor (readInvAssoc k A F G H m))
      (Iso.refl (𝟙 (K.1.obj (H.1.obj (G.1.obj (F.1.obj m)))))) := by
  exact Iso.ext (core_trivSecond (Q := M) rfl)

/-- An inverse associator tensored on the left, as a trivialisation. -/
theorem readRight_invAssoc_eq : readRight k A ((tensorAssociator k A).assocInvApp G H K) F m ≪≫
      readInvAssoc k A G H K (F.1.obj m) =
    trivComp (trivMap ((tensorAssociator k A).tensorObj G
        ((tensorAssociator k A).tensorObj H K)).1.toPseudofunctor (Iso.refl (𝟙 (F.1.obj m))))
      (readInvAssoc k A G H K (F.1.obj m)) := by
  exact Iso.ext (core_trivFirst (Q := M) (PrelaxFunctor.map₂_id _ _)
    (((tensorAssociator k A).tensorObj G
      ((tensorAssociator k A).tensorObj H K)).1.mapId (F.1.obj m))
    (readInvAssoc k A G H K (F.1.obj m)))

/-- The unit of the associators is trivialised. -/
theorem isTriv_endAssocUnit :
    IsTriv (cellApp k A ((tensorAssociator k A).assocUnitIso F G H).hom m) (Iso.refl (𝟙 _))
      (trivComp (readEndAssoc k A F G H m) (readInvAssoc k A F G H m)) := by
  exact core_isTriv_unit (Q := M) (reads_endAssocUnit k A F G H m)

/-- The counit of the associators is trivialised. -/
theorem isTriv_endAssocCounit :
    IsTriv (cellApp k A ((tensorAssociator k A).assocCounitIso F G H).hom m)
      (trivComp (readInvAssoc k A F G H m) (readEndAssoc k A F G H m)) (Iso.refl (𝟙 _)) := by
  exact core_isTriv_counit (Q := M) (reads_endAssocCounit k A F G H m)

/-- The pentagonator is trivialised. -/
theorem isTriv_endPentagonator :
    IsTriv (cellApp k A ((LinearModuleEnd.monoidal k A).pentagonator.app F G H K).hom m)
      (trivComp
        (trivComp (trivMap K.1.toPseudofunctor (Iso.refl (𝟙 (H.1.obj (G.1.obj (F.1.obj m))))))
          (Iso.refl (𝟙 (K.1.obj (H.1.obj (G.1.obj (F.1.obj m)))))))
        (trivComp (readEndAssoc k A F ((tensorAssociator k A).tensorObj G H) K m)
          (trivComp (trivMap ((tensorAssociator k A).tensorObj
              ((tensorAssociator k A).tensorObj G H) K).1.toPseudofunctor
              (Iso.refl (𝟙 (F.1.obj m))))
            (Iso.refl (𝟙 (K.1.obj (H.1.obj (G.1.obj (F.1.obj m)))))))))
      (trivComp (readEndAssoc k A ((tensorAssociator k A).tensorObj F G) H K m)
        (readEndAssoc k A F G ((tensorAssociator k A).tensorObj H K) m)) :=
  core_isTriv_of_eq (Q := M) (pentagonator_cellApp k A F G H K m)

/-- A unit of the associators tensored on the left is trivialised. -/
theorem isTriv_endWhiskerLeft :
    IsTriv (cellApp k A ((tensorAssociator k A).whiskerTensorLeft F
        ((tensorAssociator k A).assocUnitIso G H K)).hom m) (Iso.refl (𝟙 _))
      (trivComp
        (trivComp (trivMap ((tensorAssociator k A).tensorObj
            ((tensorAssociator k A).tensorObj G H) K).1.toPseudofunctor
            (Iso.refl (𝟙 (F.1.obj m)))) (readEndAssoc k A G H K (F.1.obj m)))
        (trivComp (trivMap ((tensorAssociator k A).tensorObj G
            ((tensorAssociator k A).tensorObj H K)).1.toPseudofunctor (Iso.refl (𝟙 (F.1.obj m))))
          (readInvAssoc k A G H K (F.1.obj m)))) := by
  exact core_isTriv_whiskerImage (Q := M) (P := M)
    ((tensorAssociator k A).tensorObj
      ((tensorAssociator k A).tensorObj G H) K).1.toPseudofunctor
    (cellIso k A ((tensorAssociator k A).tensorIdIso F ((tensorAssociator k A).tensorObj
      ((tensorAssociator k A).tensorObj G H) K)) m)
    (core_isTriv_hom (Q := M) (cellApp_tensorIdIso k A F _ m)
      (isTriv_hcompId (Q := M) (P := M) _ _))
    (φ := cellApp k A ((tensorAssociator k A).tensorHomIso (λ_ (𝟙 F)).symm
      ((tensorAssociator k A).assocUnitIso G H K)).hom m)
    (isTriv_endAssocUnit k A G H K (F.1.obj m)) rfl
    (core_isTriv_hom (Q := M)
      (hcompComp_hom_app (𝟙 F : F ⟶ F).hom.trans (𝟙 F : F ⟶ F).hom.trans
        ((tensorAssociator k A).assocApp G H K).hom.trans
        ((tensorAssociator k A).assocInvApp G H K).hom.trans m)
      (isTriv_hcompComp (Q := M) (P := M) _
        (IsTriv.square (naturality_trivMap (Q := M) (P := M) _ _))))

/-- An inverse counit of the associators tensored on the right is trivialised. -/
theorem isTriv_endWhiskerRight :
    IsTriv (cellApp k A ((tensorAssociator k A).whiskerTensorRight
        ((tensorAssociator k A).assocCounitIso F G H).symm K).hom m) (Iso.refl (𝟙 _))
      (trivComp
        (trivComp (trivMap K.1.toPseudofunctor (readInvAssoc k A F G H m))
          (Iso.refl (𝟙 (K.1.obj (H.1.obj (G.1.obj (F.1.obj m)))))))
        (trivComp (trivMap K.1.toPseudofunctor
            (Iso.refl (𝟙 (H.1.obj (G.1.obj (F.1.obj m))))))
          (Iso.refl (𝟙 (K.1.obj (H.1.obj (G.1.obj (F.1.obj m)))))))) := by
  refine core_isTriv_whisker (Q := M) (P := M) K.1.toPseudofunctor
    (cellIso k A ((tensorAssociator k A).tensorIdIso _ K) m) ?_
    (IsTriv.inv (η := cellIso k A ((tensorAssociator k A).assocCounitIso F G H) m)
      (isTriv_endAssocCounit k A F G H m))
    (φ := cellApp k A ((tensorAssociator k A).tensorHomIso
      ((tensorAssociator k A).assocCounitIso F G H).symm (λ_ (𝟙 K)).symm).hom m) rfl
    (core_isTriv_hom (Q := M)
      (hcompComp_hom_app ((tensorAssociator k A).assocInvApp F G H).hom.trans
        ((tensorAssociator k A).assocApp F G H).hom.trans
        (𝟙 K : K ⟶ K).hom.trans (𝟙 K : K ⟶ K).hom.trans m)
      (isTriv_hcompComp (Q := M) (P := M) K.1.toPseudofunctor
        (IsTriv.square (naturality_trivMap (Q := M) (P := M) _ _))))
  exact core_isTriv_hom (Q := M) (cellApp_tensorIdIso k A _ K m)
    (isTriv_hcompId (Q := M) (P := M) K.1.toPseudofunctor _)

/-- The comparison at a right pentagon reads as coherence. -/
theorem reads_endPentagonRight :
    Reads (cellApp k A
        (pentagonRightIso (LinearModuleEnd.monoidal k A).pentagonator F G H K).hom m)
      (readComp (readEndAssoc k A F G ((tensorAssociator k A).tensorObj H K) m)
        (readRight k A ((tensorAssociator k A).assocInvApp G H K) F m ≪≫
          readInvAssoc k A G H K (F.1.obj m)))
      (readComp (readInvAssoc k A ((tensorAssociator k A).tensorObj F G) H K m)
        (readComp (readLeft k A K ((tensorAssociator k A).assocApp F G H) m ≪≫ K.1.mapId _)
          (readEndAssoc k A F ((tensorAssociator k A).tensorObj G H) K m)))
      (cohTwoThree (Q := M) (K.1.obj (H.1.obj (G.1.obj (F.1.obj m))))) := by
  refine reads_of_isTriv (Q := M) _ _ _ _ _ ?_
  refine core_isTriv_congr (Q := M) (core_isTriv_pentagonMate (Q := M)
    (c := cellIso k A ((tensorAssociator k A).assocCounitIso
      ((tensorAssociator k A).tensorObj F G) H K) m)
    (p := cellIso k A ((LinearModuleEnd.monoidal k A).pentagonator.app F G H K) m)
    (u := cellIso k A ((tensorAssociator k A).whiskerTensorLeft F
      ((tensorAssociator k A).assocUnitIso G H K)) m)
    (isTriv_endAssocCounit k A _ _ _ m)
    (isTriv_endPentagonator k A F G H K m)
    (isTriv_endWhiskerLeft k A F G H K m))
    (congrArg₂ trivComp rfl (readRight_invAssoc_eq k A F G H K m).symm)
    (congrArg₂ trivComp rfl (congrArg₂ trivComp (readLeft_endAssoc_eq F G H K m).symm rfl))

/-- The comparison at a left pentagon reads as coherence. -/
theorem reads_endPentagonLeft :
    Reads (cellApp k A
        (pentagonLeftIso (LinearModuleEnd.monoidal k A).pentagonator F G H K).inv m)
      (readComp (readEndAssoc k A F ((tensorAssociator k A).tensorObj G H) K m)
        (readComp (readRight k A ((tensorAssociator k A).assocApp G H K) F m ≪≫
            readEndAssoc k A G H K (F.1.obj m))
          (readInvAssoc k A F G ((tensorAssociator k A).tensorObj H K) m)))
      (readComp (readLeft k A K ((tensorAssociator k A).assocInvApp F G H) m ≪≫
          K.1.map₂Iso (readInvAssoc k A F G H m) ≪≫ K.1.mapId _)
        (readEndAssoc k A ((tensorAssociator k A).tensorObj F G) H K m))
      (cohThreeTwo (Q := M) (K.1.obj (H.1.obj (G.1.obj (F.1.obj m))))) := by
  refine reads_of_isTriv' (Q := M) _ _ _ _ _ ?_
  exact core_isTriv_congr (Q := M) (IsTriv.inv
    (η := cellIso k A (pentagonLeftIso (LinearModuleEnd.monoidal k A).pentagonator F G H K) m)
    (core_isTriv_pentagonMate' (Q := M)
      (u := cellIso k A ((tensorAssociator k A).assocUnitIso F G
        ((tensorAssociator k A).tensorObj H K)) m)
      (p := cellIso k A ((LinearModuleEnd.monoidal k A).pentagonator.app F G H K) m)
      (c := cellIso k A ((tensorAssociator k A).whiskerTensorRight
        ((tensorAssociator k A).assocCounitIso F G H).symm K) m)
      (isTriv_endAssocUnit k A _ _ _ m) (isTriv_endPentagonator k A F G H K m)
      (isTriv_endWhiskerRight k A F G H K m)))
    (congrArg₂ trivComp rfl (congrArg₂ trivComp (readRight_endAssoc_eq F G H K m).symm rfl))
    (congrArg₂ trivComp (readLeft_invAssoc_eq k A F G H K m).symm rfl)

end Pentagon

end FurtherProofs.EmergentFermions

end
