/-
The half-braiding at a composite of two endofunctors of a module 2-category.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.HalfBraid.MonoidalityNatural
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.CellMonoidalIff
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.Exchange

/-!
# The exchange with a composite of endofunctors

Let `F` be a linear endofunctor of a module 2-category with a half-braiding. Its component
`H (G (F m)) ⟶ F (H (G m))` at a composite of two endofunctors splits into those at `G` and at `H`.
The splitting is natural in the object `m` and in the endofunctors.

* `FurtherProofs.EmergentFermions.swapSplit_square_iff`: cells at composites are natural in the
  endofunctors if and only if they are at the objects.
* `FurtherProofs.EmergentFermions.sharpSplit`: the splitting.
* `FurtherProofs.EmergentFermions.sharpSplit_naturality`,
  `FurtherProofs.EmergentFermions.sharpSplit_square`: it is natural.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {o p q o' p' q' : Q}

/-- A 2-morphism from a 1-morphism between identities reads as coherence along itself. -/
theorem core_readsSwapSplit {H : o ⟶ q} {F f : o ⟶ p} {G g : p ⟶ q} (e : F ≅ f) (e' : G ≅ g)
    (R : 𝟙 o ≫ H ≫ 𝟙 q ≅ F ≫ 𝟙 p ≫ G) :
    Reads R.hom
      (readComp (Iso.refl _) (readComp ((λ_ _ ≪≫ ρ_ _).symm ≪≫ R ≪≫ readComp e (λ_ _ ≪≫ e'))
        (Iso.refl _)))
      (readComp e (readComp (Iso.refl _) e')) (passTensorCell f g) := by
  have h : (λ_ (f ≫ g)).inv ≫ (ρ_ (𝟙 o ≫ f ≫ g)).inv ≫ (α_ (𝟙 o) (f ≫ g) (𝟙 q)).hom ≫
      passTensorCell f g = f ◁ (λ_ g).inv := by
    bicategory
  simp [Reads, readComp, ← h]

/-- Two pasted squares padded with identities are a third one exactly if they are without the
padding. -/
theorem core_swapSplitSquare_iff {u : o ⟶ o'} {w : p ⟶ p'} {v v₂ : q ⟶ q'} {a : o ⟶ p} {b : p ⟶ q}
    {a' : o' ⟶ p'} {b' : p' ⟶ q'} (S : u ≫ a' ≅ a ≫ w) (T : w ≫ b' ≅ b ≫ v₂) (μ : v ≅ v₂)
    (N : u ≫ a' ≫ b' ≅ (a ≫ b) ≫ v) :
    u ◁ passTensorCell a' b' ≫ (pasteNat S (pasteNat (idNat w) T)).hom =
        (pasteNat (idNat u) (pasteNat N (ρ_ v ≪≫ μ ≪≫ (λ_ v₂).symm))).hom ≫
          passTensorCell a b ▷ v₂ ↔
      N = pasteNat S T ≪≫ whiskerLeftIso _ μ.symm := by
  have h₁ : u ◁ passTensorCell a' b' ≫ (pasteNat S (pasteNat (idNat w) T)).hom =
      u ◁ ((λ_ _).hom ≫ (ρ_ _).hom) ≫ (pasteNat S T).hom ≫ (a ◁ (λ_ b).inv) ▷ v₂ := by
    simp only [pasteNat, passTensorCell, idNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom]
    bicategory
  have h₂ : (pasteNat (idNat u) (pasteNat N (ρ_ v ≪≫ μ ≪≫ (λ_ v₂).symm))).hom ≫
        passTensorCell a b ▷ v₂ =
      u ◁ ((λ_ _).hom ≫ (ρ_ _).hom) ≫ (N.hom ≫ (a ≫ b) ◁ μ.hom) ≫ (a ◁ (λ_ b).inv) ▷ v₂ := by
    simp only [pasteNat, passTensorCell, idNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom]
    bicategory
  rw [h₁, h₂, cancel_epi, cancel_mono]
  refine ⟨fun h ↦ Iso.ext ?_, fun h ↦ ?_⟩
  · simp [h]
  · simp [h]

/-- An inverse rebracketing reads as the inverse. -/
theorem core_invRebracket {v v' w w' : o ⟶ p} (φ : v ≅ v') (e' : v' ≅ w') (e : v ≅ w) (μ : w ≅ w')
    (h : φ.hom ≫ e'.hom = e.hom ≫ μ.hom) : φ.symm.hom ≫ e.hom = e'.hom ≫ μ.symm.hom := by
  rw [Iso.symm_hom, Iso.symm_hom, Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

end Plain

open HigherFusion.LinearModuleEnd (cellApp cellIso)
open FarTopology.Fusion.OppEnd (assocRebracket readLeft readRight core_readsLegs core_legsConj
  core_idSquareRefl core_unitSquareRefl reads_tensorNat_idLeft reads_tensorNat_idRight
  assocRebracket_inner assocRebracket_middle assocRebracket_outer)

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}

/-- The naturality of associativity in the endofunctors at an object. -/
theorem cellApp_endAssocNat {G H K G' H' K' : LinearModuleEnd k A} (f : G ⟶ G') (g : H ⟶ H')
    (h : K ⟶ K') (m : M) :
    cellApp k A ((LinearModuleEnd.monoidal k A).assocNat f g h).hom m =
      (ρ_ _).hom ≫ (assocRebracket k A h g f m).symm.hom ≫ (λ_ _).inv :=
  (LinearModuleEnd.cellApp_assocNat_hom k A f g h m).trans (by
    rw [← Category.assoc ((K.1.mapComp _ _).hom ▷ _)]
    rfl)

section Family

variable {P : LinearModuleEnd k A}
  {f : BraidFamily (LinearModuleEnd.monoidal k A).toTensorAssociator P}
  {G G' H H' : LinearModuleEnd k A}

/-- A cell for the 1-morphisms `G (P m) ⟶ P (G m)` at a composite of two endofunctors, at an
object. -/
def swapSplit (R : MonoidalityCell (LinearModuleEnd.monoidal k A).toTensorAssociator f G H)
    (m : M) : (f ((LinearModuleEnd.monoidal k A).tensorObj G H)).hom.trans.app m ≅
      H.1.map ((f G).hom.trans.app m) ≫ (f H).hom.trans.app (G.1.obj m) :=
  (λ_ _ ≪≫ ρ_ _).symm ≪≫ cellIso k A R m ≪≫
    readComp (OppEnd.readLeft k A H (f G) m) (λ_ _ ≪≫ OppEnd.readRight k A (f H) G m)

/-- The cell reads as coherence along the splitting. -/
theorem reads_swapSplit
    (R : MonoidalityCell (LinearModuleEnd.monoidal k A).toTensorAssociator f G H) (m : M) :
    Reads (cellApp k A R.hom m)
      (readComp (Iso.refl _) (readComp (swapSplit R m) (Iso.refl _)))
      (readComp (readLeft k A H (f G) m)
        (readComp (Iso.refl _) (readRight k A (f H) G m)))
      (passTensorCell (H.1.map ((f G).hom.trans.app m)) ((f H).hom.trans.app (G.1.obj m))) :=
  core_readsSwapSplit (Q := M) (readLeft k A H (f G) m) (readRight k A (f H) G m) (cellIso k A R m)

variable (n : FamilySquares (LinearModuleEnd.monoidal k A).toTensorAssociator f)

/-- The square of a tensor product of two transformations, split. -/
def swapSplitSquare (g : G ⟶ G') (h : H ⟶ H') (m : M) :
    ((LinearModuleEnd.monoidal k A).tensorHom g h).hom.trans.app (P.1.obj m) ≫
        H'.1.map ((f G').hom.trans.app m) ≫ (f H').hom.trans.app (G'.1.obj m) ≅
      (H.1.map ((f G).hom.trans.app m) ≫ (f H).hom.trans.app (G.1.obj m)) ≫
        P.1.map (((LinearModuleEnd.monoidal k A).tensorHom g h).hom.trans.app m) :=
  P.1.toPseudofunctor.compOver
    (pasteNat (H.1.toPseudofunctor.mapSquare (swapSquare n g m))
      ((f H).hom.trans.naturality (g.hom.trans.app m)))
    (pasteNat (h.hom.trans.naturality ((f G').hom.trans.app m)).symm (swapSquare n h (G'.1.obj m)))

/-- The cells are natural in the endofunctors if and only if the splittings are. -/
theorem swapSplit_square_iff
    (R : ∀ G H, MonoidalityCell (LinearModuleEnd.monoidal k A).toTensorAssociator f G H)
    (g : G ⟶ G') (h : H ⟶ H') :
    (LinearModuleEnd.monoidal k A).tensorHom
          ((LinearModuleEnd.monoidal k A).tensorHom (𝟙 P) g) h ◁ (R G' H').hom ≫
        (pasteNat ((LinearModuleEnd.monoidal k A).tensorNat (n g) (idNat h))
          (pasteNat ((LinearModuleEnd.monoidal k A).assocNat g (𝟙 P) h)
            ((LinearModuleEnd.monoidal k A).tensorNat (idNat g) (n h)))).hom =
      (pasteNat ((LinearModuleEnd.monoidal k A).assocNat (𝟙 P) g h)
          (pasteNat (n ((LinearModuleEnd.monoidal k A).tensorHom g h))
            ((LinearModuleEnd.monoidal k A).assocNat g h (𝟙 P)))).hom ≫
        (R G H).hom ▷ (LinearModuleEnd.monoidal k A).tensorHom g
          ((LinearModuleEnd.monoidal k A).tensorHom h (𝟙 P)) ↔
    ∀ m, SquareComm (swapSquare n ((LinearModuleEnd.monoidal k A).tensorHom g h) m)
      (swapSplitSquare n g h m) (swapSplit (R G H) m).hom (swapSplit (R G' H') m).hom := by
  let E := LinearModuleEnd.monoidal k A
  refine Iff.trans ⟨fun e m ↦ congrArg (fun z ↦ cellApp k A z m) e, eq_of_cellApp⟩
    (forall_congr' fun m ↦ ?_)
  let eIn := whiskerRightIso (H.1.toPseudofunctor.map₂Iso (readRight k A g P m))
    (h.hom.trans.app (G'.1.obj (P.1.obj m)))
  let eIn' := whiskerRightIso (H.1.toPseudofunctor.map₂Iso (readLeft k A P g m))
    (h.hom.trans.app (P.1.obj (G'.1.obj m)))
  let eOut' := whiskerLeftIso (H.1.map (P.1.map (g.hom.trans.app m)))
    (readRight k A h P (G'.1.obj m))
  let eOut := whiskerLeftIso (P.1.map (H.1.map (g.hom.trans.app m)))
    (readLeft k A P h (G'.1.obj m))
  have l₁ : Reads (cellIso k A (E.tensorNat (n g) (idNat h)) m).hom
      (readComp eIn (readLeft k A H' (f G') m)) (readComp (readLeft k A H (f G) m) eIn')
      (sqVPaste (H.1.toPseudofunctor.mapSquare (swapSquare n g m))
        (h.hom.trans.naturality ((f G').hom.trans.app m)).symm).hom :=
    core_readsLegs (reads_tensorNat_idLeft k A h (n g) m)
      (LegsComm.of_eq ((H.1.toPseudofunctor.mapSquare_legsComm (legsComm_swapSquare n g m)
        ).sqVPaste (LegsComm.refl (h.hom.trans.naturality ((f G').hom.trans.app m)).symm))
        ((congrArg (_ ≫ ·) (Bicategory.whiskerLeft_id _ _)).trans (Category.comp_id _))
        ((congrArg (_ ≫ ·) (Bicategory.whiskerLeft_id _ _)).trans (Category.comp_id _)))
  have l₃ : Reads (cellIso k A (E.tensorNat (idNat g) (n h)) m).hom
      (readComp eOut' (readRight k A (f H') G' m)) (readComp (readRight k A (f H) G m) eOut)
      (sqVPaste ((f H).hom.trans.naturality (g.hom.trans.app m))
        (swapSquare n h (G'.1.obj m))).hom :=
    core_readsLegs (reads_tensorNat_idRight k A (n h) g m)
      (LegsComm.of_eq ((LegsComm.refl ((f H).hom.trans.naturality
        (g.hom.trans.app m))).sqVPaste (legsComm_swapSquare n h (G'.1.obj m)))
        ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _))
        ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _)))
  have l₂ : Reads (cellIso k A (E.assocNat g (𝟙 P) h) m).hom
      (readComp eIn' (Iso.refl _)) (readComp (Iso.refl _) eOut') (idNat _).hom :=
    core_idSquareRefl eIn' eOut' (assocRebracket k A h (𝟙 P) g m).symm
      (core_invRebracket _ _ _ (Iso.refl _) (assocRebracket_middle k A h g P m))
      (cellApp_endAssocNat g (𝟙 P) h m)
  have r₁ : Reads (cellIso k A (E.assocNat (𝟙 P) g h) m).hom
      (readComp eIn (Iso.refl _))
      (readComp (Iso.refl _) (readRight k A (E.tensorHom g h) P m)) (idNat _).hom :=
    core_idSquareRefl eIn _ (assocRebracket k A h g (𝟙 P) m).symm
      (core_invRebracket _ _ _ (Iso.refl _) (assocRebracket_inner k A h g P m))
      (cellApp_endAssocNat (𝟙 P) g h m)
  have r₃ : Reads (cellIso k A (E.assocNat g h (𝟙 P)) m).hom
      (readComp (readLeft k A P (E.tensorHom g h) m) (Iso.refl _)) (readComp (Iso.refl _) eOut)
      (ρ_ _ ≪≫ P.1.mapComp (H.1.map (g.hom.trans.app m)) (h.hom.trans.app (G'.1.obj m)) ≪≫
        (λ_ _).symm).hom :=
    core_unitSquareRefl _ eOut (assocRebracket k A (𝟙 P) h g m).symm _
      (core_invRebracket _ _ _ _ (assocRebracket_outer k A h g P m))
      (cellApp_endAssocNat g h (𝟙 P) m)
  have r₂ : Reads (cellIso k A (n (E.tensorHom g h)) m).hom
      (readComp (readRight k A (E.tensorHom g h) P m) (swapSplit (R G' H') m))
      (readComp (swapSplit (R G H) m) (readLeft k A P (E.tensorHom g h) m))
      (whiskerLeftIso _ (swapSplit (R G' H') m).symm ≪≫ swapSquare n (E.tensorHom g h) m ≪≫
        whiskerRightIso (swapSplit (R G H) m) _).hom :=
    core_readsCell (Q := M) _ _ (cellIso k A (n (E.tensorHom g h)) m) _ _
  have l := ((reads_swapSplit (R G' H') m).whiskerLeft (ep := eIn)).comp
    (l₁.pasteNat (l₂.pasteNat l₃))
  have r := (r₁.pasteNat (r₂.pasteNat r₃)).comp
    ((reads_swapSplit (R G H) m).whiskerRight (ep := eOut))
  exact (reads_eq_iff l r).trans ((core_swapSplitSquare_iff _ _ _ _).trans (Iso.ext_iff.trans
    ((Eq.congr_right (congrArg Iso.hom (congrArg (· ≪≫ _)
      (pasteNat_sqVPaste (B := M) _ _ _ _)))).trans (core_conj_eq_iff (Q := M) _ _ _ _))))

end Family

variable (X : HalfBraided (LinearModuleEnd.monoidal k A))

/-- A half-braiding at a composite of two endofunctors, at an object. -/
abbrev sharpSplit (G H : LinearModuleEnd k A) (m : M) :
    sharpApp X ((LinearModuleEnd.monoidal k A).tensorObj G H) m ≅
      H.1.map (sharpApp X G m) ≫ sharpApp X H (G.1.obj m) :=
  swapSplit (X.braiding.monoidality G H) m

/-- The monoidality cell reads as coherence along the splitting. -/
theorem reads_sharpSplit (G H : LinearModuleEnd k A) (m : M) :
    Reads (cellApp k A (X.braiding.monoidality G H).hom m)
      (readComp (Iso.refl _) (readComp (sharpSplit X G H m) (Iso.refl _)))
      (readComp (readLeft k A H (X.braiding.app G) m)
        (readComp (Iso.refl _) (readRight k A (X.braiding.app H) G m)))
      (passTensorCell (H.1.map (sharpApp X G m)) (sharpApp X H (G.1.obj m))) :=
  reads_swapSplit _ _

/-- The splitting is natural in the object. -/
theorem sharpSplit_naturality (G H : LinearModuleEnd k A) {m m' : M} (x : m ⟶ m') :
    SquareComm
      ((X.braiding.app ((LinearModuleEnd.monoidal k A).tensorObj G H)).hom.trans.naturality x)
      (pasteNat (H.1.toPseudofunctor.mapSquare ((X.braiding.app G).hom.trans.naturality x))
        ((X.braiding.app H).hom.trans.naturality (G.1.map x)))
      (sharpSplit X G H m).hom (sharpSplit X G H m').hom := by
  let E := LinearModuleEnd.monoidal k A
  have h : SquareComm ((X.braiding.app (E.tensorObj G H)).hom.trans.naturality x)
      ((E.assocApp X.obj G H ≫ X.braiding.app (E.tensorObj G H) ≫
        E.assocApp G H X.obj).hom.trans.naturality x) (λ_ _ ≪≫ ρ_ _).inv (λ_ _ ≪≫ ρ_ _).inv :=
    SquareComm.inv _ _ ((SquareComm.leftUnitor_hom (C := M) _).comp
      (SquareComm.rightUnitor_hom (C := M) _))
  exact h.comp (SquareComm.comp ((X.braiding.monoidality G H).hom.hom.1.as.naturality x)
    (core_squareComp (squareComm_readLeft k A H (X.braiding.app G) x)
      ((SquareComm.leftUnitor_hom (C := M) _).comp
        (squareComm_readRight k A (X.braiding.app H) G x))))

/-- The splitting is natural in the endofunctors. -/
theorem sharpSplit_square {G G' H H' : LinearModuleEnd k A} (g : G ⟶ G') (h : H ⟶ H') (m : M) :
    SquareComm (sharpSquare X ((LinearModuleEnd.monoidal k A).tensorHom g h) m)
      (swapSplitSquare X.braiding.squares g h m) (sharpSplit X G H m).hom
      (sharpSplit X G' H' m).hom :=
  (swapSplit_square_iff X.braiding.squares X.braiding.monoidality g h).1
    (X.braiding.monoidality_naturality g h) m

end FurtherProofs.EmergentFermions

end
