/-
Half-braided endofunctors from half-braidings over the commutant.
-/
import Canon.Lemmas.FurtherNotions.FusionTwo.Commutant.RestNatural
import Canon.Lemmas.FurtherNotions.FusionTwo.Commutant.RestSplit
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ExchangeCocycle

/-!
# Half-braided endofunctors from half-braidings over the commutant

An endofunctor over the endofunctors of a module 2-category `M` that is half-braided with all such
endofunctors restores an endofunctor of `M` that is half-braided with the endofunctors of `M`.

* `FurtherNotions.FusionTwo.restHalfBraided`: the half-braided endofunctor.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion FurtherProofs.EmergentFermions
open CategoryTheory.Bicategory (pasteNat)
open HigherFusion.LinearModuleEnd (cellApp cellIso)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherNotions.FusionTwo

section Plain

variable {R : Type u₁} [Bicategory.{w₁, v₁} R] {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {F : R ⥤ᵖ Q}
  {x : R} {z : Q} {e e' E : z ⟶ F.obj x}

/-- The comparison of the sides of a square that reads as an identity. -/
theorem overId_of_readsOver {n : 𝟙 z ≫ e' ≅ e ≫ F.map (𝟙 x)} {L : e ≅ E} {S : e' ≅ E}
    (h : ReadsOver F n (Iso.refl _) (Iso.refl _) L S (F.idOver E)) :
    (overId F n).hom ≫ L.hom = S.hom := by
  simp [overId, (readsOver_idOver_iff F).1 h]

/-- Both splittings of a threefold composite agree if they do after regrouping. -/
theorem core_cocycleCancel {o p q r : Q} {f g : o ⟶ r} {a : o ⟶ p} {b : p ⟶ q} {c : q ⟶ r}
    {d d' : o ⟶ q} {l : p ⟶ r} (w : f ⟶ g) (s : g ≅ d ≫ c) (t : d ≅ d') (s' : f ≅ a ≫ l)
    (u : l ≅ b ≫ c) (μ : d' ≅ a ≫ b) (h : w ≫ (s ≪≫ whiskerRightIso t c).hom =
      (s' ≪≫ whiskerLeftIso a u ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso μ.symm c).hom) :
    w ≫ s.hom ≫ (t.hom ≫ μ.hom) ▷ c = s'.hom ≫ a ◁ u.hom ≫ (α_ _ _ _).inv := by
  simpa using congrArg (· ≫ μ.hom ▷ c) h

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}

/-- The exchange with a composite of two endofunctors is natural in both. -/
theorem squareComm_exchangeSplit (P : ModuleTwoFunctor (evalModule k A) (evalModule k A))
    {G G' H H' : LinearModuleEnd k A} (f : G ⟶ G') (g : H ⟶ H') (m : M) :
    SquareComm (exchangeSquare P ((OppEnd.monoidal k A).tensorHom f g) m)
      (P.toPseudofunctor.compOver (exchangeImage P G (exchangeSquare P g m))
        (exchangeAt P f (P.χApp H' m)))
      (exchangeSplit P G H m).hom (exchangeSplit P G' H' m).hom :=
  ((readsOver_iff_squareComm (F := P.toPseudofunctor)).1
    (readsOver_exchangeSquare_tensor P f g m)).comp
      ((readsOver_iff_squareComm (F := P.toPseudofunctor)).1
        (readsOver_actSquare P f (exchangeSquare P g m)))

variable [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [A.IsLinear k]
  (X : HalfBraided (OppEnd.monoidal k (evalModule k A)))

/-- The half-braiding with a composite. -/
def restSplit (G H : LinearModuleEnd k A) :
    MonoidalityCell (LinearModuleEnd.monoidal k A).toTensorAssociator (fun G ↦ restBraid X G) G H :=
  InducedBicategory.isoMk (ModuleTwoFunctor.isoMk
    (Pseudofunctor.StrongTrans.isoMk (fun m ↦ restSplitApp X H G m)
      fun x ↦ restSplitApp_natural X H G x)
    ((isModuleModification_iff_exchangeSquare _).2 fun c m ↦ restSplitApp_module X H G c m))

/-- Its splittings are those of the given endofunctor. -/
theorem swapSplit_restSplit (G H : LinearModuleEnd k A) (m : M) :
    swapSplit (restSplit X G H) m = exchangeSplit X.obj.1 H G m :=
  splitPass_restSplitApp X H G m

/-- The half-braiding with a composite is natural. -/
theorem restSplit_naturality {G G' H H' : LinearModuleEnd k A} (g : G ⟶ G') (h : H ⟶ H') (m : M) :
    SquareComm (swapSquare (P := restObj X) (fun θ ↦ restNat X θ)
        ((LinearModuleEnd.monoidal k A).tensorHom g h) m)
      (swapSplitSquare (P := restObj X) (fun θ ↦ restNat X θ) g h m)
      (swapSplit (restSplit X G H) m).hom (swapSplit (restSplit X G' H') m).hom := by
  unfold swapSplitSquare
  rw [swapSquare_restNat, swapSquare_restNat, swapSquare_restNat, swapSplit_restSplit,
    swapSplit_restSplit]
  exact squareComm_exchangeSplit X.obj.1 h g m

/-- The half-braiding with a composite of three endofunctors. -/
theorem restSplit_cocycle (G H K : LinearModuleEnd k A) (m : M) :
    (swapRegroup (P := restObj X) (fun θ ↦ restNat X θ) G H K m).hom ≫
        (swapSplit (restSplit X ((LinearModuleEnd.monoidal k A).tensorObj G H) K) m).hom ≫
        (K.1.map₂ (swapSplit (restSplit X G H) m).hom ≫ (K.1.mapComp _ _).hom) ▷
          (restBraid X K).hom.trans.app (H.1.obj (G.1.obj m)) =
      (swapSplit (restSplit X G ((LinearModuleEnd.monoidal k A).tensorObj H K)) m).hom ≫
        _ ◁ (swapSplit (restSplit X H K) (G.1.obj m)).hom ≫ (α_ _ _ _).inv := by
  have h := overId_of_readsOver (F := X.obj.1.toPseudofunctor)
    (readsOver_exchangeSquare_assocInv X.obj.1 K H G m)
  rw [swapSplit_restSplit, swapSplit_restSplit, swapSplit_restSplit, swapSplit_restSplit]
  unfold swapRegroup
  rw [swapSquare_restNat]
  exact core_cocycleCancel (Q := M) _
    (exchangeSplit X.obj.1 K ((OppEnd.monoidal k A).tensorObj H G) m)
    (K.1.map₂Iso (exchangeSplit X.obj.1 H G m))
    (exchangeSplit X.obj.1 ((OppEnd.monoidal k A).tensorObj K H) G m)
    (exchangeSplit X.obj.1 K H (G.1.obj m)) (K.1.mapComp _ _) h

/-- The half-braiding consists of equivalences. -/
theorem restTrans_isPseudonaturalEquivalence : (restTrans X).IsPseudonaturalEquivalence :=
  fun G => by
    obtain ⟨g, ⟨u⟩, ⟨c⟩⟩ := LinearModuleEnd.isEquivalence_of_app (restBraid X G) fun m => by
      obtain ⟨E, hE⟩ := X.obj.1.χ_isEquivalence (G, m)
      have hE' : E.hom = X.obj.1.χApp G m := hE
      exact ⟨E.inv, ⟨E.unit ≪≫ eqToIso (congrArg (· ≫ E.inv) hE')⟩,
        ⟨eqToIso (congrArg (E.inv ≫ ·) hE'.symm) ≪≫ E.counit⟩⟩
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit u c, rfl⟩

/-- **The half-braided endofunctor of a half-braiding over the commutant.** -/
def restHalfBraided : HalfBraided (LinearModuleEnd.monoidal k A) where
  obj := restObj X
  braiding := {
    braid := restTrans X
    isEquivalence := restTrans_isPseudonaturalEquivalence X
    monoidality := restSplit X
    monoidality_naturality := fun g h ↦ (swapSplit_square_iff (P := restObj X)
      (fun θ ↦ restNat X θ) (restSplit X) g h).2 fun m ↦ restSplit_naturality X g h m
    cocycle := fun G H K ↦ (swapSplit_cocycle_iff (P := restObj X)
      (fun θ ↦ restNat X θ) (restSplit X) G H K).2 fun m ↦ restSplit_cocycle X G H K m }

end FurtherNotions.FusionTwo

end
