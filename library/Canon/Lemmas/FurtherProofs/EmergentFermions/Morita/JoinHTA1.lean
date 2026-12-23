/-
Joining two actions over the endofunctors satisfies the first axiom of a monoidal homomorphism.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaHexagon.JoinReadings
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.HTA1
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.JoinNatural

/-!
# (HTA1) for joining two actions over the endofunctors

The action of a monoidal 2-category on a module `M`, as a monoidal homomorphism to the endofunctors
of `M` as a module over the endofunctors of `M`, satisfies (HTA1): read at an object this is the
associahedron between the cells that join three actions.

* `FurtherProofs.EmergentFermions.joinPass_hta1`: the law.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion HigherFusion.Reduction
open HigherFusion.LinearModuleEnd (cellApp)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

open TensorComparison

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {a b c : Q}

/-- An identity after a 2-morphism is dropped. -/
theorem core_dropIdentity {f f' : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c} (x : f ⟶ f')
    (r : f' ≫ g ⟶ h) : (x ▷ g ≫ f' ◁ 𝟙 g) ≫ r = x ▷ g ≫ r := by
  simp

/-- An identity before a 2-morphism is dropped. -/
theorem core_dropIdentity_left {f : a ⟶ b} {g g' : b ⟶ c} {h : a ⟶ c} {i : f ⟶ f} (hi : i = 𝟙 f)
    {t t' : g ⟶ g'} (ht : t = t') (r : f ≫ g' ⟶ h) :
    (i ▷ g ≫ f ◁ t) ≫ r = f ◁ t' ≫ r := by
  subst hi ht
  simp

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M]

variable (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [A.IsLinear k]

/-- Joining at an associator and an identity, read at an object. -/
theorem reads_pairShift (a b c d : C) (m : M) :
    Reads (cellApp k (evalModule k A)
        ((χNat (S := MC.toTensorAssociator)
            (S' := (OppEnd.monoidal k (evalModule k A)).toTensorAssociator)
            (pairPassEquivalence k A).hom (MC.assocApp a b c) (𝟙 d)).inv ≫
          ((OppEnd.monoidal k (evalModule k A)).tensorHomIso (Iso.refl _)
            ((comm k A).mapId d)).hom ▷ pairPass k A (MC.tensorObj a (MC.tensorObj b c)) d) m)
      (readComp (Iso.refl _) (Iso.refl _))
      (readComp (OppEnd.readRight k (evalModule k A) ((comm k A).map (MC.assocApp a b c))
        ((comm k A).obj d) m) (Iso.refl _))
      (joinShift A a b c d m).hom := by
  have h := core_shiftReads (Q := M) (e := Iso.refl _) (e' := Iso.refl _)
    (SquareComm.refl (joinNat A (MC.assocApp a b c) (𝟙 d) m))
    (cellApp k (evalModule k A) ((OppEnd.monoidal k (evalModule k A)).tensorHomIso (Iso.refl
      ((comm k A).map (MC.assocApp a b c))) ((comm k A).mapId d)).hom m)
    (OppEnd.readRight k (evalModule k A) ((comm k A).map (MC.assocApp a b c)) ((comm k A).obj d) m)
  refine h.of_eq rfl ?_
  rw [← core_joinShift, ← core_splitNat_inner]
  refine congrArg (fun t => _ ≫ t ▷ _) ?_
  exact (congrArg (fun t => (((A.actBy _).map₂ t ▷ _ ≫ _ ◁ 𝟙 _) ≫ _))
    (curryPseudo_act_mapId_app A d m)).trans (core_dropIdentity (Q := M) _ _)

/-- Joining at an identity and an associator, read at an object. -/
theorem reads_pairSlide (a b c d : C) (m : M) :
    Reads (cellApp k (evalModule k A)
        ((χNat (S := MC.toTensorAssociator)
            (S' := (OppEnd.monoidal k (evalModule k A)).toTensorAssociator)
            (pairPassEquivalence k A).hom (𝟙 a) (MC.assocApp b c d)).inv ≫
          ((OppEnd.monoidal k (evalModule k A)).tensorHomIso ((comm k A).mapId a)
            (Iso.refl _)).hom ▷ pairPass k A a (MC.tensorObj b (MC.tensorObj c d))) m)
      (readComp (Iso.refl _) (Iso.refl _))
      (readComp (OppEnd.readLeft k (evalModule k A) ((comm k A).obj a)
        ((comm k A).map (MC.assocApp b c d)) m) (Iso.refl _))
      (joinSlide A a b c d m).hom := by
  have h := core_shiftReads (Q := M) (e := Iso.refl _) (e' := Iso.refl _)
    (SquareComm.refl (joinNat A (𝟙 a) (MC.assocApp b c d) m))
    (cellApp k (evalModule k A) ((OppEnd.monoidal k (evalModule k A)).tensorHomIso
      ((comm k A).mapId a) (Iso.refl ((comm k A).map (MC.assocApp b c d)))).hom m)
    (OppEnd.readLeft k (evalModule k A) ((comm k A).obj a) ((comm k A).map (MC.assocApp b c d)) m)
  refine h.of_eq rfl ?_
  rw [← core_joinSlide, ← core_splitNat_outer]
  refine congrArg (fun t => _ ≫ t ▷ _) ?_
  exact core_dropIdentity_left (Q := M) ((A.actBy a).map₂_id _) (curryPseudo_act_mapId_app A a _) _

/-- **(HTA1) for joining two actions over the endofunctors.** -/
theorem joinPass_hta1 : HTA1 (pairPassEquivalence k A).hom (joinPass k A) MC.pentagonator
    (OppEnd.monoidal k (evalModule k A)).pentagonator := by
  intro a b c d
  exact OppEnd.hta1_of_readings k (evalModule k A) (pairPassEquivalence k A).hom MC.pentagonator
    (joinPass k A) (fun x y n => actInvApp A x y n) (fun _ _ _ => Iso.refl _)
    (fun x y z n => joinCell A x y z n)
    (fun x y z n => core_readsUnitor (reads_joinPass k A x y z n)) a b c d
    (fun m => (joinShift A a b c d m).hom) (reads_pairShift k A a b c d)
    (fun m => (joinSlide A a b c d m).hom) (reads_pairSlide k A a b c d)
    (fun m => (joinPentagon A a b c d m).hom) (fun m => core_readsRefl rfl)
    (fun m => (FarTopology.Fusion.joinPass A a b (actInvApp A c d m)).hom)
    (fun m => core_transReads rfl (Iso.refl _))
    (fun m => joinCell_associahedron A a b c d m)

end FurtherProofs.EmergentFermions

end
