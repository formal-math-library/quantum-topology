/-
Condensates of dualisable objects are dualisable.
-/
import Canon.Lemmas.Bicategory.Monoidal.CuspEquivalence
import Canon.Lemmas.HigherFusion.FusionTwo.CoveredIdentity
import Canon.Lemmas.HigherFusion.FusionTwo.InternalDual

/-!
# Condensates of dualisable objects

Let `M` be a finite semisimple linear monoidal 2-category and `(Z, W)` a dual pair. If the identity
of `X` is a retract of a composite `X ⟶ Z ⟶ X`, then `X` has a right dual, its internal dual `R`.
Composing a coevaluation into `R ⊗ Z` with the evaluation of `R` is bijective on isomorphism
classes, hence fully faithful; by adjunction it is then fully faithful on the coevaluations into
`R ⊗ X` that come from `Z`, so the idempotent that cuts out the identity of `X` lifts. Several dual
pairs may be used together.

* `HigherFusion.coevRightPath`: every 1-morphism
  `I ⟶ R ⊗ L` is the coevaluation followed by its right composite.
* `HigherFusion.exists_dualPair_of_cover`: objects covered by dualisable objects are dualisable.
* `HigherFusion.exists_dualPair_of_retract`: condensates of dualisable objects are dualisable.
-/

universe w w' v u

open CategoryTheory Bicategory Limits MonoidalBicategory
open scoped CategoryTheory.Prod

noncomputable section

namespace HigherFusion

variable {B : Type u} [Bicategory.{w', v} B] (M : MonoidalBicategory B)

/-- Evaluating a coevaluation, as a functor on the coevaluations. -/
abbrev cuspFunctor {X R : B} (ev : M.tensorObj X R ⟶ M.tensorUnit.unit) (Y : B) :
    (M.tensorUnit.unit ⟶ M.tensorObj R Y) ⥤ (X ⟶ Y) :=
  tensorLeftFunctor M (𝟙 X) _ _ ⋙
    postcomp _ (M.assocInvApp X R Y ≫ M.tensorHom ev (𝟙 Y) ≫ M.tensorUnit.lApp Y) ⋙
    precomp _ (M.rInv X)

/-- Evaluating the coevaluation followed by `g` is the mate of `(1 ⊗ g) ≫ ev`. -/
def cuspFunctorCoev {X R Z W : B} (ev : M.tensorObj X R ⟶ M.tensorUnit.unit)
    (coev : M.tensorUnit.unit ⟶ M.tensorObj W Z) (g : W ⟶ R) :
    (cuspFunctor M ev Z).obj (coev ≫ M.tensorHom g (𝟙 Z)) ≅
      M.leftPath (M.tensorHom (𝟙 X) g ≫ ev) coev :=
  whiskerLeftIso (M.rInv X) (whiskerRightIso (M.compLeftId X coev (M.tensorHom g (𝟙 Z))).symm _)
      ≪⊗≫
    whiskerLeftIso (M.rInv X ≫ M.tensorHom (𝟙 X) coev) (whiskerRightIso
      (M.assocInvNat (𝟙 X) g (𝟙 Z)) (M.tensorHom ev (𝟙 Z) ≫ M.tensorUnit.lApp Z)) ≪⊗≫
    whiskerLeftIso (M.rInv X ≫ M.tensorHom (𝟙 X) coev ≫ M.assocInvApp X W Z) (whiskerRightIso
      (M.compRightId (M.tensorHom (𝟙 X) g) ev Z) (M.tensorUnit.lApp Z)) ≪⊗≫ Iso.refl _

/-- A 1-morphism into the left object is the mate of its pairing with the evaluation. -/
def leftPathPairing (P : M.DualPair) {X : B} (h : X ⟶ P.left) :
    M.leftPath (M.tensorHom h (𝟙 P.right) ≫ P.ev) P.coev ≅ h :=
  (leftMateIso M P h).symm

/-- Every 1-morphism into `R ⊗ L` is the coevaluation followed by its right composite. -/
def coevRightPath (P : M.DualPair) {R : B} (c : M.tensorUnit.unit ⟶ M.tensorObj R P.left) :
    c ≅ P.coev ≫ M.tensorHom (M.rightPath P.ev c) (𝟙 P.left) :=
  (ρ_ c).symm ≪≫
    whiskerLeftIso c ((M.tensorIdIso R P.left).symm ≪≫
      M.tensorHomIso (Iso.refl (𝟙 R)) P.cuspLeft.symm ≪≫ M.idTensorPath R (M.rInv P.left)
          (M.tensorHom (𝟙 P.left) P.coev)
          (M.assocInvApp P.left P.right P.left) (M.tensorHom P.ev (𝟙 P.left))
          (M.tensorUnit.lApp P.left)) ≪⊗≫
    whiskerLeftIso c (whiskerRightIso (rightUnitInvTensor M R P.left)
      (M.tensorHom (𝟙 R) (M.tensorHom (𝟙 P.left) P.coev) ≫
        M.tensorHom (𝟙 R) (M.assocInvApp P.left P.right P.left) ≫
        M.tensorHom (𝟙 R) (M.tensorHom P.ev (𝟙 P.left)) ≫
        M.tensorHom (𝟙 R) (M.tensorUnit.lApp P.left))) ≪⊗≫
    whiskerLeftIso (c ≫ M.rInv (M.tensorObj R P.left)) (whiskerRightIso
      ((M.assocNat (𝟙 R) (𝟙 P.left) P.coev).symm ≪≫
        whiskerRightIso (M.tensorHomIso (M.tensorIdIso R P.left) (Iso.refl P.coev))
          (M.assocApp R P.left (M.tensorObj P.right P.left)))
      (M.tensorHom (𝟙 R) (M.assocInvApp P.left P.right P.left) ≫
        M.tensorHom (𝟙 R) (M.tensorHom P.ev (𝟙 P.left)) ≫
        M.tensorHom (𝟙 R) (M.tensorUnit.lApp P.left))) ≪⊗≫
    whiskerRightIso (rInvNat M c)
      (M.tensorHom (𝟙 (M.tensorObj R P.left)) P.coev ≫
        M.assocApp R P.left (M.tensorObj P.right P.left) ≫
        M.tensorHom (𝟙 R) (M.assocInvApp P.left P.right P.left) ≫
        M.tensorHom (𝟙 R) (M.tensorHom P.ev (𝟙 P.left)) ≫
        M.tensorHom (𝟙 R) (M.tensorUnit.lApp P.left)) ≪⊗≫
    whiskerLeftIso (M.rInv M.tensorUnit.unit) (whiskerRightIso
      (M.interchange c P.coev ≪≫ (M.interchange' c P.coev).symm)
      (M.assocApp R P.left (M.tensorObj P.right P.left) ≫
        M.tensorHom (𝟙 R) (M.assocInvApp P.left P.right P.left) ≫
        M.tensorHom (𝟙 R) (M.tensorHom P.ev (𝟙 P.left)) ≫
        M.tensorHom (𝟙 R) (M.tensorUnit.lApp P.left))) ≪⊗≫
    whiskerRightIso (show M.rInv M.tensorUnit.unit ≫ M.tensorHom (𝟙 M.tensorUnit.unit) P.coev ≅
        P.coev ≫ M.lInv (M.tensorObj P.right P.left) from
      whiskerRightIso M.unitorInvComparison.symm _ ≪≫ (lInvNat M P.coev).symm)
      (M.tensorHom c (𝟙 (M.tensorObj P.right P.left)) ≫
        M.assocApp R P.left (M.tensorObj P.right P.left) ≫
        M.tensorHom (𝟙 R) (M.assocInvApp P.left P.right P.left) ≫
        M.tensorHom (𝟙 R) (M.tensorHom P.ev (𝟙 P.left)) ≫
        M.tensorHom (𝟙 R) (M.tensorUnit.lApp P.left)) ≪⊗≫
    whiskerLeftIso (P.coev ≫ M.lInv (M.tensorObj P.right P.left) ≫
        M.tensorHom c (𝟙 (M.tensorObj P.right P.left)))
      (whiskerRightIso (assocPentagon M R P.left P.right P.left)
        (M.tensorHom (𝟙 R) (M.tensorHom P.ev (𝟙 P.left)) ≫
          M.tensorHom (𝟙 R) (M.tensorUnit.lApp P.left))) ≪⊗≫
    whiskerLeftIso (P.coev ≫ M.lInv (M.tensorObj P.right P.left)) (whiskerRightIso
      (whiskerRightIso (M.tensorHomIso (Iso.refl c) (M.tensorIdIso P.right P.left).symm)
          (M.assocInvApp (M.tensorObj R P.left) P.right P.left) ≪≫
        M.assocInvNat c (𝟙 P.right) (𝟙 P.left))
      (M.tensorHom (M.assocApp R P.left P.right) (𝟙 P.left) ≫
        M.assocApp R (M.tensorObj P.left P.right) P.left ≫
        M.tensorHom (𝟙 R) (M.tensorHom P.ev (𝟙 P.left)) ≫
        M.tensorHom (𝟙 R) (M.tensorUnit.lApp P.left))) ≪⊗≫
    whiskerLeftIso P.coev (whiskerRightIso
      (whiskerRightIso (leftUnitInvTensor M P.right P.left).symm
          (M.assocInvApp M.tensorUnit.unit P.right P.left) ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso _ (M.assocHomInvId M.tensorUnit.unit P.right P.left) ≪≫ ρ_ _)
      (M.tensorHom (M.tensorHom c (𝟙 P.right)) (𝟙 P.left) ≫
        M.tensorHom (M.assocApp R P.left P.right) (𝟙 P.left) ≫
        M.assocApp R (M.tensorObj P.left P.right) P.left ≫
        M.tensorHom (𝟙 R) (M.tensorHom P.ev (𝟙 P.left)) ≫
        M.tensorHom (𝟙 R) (M.tensorUnit.lApp P.left))) ≪⊗≫
    whiskerLeftIso (P.coev ≫ M.tensorHom (M.lInv P.right) (𝟙 P.left) ≫
        M.tensorHom (M.tensorHom c (𝟙 P.right)) (𝟙 P.left) ≫
        M.tensorHom (M.assocApp R P.left P.right) (𝟙 P.left))
      (whiskerRightIso (M.assocNat (𝟙 R) P.ev (𝟙 P.left)).symm
        (M.tensorHom (𝟙 R) (M.tensorUnit.lApp P.left))) ≪⊗≫
    whiskerLeftIso (P.coev ≫ M.tensorHom (M.lInv P.right) (𝟙 P.left) ≫
        M.tensorHom (M.tensorHom c (𝟙 P.right)) (𝟙 P.left) ≫
        M.tensorHom (M.assocApp R P.left P.right) (𝟙 P.left) ≫
        M.tensorHom (M.tensorHom (𝟙 R) P.ev) (𝟙 P.left))
      (M.twoUnitors.middleApp R P.left) ≪⊗≫
    whiskerLeftIso P.coev (M.pathTensorId (M.lInv P.right) (M.tensorHom c (𝟙 P.right))
      (M.assocApp R P.left P.right) (M.tensorHom (𝟙 R) P.ev)
      (M.tensorUnit.rApp R) P.left).symm

variable [∀ a b : B, Preadditive (a ⟶ b)] {k : Type w} [Field k]
  [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B] {M} (hM : M.IsLinear k)

include hM

omit [LocallyLinear k B] in
/-- Tensoring on the left is linear on 2-morphisms. -/
theorem tensorLeftFunctor_linear {a b : B} (f : a ⟶ b) (X Y : B) :
    (tensorLeftFunctor M f X Y).Linear k where
  map_smul {g g'} θ r := by
    have := tensorLeftFunctor_additive hM f X Y
    have h := hM.map₂_add_smul_right (𝟙 f) (0 : g ⟶ g') θ r
    have h0 : M.tensorHom₂ (𝟙 f) (0 : g ⟶ g') = 0 := (tensorLeftFunctor M f X Y).map_zero g g'
    rw [zero_add, h0, zero_add] at h
    exact h

/-- Evaluation of coevaluations is additive. -/
theorem cuspFunctor_additive {X R : B} (ev : M.tensorObj X R ⟶ M.tensorUnit.unit) (Y : B) :
    (cuspFunctor M ev Y).Additive := by
  have := tensorLeftFunctor_additive hM (𝟙 X) M.tensorUnit.unit (M.tensorObj R Y)
  have := postcomp_additive k (M.tensorObj X M.tensorUnit.unit)
    (M.assocInvApp X R Y ≫ M.tensorHom ev (𝟙 Y) ≫ M.tensorUnit.lApp Y)
  have := precomp_additive k Y (M.rInv X)
  infer_instance

/-- Evaluation of coevaluations is linear. -/
theorem cuspFunctor_linear {X R : B} (ev : M.tensorObj X R ⟶ M.tensorUnit.unit) (Y : B) :
    (cuspFunctor M ev Y).Linear k := by
  have := cuspFunctor_additive hM ev Y
  have := tensorLeftFunctor_linear hM (𝟙 X) M.tensorUnit.unit (M.tensorObj R Y)
  refine ⟨fun {c c'} θ r => ?_⟩
  change M.rInv X ◁ ((tensorLeftFunctor M (𝟙 X) _ _).map (r • θ) ▷ _) =
    r • (M.rInv X ◁ ((tensorLeftFunctor M (𝟙 X) _ _).map θ ▷ _))
  rw [Functor.map_smul, LocallyLinear.smul_whiskerRight, LocallyLinear.whiskerLeft_smul]
  rfl

variable [IsAlgClosed k] [CharZero k] (hB : IsFiniteSemisimpleTwoCategory B k)

include hB

/-- **An object which is covered by objects with right duals has a right dual.** The identity of `X`
is a sum of endomorphisms which factor through composites `X ⟶ Z ⟶ X`. -/
theorem exists_dualPair_of_cover {X : B} {J : Type*} [Fintype J] (P : J → M.DualPair)
    (ι : ∀ j, X ⟶ (P j).left) (π : ∀ j, (P j).left ⟶ X) (s : ∀ j, 𝟙 X ⟶ ι j ≫ π j)
    (r : ∀ j, ι j ≫ π j ⟶ 𝟙 X) (h : ∑ j, s j ≫ r j = 𝟙 (𝟙 X)) :
    ∃ Q : M.DualPair, Q.left = X := by
  obtain ⟨R, ev, hsurj, hinj⟩ := exists_internalDual hM hB X
  obtain ⟨c, ⟨α⟩⟩ := exists_lift_of_cover hB (tensorLeftPseudofunctor_locallyLinear hM R)
    (cuspFunctor M ev) (cuspFunctor_additive hM ev) (cuspFunctor_linear hM ev)
    (M.leftPathComp ev) (fun j => (P j).left) (fun j c c' ⟨i⟩ => by
      obtain ⟨q⟩ := hinj _ (M.rightPath (P j).ev c) (M.rightPath (P j).ev c')
        ⟨M.mixedExchange (P j).ev ev c M.unitorComparison ≪≫
          whiskerRightIso (M.tensorHomIso i (Iso.refl _)) (P j).ev ≪≫
          (M.mixedExchange (P j).ev ev c' M.unitorComparison).symm⟩
      exact ⟨coevRightPath M (P j) c ≪≫ whiskerLeftIso _ (M.tensorHomIso q (Iso.refl _)) ≪≫
        (coevRightPath M (P j) c').symm⟩) (fun j f => by
      obtain ⟨g, ⟨i⟩⟩ := hsurj _ (M.tensorHom f (𝟙 (P j).right) ≫ (P j).ev)
      exact ⟨(P j).coev ≫ M.tensorHom g (𝟙 (P j).left), ⟨cuspFunctorCoev M ev (P j).coev g ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso
          (M.tensorHomIso i (Iso.refl _)) _))) ≪≫ leftPathPairing M (P j) f⟩⟩) ι π s r h
  obtain ⟨β⟩ := M.nonempty_rightCusp_iso ev c M.unitorComparison α
    fun g ⟨j⟩ => hinj R g (𝟙 R)
      ⟨j ≪≫ (λ_ ev).symm ≪≫ whiskerRightIso (M.tensorIdIso X R).symm ev⟩
  exact ⟨⟨X, R, ev, c, α, β⟩, rfl⟩

/-- **A condensate of an object with a right dual has a right dual.** -/
theorem exists_dualPair_of_retract (P : M.DualPair) {X : B} (ι : X ⟶ P.left) (π : P.left ⟶ X)
    (h : Retract (𝟙 X) (ι ≫ π)) : ∃ Q : M.DualPair, Q.left = X :=
  exists_dualPair_of_cover hM hB (fun _ : Unit => P) (fun _ => ι) (fun _ => π) (fun _ => h.i)
    (fun _ => h.r) (by simp)

end HigherFusion

end
