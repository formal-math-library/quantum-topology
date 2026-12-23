/-
The axioms of a pointwise sum of module 2-functors.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSum.Cells

/-!
# The pointwise sum as a module 2-functor

The cells of the sum satisfy the equations of a module 2-functor since those of the summands do
and 2-morphisms out of a sum are determined on the summands.

* `HigherFusion.ModuleTwoFunctor.PointwiseSum.sumModule`: the module 2-functor.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.ModuleTwoFunctor.PointwiseSum

open Reduction

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {J : Type*}
  {F : J → ModuleTwoFunctor A B} (S : PointwiseSum F)

/-- The naturality cells of `χ` of the data. -/
theorem sumData_χNat {c c' : C} {m m' : M} (f : c ⟶ c') (x : m ⟶ m') :
    S.sumData.χNat f x = S.χNat f x := rfl

/-- The composition constraints of the pseudofunctor. -/
theorem sumFunctor_mapComp {a b c : M} (f : a ⟶ b) (g : b ⟶ c) :
    S.sumFunctor.mapComp f g = S.mapComp f g := rfl

/-- The summed associativity cells form a modification. -/
theorem ω_naturality {a b a' b' : C} {m m' : M} (f : a ⟶ a') (g : b ⟶ b') (x : m ⟶ m') :
    B.actHom (MC.tensorHom f g) (S.map x) ◁ (S.ω a' b' m').hom ≫
        (pasteNat (B.assocNat f g (S.map x))
          (pasteNat (B.actNat (idNat f) (S.sumData.χNat g x))
            (S.sumData.χNat f (A.actHom g x)))).hom =
      (pasteNat (S.sumData.χNat (MC.tensorHom f g) x)
          (S.sumFunctor.mapSquare (A.assocNat f g x))).hom ≫
        (S.ω a b m).hom ▷ S.map (A.actHom f (A.actHom g x)) := by
  have h := fun j => (F j).ω_naturality f g x
  simp only [Pseudofunctor.mapSquare, pasteNat, idNat, ActionData.actNat, ActionData.actComp,
    ActionData.actHomIso, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
    whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    sumData_χNat, sumFunctor_mapComp] at h ⊢
  refine S.eq_of_actSquareComm
    (σ := fun j => pasteNat (B.actNat (idNat (MC.tensorHom f g)).symm (S.sq x j))
      (pasteNat (S.χSq (MC.tensorObj a' b') m' j) (S.sq (A.assocApp a' b' m') j)))
    (σ₂ := fun j => pasteNat (pasteNat (B.assocIdNat a b (S.left m j))
      (pasteNat (B.actNat (idNat (𝟙 a)).symm (S.χSq b m j)) (S.χSq a (A.actObj b m) j)))
      (S.sq (A.actHom f (A.actHom g x)) j))
    (fun j => ?_) (fun j => ?_) h
  all_goals repeat' first
    | apply SquareComm.comp
    | apply SquareComm.whiskerLeft
    | apply SquareComm.whiskerRight
    | exact SquareComm.associator_hom _ _ _
    | exact SquareComm.associator_inv _ _ _
    | exact S.squareComm_χNat _ _ _
    | exact S.squareComm_ω _ _ _ _
    | exact S.squareComm_map₂ _ _
    | exact S.squareComm_mapComp _ _ _
    | exact SquareComm.inv _ _ (S.squareComm_mapComp _ _ _)
    | exact ActionData.face_mapComp B.toActionData _ _ _ _
    | exact SquareComm.inv _ _ (ActionData.face_mapComp B.toActionData _ _ _ _)
    | exact ActionData.face_assocNat B.toActionData _ _ _
    | apply ActionData.face_map₂ B.toActionData

/-- The summed unit cells form a modification. -/
theorem γ_naturality {m m' : M} (x : m ⟶ m') :
    B.actHom (𝟙 MC.tensorUnit.unit) (S.map x) ◁ (S.γ m').hom ≫
        (pasteNat (S.sumData.χNat (𝟙 MC.tensorUnit.unit) x)
          (S.sumFunctor.mapSquare (A.unitNat x))).hom =
      (B.unitNat (S.map x)).hom ≫ (S.γ m).hom ▷ S.map x := by
  have h := fun j => (F j).γ_naturality x
  simp only [Pseudofunctor.mapSquare, pasteNat,
    Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom,
    sumData_χNat, sumFunctor_mapComp] at h ⊢
  refine S.eq_of_actSquareComm
    (σ := fun j => pasteNat (B.actNat (idNat (𝟙 MC.tensorUnit.unit)).symm (S.sq x j))
      (B.unitNat (S.left m' j)))
    (σ₂ := fun j => pasteNat (pasteNat (S.χSq MC.tensorUnit.unit m j) (S.sq (A.unitApp m) j))
      (S.sq x j))
    (fun j => ?_) (fun j => ?_) h
  all_goals repeat' first
    | apply SquareComm.comp
    | apply SquareComm.whiskerLeft
    | apply SquareComm.whiskerRight
    | exact SquareComm.associator_hom _ _ _
    | exact SquareComm.associator_inv _ _ _
    | exact S.squareComm_χNat _ _ _
    | exact S.squareComm_γ _ _
    | exact S.squareComm_map₂ _ _
    | exact S.squareComm_mapComp _ _ _
    | exact SquareComm.inv _ _ (S.squareComm_mapComp _ _ _)
    | exact ActionData.face_unitNat B.toActionData _

-- The axiom is a composite of some forty cells, each summed in turn.
set_option maxHeartbeats 1600000 in
/-- The summed cells satisfy the equation at `(a, b, c, m)`. -/
theorem assoc_axiom : S.sumData.AssocAxiom S.ω := by
  intro a b c m
  have h := fun j => (F j).assoc_axiom a b c m
  simp only [ModuleTwoFunctorData.assocSource, ModuleTwoFunctorData.assocTarget,
    Pseudofunctor.mapComp₃, bicategoricalComp, BicategoricalCoherence.iso,
    ActionData.actComp, ActionData.actHomIso,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, whiskerLeftIso_inv,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom] at h ⊢
  refine S.eq_of_actSquareComm
    (σ := fun j => pasteNat (S.χSq (MC.tensorObj (MC.tensorObj a b) c) m j)
      (pasteNat (S.sq (A.actHom (MC.assocApp a b c) (𝟙 m)) j)
        (pasteNat (S.sq (A.assocApp a (MC.tensorObj b c) m) j)
          (S.sq (A.actHom (𝟙 a) (A.assocApp b c m)) j))))
    (σ₂ := fun j => pasteNat (B.assocIdNat (MC.tensorObj a b) c (S.left m j))
      (pasteNat (B.assocIdNat a b (B.actHom (𝟙 c) (S.left m j)))
        (pasteNat (B.actNat (idNat (𝟙 a)).symm (B.actNat (idNat (𝟙 b)).symm (S.χSq c m j)))
          (pasteNat (B.actNat (idNat (𝟙 a)).symm (S.χSq b (A.actObj c m) j))
            (S.χSq a (A.actObj b (A.actObj c m)) j)))))
    (fun j => ?_) (fun j => ?_) h
  all_goals repeat' first
    | apply SquareComm.comp
    | apply SquareComm.whiskerLeft
    | apply SquareComm.whiskerRight
    | exact SquareComm.refl _
    | exact SquareComm.associator_hom _ _ _
    | exact SquareComm.associator_inv _ _ _
    | exact SquareComm.inv _ _ (S.squareComm_χNat _ _ _)
    | exact S.squareComm_ω _ _ _ _
    | exact S.squareComm_map₂ _ _
    | exact S.squareComm_mapId _ _
    | exact S.squareComm_mapComp _ _ _
    | exact SquareComm.inv _ _ (S.squareComm_mapComp _ _ _)
    | exact ActionData.face_mapComp B.toActionData _ _ _ _
    | exact SquareComm.inv _ _ (ActionData.face_mapComp B.toActionData _ _ _ _)
    | exact ActionData.face_assocNat B.toActionData _ _ _
    | exact B.face_pentagonator _ _ _ _
    | apply ActionData.face_map₂ B.toActionData

/-- The summed cells satisfy the equation at `(a, I, m)`. -/
theorem unit_axiom : S.sumData.UnitAxiom S.ω S.γ := by
  intro a m
  have h := fun j => (F j).unit_axiom a m
  simp only [bicategoricalComp, BicategoricalCoherence.iso,
    ActionData.actComp, ActionData.actHomIso,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom] at h ⊢
  refine S.eq_of_actSquareComm
    (σ := fun j => pasteNat (pasteNat (S.χSq (MC.tensorObj a MC.tensorUnit.unit) m j)
      (S.sq (A.assocApp a MC.tensorUnit.unit m) j)) (S.sq (A.actHom (𝟙 a) (A.unitApp m)) j))
    (σ₂ := fun j => pasteNat (B.actNat (idNat (MC.tensorUnit.rApp a)).symm (idNat (S.left m j)))
      (S.χSq a m j))
    (fun j => ?_) (fun j => ?_) h
  all_goals repeat' first
    | apply SquareComm.comp
    | apply SquareComm.whiskerLeft
    | apply SquareComm.whiskerRight
    | exact SquareComm.refl _
    | exact SquareComm.associator_hom _ _ _
    | exact SquareComm.associator_inv _ _ _
    | exact SquareComm.inv _ _ (S.squareComm_χNat _ _ _)
    | exact S.squareComm_ω _ _ _ _
    | exact SquareComm.inv _ _ (S.squareComm_γ _ _)
    | exact S.squareComm_map₂ _ _
    | exact S.squareComm_mapId _ _
    | exact SquareComm.inv _ _ (S.squareComm_mapComp _ _ _)
    | exact SquareComm.inv _ _ (ActionData.face_mapComp B.toActionData _ _ _ _)
    | exact SquareComm.inv _ _ (B.face_mu _ _)
    | apply ActionData.face_map₂ B.toActionData

/-- **The module 2-functor through the sums.** -/
def sumModule : ModuleTwoFunctor A B where
  toModuleTwoFunctorData := S.sumData
  ω := S.ω
  ω_naturality := S.ω_naturality
  γ := S.γ
  γ_naturality := S.γ_naturality
  assoc_axiom := S.assoc_axiom
  unit_axiom := S.unit_axiom

end HigherFusion.ModuleTwoFunctor.PointwiseSum
