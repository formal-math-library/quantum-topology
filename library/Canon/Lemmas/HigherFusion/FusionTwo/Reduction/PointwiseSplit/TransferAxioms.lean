/-
The axioms of the module 2-functor of a pointwise split monad.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSplit.TransferCells

/-!
# The module 2-functor of a pointwise split monad

The descended cells satisfy the equations of a module 2-functor, since those of `F` do and
descended 2-morphisms are unique.

* `HigherFusion.ModuleTwoFunctor.PointwiseSplitting.splitModule`: the module 2-functor.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.ModuleTwoFunctor.PointwiseSplitting

open Reduction

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {F : ModuleTwoFunctor A B}
  {P : F ⟶ F} {μ : P ≫ P ⟶ P} {η : 𝟙 F ⟶ P} (S : PointwiseSplitting P μ η)
  [∀ a b : N, IsIdempotentComplete (a ⟶ b)]

/-- The naturality cells of `χ` of the data. -/
theorem splitData_χNat {c c' : C} {m m' : M} (f : c ⟶ c') (x : m ⟶ m') :
    S.splitData.χNat f x = S.χNat f x := rfl

/-- The composition constraints of the pseudofunctor. -/
theorem splitFunctor_mapComp {a b c : M} (f : a ⟶ b) (g : b ⟶ c) :
    S.splitFunctor.mapComp f g = S.mapComp f g := rfl

/-- The descended associativity cells form a modification. -/
theorem ω_naturality {a b a' b' : C} {m m' : M} (f : a ⟶ a') (g : b ⟶ b') (x : m ⟶ m') :
    B.actHom (MC.tensorHom f g) (S.map x) ◁ (S.ω a' b' m').hom ≫
        (pasteNat (B.assocNat f g (S.map x))
          (pasteNat (B.actNat (idNat f) (S.splitData.χNat g x))
            (S.splitData.χNat f (A.actHom g x)))).hom =
      (pasteNat (S.splitData.χNat (MC.tensorHom f g) x)
          (S.splitFunctor.mapSquare (A.assocNat f g x))).hom ≫
        (S.ω a b m).hom ▷ S.map (A.actHom f (A.actHom g x)) := by
  have h := F.ω_naturality f g x
  simp only [Pseudofunctor.mapSquare, pasteNat, idNat, ActionData.actNat, ActionData.actComp,
    ActionData.actHomIso, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
    whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    splitData_χNat, splitFunctor_mapComp] at h ⊢
  refine S.eq_of_actSquareComm
    (σ := pasteNat (B.actNat (idNat (MC.tensorHom f g)).symm (S.sq x))
      (pasteNat (S.χSq (MC.tensorObj a' b') m') (S.sq (A.assocApp a' b' m'))))
    (σ₂ := pasteNat (pasteNat (B.assocIdNat a b (S.left m))
      (pasteNat (B.actNat (idNat (𝟙 a)).symm (S.χSq b m)) (S.χSq a (A.actObj b m))))
      (S.sq (A.actHom f (A.actHom g x))))
    ?_ ?_ h
  all_goals repeat' first
    | apply SquareComm.comp
    | apply SquareComm.whiskerLeft
    | apply SquareComm.whiskerRight
    | exact SquareComm.associator_hom _ _ _
    | exact SquareComm.associator_inv _ _ _
    | exact S.squareComm_χNat _ _
    | exact S.squareComm_ω _ _ _
    | exact S.squareComm_map₂ _
    | exact S.squareComm_mapComp _ _
    | exact SquareComm.inv _ _ (S.squareComm_mapComp _ _)
    | exact ActionData.face_mapComp B.toActionData _ _ _ _
    | exact SquareComm.inv _ _ (ActionData.face_mapComp B.toActionData _ _ _ _)
    | exact ActionData.face_assocNat B.toActionData _ _ _
    | apply ActionData.face_map₂ B.toActionData

/-- The descended unit cells form a modification. -/
theorem γ_naturality {m m' : M} (x : m ⟶ m') :
    B.actHom (𝟙 MC.tensorUnit.unit) (S.map x) ◁ (S.γ m').hom ≫
        (pasteNat (S.splitData.χNat (𝟙 MC.tensorUnit.unit) x)
          (S.splitFunctor.mapSquare (A.unitNat x))).hom =
      (B.unitNat (S.map x)).hom ≫ (S.γ m).hom ▷ S.map x := by
  have h := F.γ_naturality x
  simp only [Pseudofunctor.mapSquare, pasteNat,
    Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom,
    splitData_χNat, splitFunctor_mapComp] at h ⊢
  refine S.eq_of_actSquareComm
    (σ := pasteNat (B.actNat (idNat (𝟙 MC.tensorUnit.unit)).symm (S.sq x)) (B.unitNat (S.left m')))
    (σ₂ := pasteNat (pasteNat (S.χSq MC.tensorUnit.unit m) (S.sq (A.unitApp m))) (S.sq x))
    ?_ ?_ h
  all_goals repeat' first
    | apply SquareComm.comp
    | apply SquareComm.whiskerLeft
    | apply SquareComm.whiskerRight
    | exact SquareComm.associator_hom _ _ _
    | exact SquareComm.associator_inv _ _ _
    | exact S.squareComm_χNat _ _
    | exact S.squareComm_γ _
    | exact S.squareComm_map₂ _
    | exact S.squareComm_mapComp _ _
    | exact SquareComm.inv _ _ (S.squareComm_mapComp _ _)
    | exact ActionData.face_unitNat B.toActionData _

-- The axiom is a composite of some forty cells, each descended in turn.
set_option maxHeartbeats 1600000 in
/-- The descended cells satisfy the equation at `(a, b, c, m)`. -/
theorem assoc_axiom : S.splitData.AssocAxiom S.ω := by
  intro a b c m
  have h := F.assoc_axiom a b c m
  simp only [ModuleTwoFunctorData.assocSource, ModuleTwoFunctorData.assocTarget,
    Pseudofunctor.mapComp₃, bicategoricalComp, BicategoricalCoherence.iso,
    ActionData.actComp, ActionData.actHomIso,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, whiskerLeftIso_inv,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom] at h ⊢
  refine S.eq_of_actSquareComm
    (σ := pasteNat (S.χSq (MC.tensorObj (MC.tensorObj a b) c) m)
      (pasteNat (S.sq (A.actHom (MC.assocApp a b c) (𝟙 m)))
        (pasteNat (S.sq (A.assocApp a (MC.tensorObj b c) m))
          (S.sq (A.actHom (𝟙 a) (A.assocApp b c m))))))
    (σ₂ := pasteNat (B.assocIdNat (MC.tensorObj a b) c (S.left m))
      (pasteNat (B.assocIdNat a b (B.actHom (𝟙 c) (S.left m)))
        (pasteNat (B.actNat (idNat (𝟙 a)).symm (B.actNat (idNat (𝟙 b)).symm (S.χSq c m)))
          (pasteNat (B.actNat (idNat (𝟙 a)).symm (S.χSq b (A.actObj c m)))
            (S.χSq a (A.actObj b (A.actObj c m)))))))
    ?_ ?_ h
  all_goals repeat' first
    | apply SquareComm.comp
    | apply SquareComm.whiskerLeft
    | apply SquareComm.whiskerRight
    | exact SquareComm.refl _
    | exact SquareComm.associator_hom _ _ _
    | exact SquareComm.associator_inv _ _ _
    | exact SquareComm.inv _ _ (S.squareComm_χNat _ _)
    | exact S.squareComm_ω _ _ _
    | exact S.squareComm_map₂ _
    | exact S.squareComm_mapId _
    | exact S.squareComm_mapComp _ _
    | exact SquareComm.inv _ _ (S.squareComm_mapComp _ _)
    | exact ActionData.face_mapComp B.toActionData _ _ _ _
    | exact SquareComm.inv _ _ (ActionData.face_mapComp B.toActionData _ _ _ _)
    | exact ActionData.face_assocNat B.toActionData _ _ _
    | exact B.face_pentagonator _ _ _ _
    | apply ActionData.face_map₂ B.toActionData

/-- The descended cells satisfy the equation at `(a, I, m)`. -/
theorem unit_axiom : S.splitData.UnitAxiom S.ω S.γ := by
  intro a m
  have h := F.unit_axiom a m
  simp only [bicategoricalComp, BicategoricalCoherence.iso,
    ActionData.actComp, ActionData.actHomIso,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom] at h ⊢
  refine S.eq_of_actSquareComm
    (σ := pasteNat (pasteNat (S.χSq (MC.tensorObj a MC.tensorUnit.unit) m)
      (S.sq (A.assocApp a MC.tensorUnit.unit m))) (S.sq (A.actHom (𝟙 a) (A.unitApp m))))
    (σ₂ := pasteNat (B.actNat (idNat (MC.tensorUnit.rApp a)).symm (idNat (S.left m)))
      (S.χSq a m))
    ?_ ?_ h
  all_goals repeat' first
    | apply SquareComm.comp
    | apply SquareComm.whiskerLeft
    | apply SquareComm.whiskerRight
    | exact SquareComm.refl _
    | exact SquareComm.associator_hom _ _ _
    | exact SquareComm.associator_inv _ _ _
    | exact SquareComm.inv _ _ (S.squareComm_χNat _ _)
    | exact S.squareComm_ω _ _ _
    | exact SquareComm.inv _ _ (S.squareComm_γ _)
    | exact S.squareComm_map₂ _
    | exact S.squareComm_mapId _
    | exact SquareComm.inv _ _ (S.squareComm_mapComp _ _)
    | exact SquareComm.inv _ _ (ActionData.face_mapComp B.toActionData _ _ _ _)
    | exact SquareComm.inv _ _ (B.face_mu _ _)
    | apply ActionData.face_map₂ B.toActionData

/-- **The module 2-functor through the splitting objects.** -/
def splitModule : ModuleTwoFunctor A B where
  toModuleTwoFunctorData := S.splitData
  ω := S.ω
  ω_naturality := S.ω_naturality
  γ := S.γ
  γ_naturality := S.γ_naturality
  assoc_axiom := S.assoc_axiom
  unit_axiom := S.unit_axiom

end HigherFusion.ModuleTwoFunctor.PointwiseSplitting
