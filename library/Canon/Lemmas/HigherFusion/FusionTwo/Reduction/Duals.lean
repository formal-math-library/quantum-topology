/-
Duals in the dual of a module with a free retraction.
-/
import Canon.Lemmas.Bicategory.Monoidal.DualPairAdjoints
import Canon.Lemmas.HigherFusion.FusionTwo.DualCondensate
import Canon.Lemmas.HigherFusion.FusionTwo.Module.LinearComposite
import Canon.Lemmas.HigherFusion.FusionTwo.RegularModule
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.BiadjointDual
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.DualFusion
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.RegularBiadjoint
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.UnitExtension

/-!
# Duals in the dual

Let a module 2-category over a monoidal 2-category `C` with duals have a free retraction whose
free and forgetting 2-functors are biadjoint. An endofunctor that forgets, tensors with an object
of `C` and frees again has a dual, the three steps being biadjoint. Every endofunctor is a
condensate of one of these, tested at the unit, so every endofunctor has duals.

* `HigherFusion.Reduction.FreeRetraction.exists_dualPair_through`: the endofunctors through the
  regular module.
* `HigherFusion.Reduction.FreeRetraction.exists_dualPairs_linearEnd`: all endofunctors.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction.FreeRetraction

open ModuleTwoFunctor ModuleTwoCategory MonoidalBicategory

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u₁}
  [Bicategory.{w₁, v₁} C] [∀ a b : C, Preadditive (a ⟶ b)]
  [∀ a b : C, CategoryTheory.Linear k (a ⟶ b)] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, CategoryTheory.Linear k (a ⟶ b)] [LocallyLinear k M]
  {A : ModuleTwoCategory MC M} [A.IsLinear k] (R : FreeRetraction k A)
  (hlin : MC.IsLinear k) (hC : ∀ {a b : C} (f : a ⟶ b), HasAdjoints f)
  (hr : HasAdjoints R.retr)
  (hu : ∃ u : ModuleTwoFunctor.id (regular MC) ⟶ R.free.comp R.forget,
    IsBiadjunction (F := R.free) (G := R.forget) u R.retr)

omit [IsAlgClosed k] [CharZero k] [LocallyLinear k M] [A.IsLinear k] in
include hlin in
/-- Forgetting, tensoring and freeing again is linear. -/
theorem isLinear_through (x : C) :
    (R.forget.comp (((regular MC).freeFunctor x).comp R.free)).toPseudofunctor.IsLinear k :=
  have := isLinear_regular k hlin
  isLinear_comp k R.forget_isLinear
    (isLinear_comp k ((regular MC).freeFunctor_isLinear x k) R.free_isLinear)

omit [IsAlgClosed k] [CharZero k] [LocallyLinear k M] [A.IsLinear k] in
include hlin hC hr hu in
/-- **An endofunctor through the regular module and a dualisable object has a right dual.** -/
theorem exists_dualPair_through (P : MC.DualPair) :
    ∃ Q : (LinearModuleEnd.monoidal k A).DualPair,
      Q.left = ⟨R.forget.comp (((regular MC).freeFunctor P.left).comp R.free),
        R.isLinear_through hlin P.left⟩ := by
  obtain ⟨u, h⟩ := hu
  obtain ⟨-, u₀, ⟨adju⟩⟩ := hasAdjoints_of_app_unit u (hC _) fun g => exists_app_unit_iso g
  obtain ⟨-, r₀, ⟨adjr⟩⟩ := id hr
  obtain ⟨η, ε, hP⟩ := exists_isBiadjunction_freeFunctor P
  have := isLinear_regular k hlin
  have hlinR : ((R.forget.comp ((regular MC).freeFunctor P.right)).comp
      R.free).toPseudofunctor.IsLinear k :=
    isLinear_comp k (isLinear_comp k R.forget_isLinear
      ((regular MC).freeFunctor_isLinear P.right k)) R.free_isLinear
  obtain ⟨Q, hQ, -⟩ := LinearModuleEnd.exists_dualPair_of_isBiadjunction
    ⟨R.forget.comp (((regular MC).freeFunctor P.left).comp R.free),
      R.isLinear_through hlin P.left⟩ ⟨_, hlinR⟩ _ _
    (((h.reverse adju adjr).comp hP).comp h)
  exact ⟨Q, hQ⟩

include R hlin hC hr hu in
/-- **Every endofunctor in the dual has a right and a left dual.** -/
theorem exists_dualPairs_linearEnd (hdual : ∀ x : C, ∃ P : MC.DualPair, P.left = x)
    (hM : IsFiniteSemisimpleTwoCategory M k) (hs : HasAdjoints R.sect) (X : LinearModuleEnd k A) :
    (∃ P : (LinearModuleEnd.monoidal k A).DualPair, P.left = X) ∧
      ∃ P : (LinearModuleEnd.monoidal k A).DualPair, P.right = X := by
  have hext : ∀ (F G : ModuleTwoFunctor (regular MC) A)
      (g : F.obj MC.tensorUnit.unit ⟶ G.obj MC.tensorUnit.unit),
      ∃ φ : F ⟶ G, Nonempty (φ.trans.app MC.tensorUnit.unit ≅ g) :=
    fun _ _ g => exists_app_unit_iso g
  have hD := R.isLinear_monoidal hM.isFiniteSemisimple
  have := R.locallyLinear_linearEnd hM.isFiniteSemisimple
  have hB := R.isFiniteSemisimpleTwoCategory_linearEnd hM hs hr
  have hleft : ∀ Y : LinearModuleEnd k A,
      ∃ P : (LinearModuleEnd.monoidal k A).DualPair, P.left = Y := by
    intro Y
    let I := MC.tensorUnit.unit
    let F := R.free
    let U := R.forget
    let a := Y.1.obj (F.obj I)
    let x := U.obj a
    obtain ⟨P, hP⟩ := hdual x
    let Rx := (regular MC).freeFunctor x
    let s : a ⟶ F.obj x := R.sect.trans.app a
    let t : F.obj x ⟶ a := R.retr.trans.app a
    let r : Retract (𝟙 a) (s ≫ t) :=
      ⟨R.incl.1.as.app a, R.proj.1.as.app a, congrArg (fun Γ => Γ.1.as.app a) R.incl_proj⟩
    -- the value at the unit is a condensate of that of the composite through `x`
    obtain ⟨α, ⟨iα⟩⟩ := hext (F.comp Y.1) (Rx.comp F) (s ≫ F.map (MC.lInv x))
    obtain ⟨β, ⟨iβ⟩⟩ := hext (Rx.comp F) (F.comp Y.1) (F.map (MC.tensorUnit.lApp x) ≫ t)
    let e : s ≫ t ≅ α.trans.app I ≫ β.trans.app I :=
      whiskerRightIso ((ρ_ s).symm ≪≫ whiskerLeftIso s ((F.mapId x).symm ≪≫
        F.map₂Iso (MC.lInvHomId x).symm ≪≫ F.mapComp _ _) ≪≫ (α_ _ _ _).symm) t ≪≫ α_ _ _ _ ≪≫
        whiskerRightIso iα.symm _ ≪≫ whiskerLeftIso _ iβ.symm
    let Φ := HigherFusion.ModuleTwoFunctor.evalFunctor (F.comp Y.1) (F.comp Y.1) I
    let r' : Retract (Φ.obj (𝟙 (F.comp Y.1))) (Φ.obj (α ≫ β)) := r.trans (Retract.ofIso e)
    let r₀ : Retract (𝟙 (F.comp Y.1)) (α ≫ β) :=
      ⟨Φ.preimage r'.i, Φ.preimage r'.r, Φ.map_injective (by
        rw [Φ.map_comp, Φ.map_preimage, Φ.map_preimage, r'.retract, Φ.map_id])⟩
    let pα : U.comp (F.comp Y.1) ⟶ U.comp (Rx.comp F) := preTransformation U α
    let pβ : U.comp (Rx.comp F) ⟶ U.comp (F.comp Y.1) := preTransformation U β
    let r₁ : Retract (𝟙 (U.comp (F.comp Y.1))) (pα ≫ pβ) :=
      (Retract.ofIso (preWhiskerIdIso U (F.comp Y.1)).symm).trans
        ((r₀.map (preFunctor U (F.comp Y.1) (F.comp Y.1))).trans
          (Retract.ofIso (preWhiskerCompIso U α β)))
    let σ : Y.1 ⟶ U.comp (F.comp Y.1) := R.sectTo Y.1
    let τ : U.comp (F.comp Y.1) ⟶ Y.1 := R.retrFrom Y.1
    let r₂ : Retract (𝟙 Y.1) ((σ ≫ pα) ≫ pβ ≫ τ) :=
      (⟨R.unitIncl Y.1, R.unitProj Y.1, R.unitIncl_unitProj Y.1⟩ : Retract (𝟙 Y.1) (σ ≫ τ)).trans
        ((Retract.ofIso (whiskerLeftIso σ (λ_ τ).symm)).trans
          (((r₁.map (postcomp _ τ)).map (precomp _ σ)).trans
            (Retract.ofIso (whiskerLeftIso σ (α_ pα pβ τ) ≪≫ (α_ σ pα (pβ ≫ τ)).symm))))
    let Z : LinearModuleEnd k A := ⟨U.comp (Rx.comp F), R.isLinear_through hlin x⟩
    let ι : Y ⟶ Z := InducedBicategory.mkHom (σ ≫ pα)
    let π : Z ⟶ Y := InducedBicategory.mkHom (pβ ≫ τ)
    obtain ⟨Q, hQ⟩ := R.exists_dualPair_through hlin hC hr hu P
    have hQ' : Q.left = Z := (fun y (hy : P.left = y) =>
      show Q.left = ⟨_, R.isLinear_through hlin y⟩ by subst hy; exact hQ) x hP
    suffices H : ∀ W : LinearModuleEnd k A, Q.left = W → ∀ (ι : Y ⟶ W) (π : W ⟶ Y),
        Retract (𝟙 Y) (ι ≫ π) → ∃ P : (LinearModuleEnd.monoidal k A).DualPair, P.left = Y from
      H Z hQ' ι π ⟨InducedBicategory.mkHom₂ r₂.i, InducedBicategory.mkHom₂ r₂.r,
        InducedBicategory.hom₂_ext r₂.retract⟩
    rintro W rfl ι π h
    exact exists_dualPair_of_retract hD hB Q ι π h
  refine ⟨hleft X, ?_⟩
  obtain ⟨P, rfl⟩ := hleft X
  obtain ⟨Q, -, hQ⟩ := P.exists_reverse_of_hasAdjoints hB.hasAdjoints
  exact ⟨Q, hQ⟩

end HigherFusion.Reduction.FreeRetraction

end
