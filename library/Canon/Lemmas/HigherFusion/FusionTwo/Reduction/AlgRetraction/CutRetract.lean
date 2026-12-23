/-
The compatible part of a module transformation between module 2-functors into augmented objects.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.RegularModule
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.AlgRetraction.Cut
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.AlgRetraction.LiftComp
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.SplitModuleTransformation

/-!
# The compatible part of a module transformation

For module 2-functors `F`, `G` into augmented objects and a module transformation `θ` between
their composites with the forgetful one, the idempotents `cut` form a module modification of `θ`.
It splits through a module transformation of augmented objects `cutLift θ : F ⟶ G`.

## Main definitions and results

* `HigherFusion.Reduction.cutModification`: the idempotent.
* `HigherFusion.Reduction.cutLift`: the compatible part, with `cutLiftIn`, `cutLiftOut`.
-/

universe w₀ w v u w₂ v₂ u₂

open CategoryTheory Bicategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction

open ModuleTwoFunctor

/-- A sum over a one-element type, with the additive structure taken from the goal. -/
theorem sum_unit_eq {X : Type*} {inst : AddCommMonoid X} (f : Unit → X) {x : X} (h : f () = x) :
    @Finset.sum Unit X inst Finset.univ f = x :=
  (Fintype.sum_unique f).trans h

variable {k : Type w₀} [Field k] {M : Type u} [Bicategory.{w, v} M]
  {MC : MonoidalBicategory M} {a : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit} {μ : a ≫ a ⟶ a}
  {η : 𝟙 MC.tensorUnit.unit ⟶ a} {c₀ : 𝟙 MC.tensorUnit.unit ⟶ a ≫ a} {N : Type u₂}
  [Bicategory.{w₂, v₂} N] {A : ModuleTwoCategory MC N}
  {F G H : ModuleTwoFunctor A (algModule MC μ η)}
  (θ : F.comp (forgetModule MC μ η) ⟶ G.comp (forgetModule MC μ η))
  (φ : G.comp (forgetModule MC μ η) ⟶ H.comp (forgetModule MC μ η))

variable (c₀) in
/-- The idempotents `cut` at the components of a module transformation. -/
def cutModification : θ ⟶ θ :=
  ⟨Pseudofunctor.StrongTrans.Hom.of
    { app := fun m => cut MC c₀ (F.obj m) (G.obj m) (θ.trans.app m)
      naturality := fun {m m'} x => by
        change (F.map x).1 ◁ cut MC c₀ (F.obj m') (G.obj m') (θ.trans.app m') ≫
            (θ.trans.naturality x).hom =
          (θ.trans.naturality x).hom ≫
            cut MC c₀ (F.obj m) (G.obj m) (θ.trans.app m) ▷ (G.map x).1
        refine (congrArg (· ≫ _) (cut_comp_left MC c₀ (F.map x).2 _).symm).trans ?_
        refine Eq.trans ?_ (congrArg (_ ≫ ·) (cut_comp_right MC c₀ _ (G.map x).2))
        exact cut_natural MC c₀ (θ.trans.naturality x).hom },
    fun c m => by
      let mc := tensorAlg MC.toTensorAssociator μ η c (F.obj m)
      let nc := tensorAlg MC.toTensorAssociator μ η c (G.obj m)
      have hF : (endMonad MC.toTensorAssociator μ η).Mem mc (F.obj (A.actObj c m))
          (𝟙 _ ≫ (F.χApp c m).1) := TransMonad.mem_comp (TransMonad.mem_id mc) (F.χApp c m).2
      have hG : (endMonad MC.toTensorAssociator μ η).Mem nc (G.obj (A.actObj c m))
          (𝟙 _ ≫ (G.χApp c m).1) := TransMonad.mem_comp (TransMonad.mem_id nc) (G.χApp c m).2
      change (𝟙 mc.obj ≫ (F.χApp c m).1) ◁
            cut MC c₀ (F.obj (A.actObj c m)) (G.obj (A.actObj c m)) (θ.trans.app (A.actObj c m)) ≫
          (θ.comparison c m).hom =
        (θ.comparison c m).hom ≫
          MC.tensor.map₂ (f := 𝟙 c ×ₘ θ.trans.app m) (g := 𝟙 c ×ₘ θ.trans.app m)
            (𝟙 (𝟙 c) ×ₘ cut MC c₀ (F.obj m) (G.obj m) (θ.trans.app m)) ▷
              (𝟙 nc.obj ≫ (G.χApp c m).1)
      refine (congrArg (· ≫ _) (cut_comp_left MC c₀ hF _).symm).trans ?_
      refine Eq.trans ?_ (congrArg (_ ≫ ·)
        ((cut_comp_right MC c₀ (m := mc) (n := nc) _ hG).trans
          (congrArg (· ▷ _) (cut_tensorHom MC c₀ (𝟙 c) (θ.trans.app m)))))
      exact cut_natural MC c₀ (m := mc) (n := G.obj (A.actObj c m)) (θ.comparison c m).hom⟩

/-- Its components. -/
theorem cutModification_app (m : N) :
    (cutModification c₀ θ).1.as.app m = cut MC c₀ (F.obj m) (G.obj m) (θ.trans.app m) :=
  rfl

variable (hc₀ : IsCasimir μ η c₀) [∀ p q : M, Preadditive (p ⟶ q)]
  [∀ p q : M, Linear k (p ⟶ q)] [∀ p q : M, IsIdempotentComplete (p ⟶ q)]

include hc₀ in
omit [∀ p q : M, Preadditive (p ⟶ q)] in
/-- The idempotents split at every object through a compatible 1-morphism. -/
theorem exists_cut_splitting (m : N) :
    ∃ (q : (F.obj m).obj ⟶ (G.obj m).obj) (i : q ⟶ θ.trans.app m) (p : θ.trans.app m ⟶ q),
      i ≫ p = 𝟙 q ∧ p ≫ i = cut MC c₀ (F.obj m) (G.obj m) (θ.trans.app m) :=
  IsIdempotentComplete.idempotents_split (C := (F.obj m).obj ⟶ (G.obj m).obj) (θ.trans.app m)
    (cut MC c₀ (F.obj m) (G.obj m) (θ.trans.app m)) (cut_idem MC hc₀ _)

/-- A pointwise splitting of the idempotents. -/
def cutSplit : SplitData (fun _ : Unit => θ.trans) :=
  { e := fun _ _ => (cutModification c₀ θ).1
    q := fun m => (exists_cut_splitting θ hc₀ m).choose
    i := fun _ m => (exists_cut_splitting θ hc₀ m).choose_spec.choose
    p := fun _ m => (exists_cut_splitting θ hc₀ m).choose_spec.choose_spec.choose
    sum_eq := fun m => by
      exact sum_unit_eq _ (exists_cut_splitting θ hc₀ m).choose_spec.choose_spec.choose_spec.1
    e_app := fun _ _ m =>
      (exists_cut_splitting θ hc₀ m).choose_spec.choose_spec.choose_spec.2.symm }

variable [LocallyLinear k M] (hlin : MC.IsLinear k)

include hlin in
/-- The compatible part, before lifting. -/
def cutTransformation : F.comp (forgetModule MC μ η) ⟶ G.comp (forgetModule MC μ η) :=
  haveI := isLinear_regular k hlin
  (cutSplit θ hc₀).transformation k (θ := fun _ : Unit => θ)
    (fun _ _ => (cutModification c₀ θ).2)

/-- Its components are compatible. -/
theorem mem_cutTransformation (m : N) :
    (endMonad MC.toTensorAssociator μ η).Mem (F.obj m) (G.obj m)
      ((cutTransformation θ hc₀ hlin).trans.app m) :=
  mem_of_cut MC hc₀ ((cutSplit θ hc₀).i () m) ((cutSplit θ hc₀).p () m)
    ((Fintype.sum_unique _).symm.trans ((cutSplit θ hc₀).sum_eq m))
    ((cutSplit θ hc₀).e_app () () m).symm

/-- The compatible part of `θ`, a module transformation of augmented objects. -/
def cutLift : F ⟶ G :=
  liftForget (cutTransformation θ hc₀ hlin) (mem_cutTransformation θ hc₀ hlin)

/-- The module modification from the compatible part. -/
def cutLiftIn : cutTransformation θ hc₀ hlin ⟶ θ :=
  haveI := isLinear_regular k hlin
  (cutSplit θ hc₀).inclusion k (θ := fun _ : Unit => θ)
    (fun _ _ => (cutModification c₀ θ).2) ()

/-- The module modification onto the compatible part. -/
def cutLiftOut : θ ⟶ cutTransformation θ hc₀ hlin :=
  haveI := isLinear_regular k hlin
  (cutSplit θ hc₀).projection k (θ := fun _ : Unit => θ)
    (fun _ _ => (cutModification c₀ θ).2) ()

/-- They split the idempotent: one composite is it. -/
theorem cutLiftOut_cutLiftIn (m : N) :
    (cutLiftOut θ hc₀ hlin).1.as.app m ≫ (cutLiftIn θ hc₀ hlin).1.as.app m =
      cut MC c₀ (F.obj m) (G.obj m) (θ.trans.app m) :=
  ((cutSplit θ hc₀).e_app () () m).symm

/-- The other composite is the identity. -/
theorem cutLiftIn_cutLiftOut (m : N) :
    (cutLiftIn θ hc₀ hlin).1.as.app m ≫ (cutLiftOut θ hc₀ hlin).1.as.app m = 𝟙 _ :=
  (Fintype.sum_unique _).symm.trans ((cutSplit θ hc₀).sum_eq m)

variable {θ φ} (θF : F.comp (forgetModule MC μ η) ⟶ F.comp (forgetModule MC μ η))

/-- The composite of the compatible parts as a lift. -/
def cutLiftCompIso :
    cutLift θ hc₀ hlin ≫ cutLift φ hc₀ hlin ≅
      liftForget (cutTransformation θ hc₀ hlin ≫ cutTransformation φ hc₀ hlin)
        (fun m => TransMonad.mem_comp (mem_cutTransformation θ hc₀ hlin m)
          (mem_cutTransformation φ hc₀ hlin m)) :=
  liftForgetComp _ _ _

omit θF in
/-- A modification from an identity into a composite, cut down to the compatible parts. -/
def cutPairIn {ψ : G.comp (forgetModule MC μ η) ⟶ F.comp (forgetModule MC μ η)}
    (Γ : 𝟙 (F.comp (forgetModule MC μ η)) ⟶ θ ≫ ψ) :
    𝟙 F ⟶ cutLift θ hc₀ hlin ≫ cutLift ψ hc₀ hlin :=
  (liftForgetId fun m => TransMonad.mem_id (F.obj m)).inv ≫
    liftForgetModification _ (hθ' := fun m => TransMonad.mem_comp
      (mem_cutTransformation θ hc₀ hlin m) (mem_cutTransformation ψ hc₀ hlin m)) (Γ ≫ whiskerRightModification (cutLiftOut θ hc₀ hlin) ψ ≫
      whiskerLeftModification _ (cutLiftOut ψ hc₀ hlin)) ≫
    (cutLiftCompIso hc₀ hlin).inv

omit θF in
/-- A modification from a composite to an identity, restricted to the compatible parts. -/
def cutPairOut {ψ : G.comp (forgetModule MC μ η) ⟶ F.comp (forgetModule MC μ η)}
    (Δ : θ ≫ ψ ⟶ 𝟙 (F.comp (forgetModule MC μ η))) :
    cutLift θ hc₀ hlin ≫ cutLift ψ hc₀ hlin ⟶ 𝟙 F :=
  (cutLiftCompIso hc₀ hlin).hom ≫
    liftForgetModification _ (hθ' := fun m => TransMonad.mem_id (F.obj m)) (whiskerRightModification (cutLiftIn θ hc₀ hlin) _ ≫
      whiskerLeftModification θ (cutLiftIn ψ hc₀ hlin) ≫ Δ) ≫
    (liftForgetId fun m => TransMonad.mem_id (F.obj m)).hom

end HigherFusion.Reduction
