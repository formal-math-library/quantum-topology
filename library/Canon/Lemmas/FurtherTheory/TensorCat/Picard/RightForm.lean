/-
Finite semisimple left module categories as right ones over the monoidal opposite.
-/
import Canon.CategoryTheory.Monoidal.Module.SemisimpleCat
import Canon.Lemmas.TensorCat.Dual.MonoidalOppositeCat
import Canon.Lemmas.TensorCat.SemisimpleExact
import Canon.TensorCat.Picard.ModuleCat

/-!
# Finite semisimple module categories on the other side

Over a semisimple finite tensor category `C` an action on a finite semisimple category that is
bilinear on morphisms is right exact in each variable
(`TensorCat.SemisimpleModuleCat.isRightExactBilinear_of_actionLinear`), and the left module
categories are the right ones of `CategoryTheory.SemisimpleModuleCat` over the monoidal opposite
(`TensorCat.SemisimpleModuleCat.equivRight`).
-/

namespace TensorCat.SemisimpleModuleCat

open CategoryTheory MonoidalCategory Limits MonoidalLeftAction

universe w v u

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k}

/-- The action on a module category is bilinear on morphisms. -/
theorem actionLinear (M : SemisimpleModuleCat k C) : ActionLinear k C.carrier M.carrier where
  add_actionHomLeft {c c'} f g m := by
    have := (M.leftAction_bilinear.2 m).1
    exact ((curriedAction C.carrier M.carrier).flip.obj m).map_add
  actionHomRight_add c {m m'} f g := by
    have := (M.leftAction_bilinear.1 c).1
    exact ((curriedAction C.carrier M.carrier).obj c).map_add
  smul_actionHomLeft r {c c'} f m := by
    have := (M.leftAction_bilinear.2 m).1
    have := (M.leftAction_bilinear.2 m).2.1
    exact ((curriedAction C.carrier M.carrier).flip.obj m).map_smul r f
  actionHomRight_smul r c {m m'} f := by
    have := (M.leftAction_bilinear.1 c).1
    have := (M.leftAction_bilinear.1 c).2.1
    exact ((curriedAction C.carrier M.carrier).obj c).map_smul r f

/-- Over a semisimple category, an action on a finite semisimple category that is bilinear on
morphisms is right exact in each variable. -/
theorem isRightExactBilinear_of_actionLinear [IsSemisimple C.carrier] (M : Type u) [Category.{v} M]
    [Preadditive M] [Linear k M] [MonoidalLeftAction C.carrier M] [ActionLinear k C.carrier M]
    [IsFiniteAbelian k M] [IsSemisimple M] :
    IsRightExactBilinear k (curriedAction C.carrier M) := by
  have := C.isFiniteAbelian
  refine ⟨fun c => ?_, fun m => ?_⟩
  · have : ((curriedAction C.carrier M).obj c).Additive :=
      ⟨fun {_ _ f g} => ActionLinear.actionHomRight_add (k := k) c f g⟩
    exact ⟨this, ⟨fun {_ _} f r => ActionLinear.actionHomRight_smul r c f⟩,
      preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k _⟩
  · have : ((curriedAction C.carrier M).flip.obj m).Additive :=
      ⟨fun {_ _ f g} => ActionLinear.add_actionHomLeft (k := k) f g m⟩
    exact ⟨this, ⟨fun {_ _} f r => ActionLinear.smul_actionHomLeft r f m⟩,
      preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k _⟩

/-- The right action `m ⊙ᵣ x = x ⊙ₗ m` of the monoidal opposite is bilinear when the left action
is. -/
theorem isLinearRightAction_mop (M : Type u) [Category.{v} M] [Preadditive M] [Linear k M]
    [MonoidalLeftAction C.carrier M] (h : ActionLinear k C.carrier M) :
    letI : MonoidalRightAction C.mop.carrier M :=
      MonoidalRightAction.monoidalOppositeRightAction C.carrier M
    IsLinearRightAction k C.mop.carrier M :=
  letI := mopPreadditiveStructure C.carrier
  letI := mopLinearStructure C.carrier k
  have := unmopFunctor_additive C.carrier
  have := unmopFunctor_linear C.carrier k
  letI : MonoidalRightAction C.mop.carrier M :=
    MonoidalRightAction.monoidalOppositeRightAction C.carrier M
  { add_actionHomLeft f g a := h.actionHomRight_add a.unmop f g
    smul_actionHomLeft r _ _ f a := h.actionHomRight_smul r a.unmop f
    actionHomRight_add m _ _ f g :=
      (congrArg (· ⊵ₗ m) (unmopFunctor C.carrier).map_add).trans
        (h.add_actionHomLeft f.unmop g.unmop m)
    actionHomRight_smul r m _ _ f :=
      (congrArg (· ⊵ₗ m) ((unmopFunctor C.carrier).map_smul r f)).trans
        (h.smul_actionHomLeft r f.unmop m) }

/-- The left action `x ⊙ₗ m = m ⊙ᵣ x` that a right action of the monoidal opposite gives is
bilinear when the right action is. -/
theorem actionLinear_mop (M : Type u) [Category.{v} M] [Preadditive M] [Linear k M]
    [MonoidalRightAction C.carrierᴹᵒᵖ M]
    (h : letI : MonoidalRightAction C.mop.carrier M := ‹MonoidalRightAction C.carrierᴹᵒᵖ M›
      IsLinearRightAction k C.mop.carrier M) :
    letI := MonoidalLeftAction.leftActionOfMonoidalOppositeRightAction C.carrier M
    ActionLinear k C.carrier M :=
  letI := mopPreadditiveStructure C.carrier
  letI := mopLinearStructure C.carrier k
  have := mopFunctor_additive C.carrier
  have := mopFunctor_linear C.carrier k
  letI := MonoidalLeftAction.leftActionOfMonoidalOppositeRightAction C.carrier M
  { add_actionHomLeft f g m :=
      (congrArg (MonoidalRightAction.actionHomRight m) (mopFunctor C.carrier).map_add).trans
        (h.actionHomRight_add m f.mop g.mop)
    actionHomRight_add c _ _ f g := h.add_actionHomLeft f g (.mop c)
    smul_actionHomLeft r _ _ f m :=
      (congrArg (MonoidalRightAction.actionHomRight m) ((mopFunctor C.carrier).map_smul r f)).trans
        (h.actionHomRight_smul r m f.mop)
    actionHomRight_smul r c _ _ f := h.smul_actionHomLeft r f (.mop c) }

/-- Over a semisimple category, the finite semisimple left module categories are the right ones
over the monoidal opposite, with `m ⊙ᵣ x = x ⊙ₗ m`. -/
def equivRight [IsSemisimple C.carrier] :
    SemisimpleModuleCat k C ≃ CategoryTheory.SemisimpleModuleCat.{v, u} k C.mop.carrier where
  toFun M :=
    letI : MonoidalRightAction C.mop.carrier M.carrier :=
      MonoidalRightAction.monoidalOppositeRightAction C.carrier M.carrier
    { carrier := M.carrier
      isFiniteAbelian := M.isFiniteAbelian
      isSemisimple := M.isSemisimple
      isLinearRightAction := isLinearRightAction_mop M.carrier M.actionLinear }
  invFun N :=
    letI : MonoidalRightAction C.carrierᴹᵒᵖ N.carrier := N.action
    letI := MonoidalLeftAction.leftActionOfMonoidalOppositeRightAction C.carrier N.carrier
    have := actionLinear_mop N.carrier N.isLinearRightAction
    { carrier := N.carrier
      isFiniteAbelian := N.isFiniteAbelian
      isSemisimple := N.isSemisimple
      leftAction_bilinear := isRightExactBilinear_of_actionLinear N.carrier }
  left_inv _ := rfl
  right_inv _ := rfl

end TensorCat.SemisimpleModuleCat
