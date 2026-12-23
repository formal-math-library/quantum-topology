/-
The category of finite orders with a least element.
-/
import Canon.InfinityCat.SplitSimplicialObject
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

/-!
# The category `Δ₋∞`

Forgetting that the least element is kept is right adjoint to adjoining one, and the order with
one element is initial.

## Main results

* `InfinityCat.BotDelta.adjunction`
* `InfinityCat.BotDelta.isInitialAugmentation`
-/

universe u

open CategoryTheory Simplicial Opposite Limits

namespace InfinityCat

namespace BotDelta

/-- The functor that forgets that the least element is preserved. -/
def forget : BotDelta.{u} ⥤ DeltaN.{u} 1 where
  obj := toDeltaN
  map f := f.1

/-- A map that preserves the least element out of an order with a new least element is the same
as a monotone map out of the old order. -/
def homEquiv (X : DeltaN.{u} 1) (Y : BotDelta.{u}) :
    (addBot.obj X ⟶ Y) ≃ (X ⟶ forget.obj Y) where
  toFun f k := SimplexCategory.Hom.mk ((f.1 k).toOrderHom.comp
    ⟨Fin.succ, fun _ _ h => Fin.succ_le_succ_iff.2 h⟩)
  invFun g := ⟨fun k => SimplexCategory.Hom.mk
    { toFun := Fin.cases 0 fun i => (g k).toOrderHom i
      monotone' := by
        intro i j hij
        induction i using Fin.cases with
        | zero => exact Fin.zero_le _
        | succ i =>
          induction j using Fin.cases with
          | zero => exact absurd hij (not_le.2 (Fin.succ_pos i))
          | succ j => exact (g k).toOrderHom.monotone (Fin.succ_le_succ_iff.1 hij) }, rfl⟩
  left_inv f := Subtype.ext (funext fun k => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun i => by
      obtain rfl := Subsingleton.elim k 0
      induction i using Fin.cases with
      | zero => exact f.2.symm
      | succ i => rfl)))
  right_inv g := funext fun k => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)

/-- Adjoining a least element is left adjoint to forgetting it. -/
def adjunction : addBot.{u} ⊣ forget.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := homEquiv
      homEquiv_naturality_left_symm := fun f g => Subtype.ext (funext fun k =>
        SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
          (funext fun i => by induction i using Fin.cases <;> rfl)))
      homEquiv_naturality_right := fun f g => rfl }

/-- The order with one element: the index of the augmentation. -/
def augmentation : BotDelta.{u} := ULift.up fun _ => ⦋0⦌

/-- The order with one element is initial. -/
def isInitialAugmentation : IsInitial augmentation.{u} :=
  IsInitial.ofUniqueHom
    (fun Y => ⟨fun k => SimplexCategory.Hom.mk ⟨fun _ => 0, fun _ _ _ => le_rfl⟩, rfl⟩)
    (fun Y f => Subtype.ext (funext fun k => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun i => by
        obtain rfl := Subsingleton.elim k 0
        obtain rfl : i = 0 := Fin.ext (by have := i.isLt; change (i : ℕ) < 1 at this; simpa using this)
        exact f.2))))

end BotDelta

end InfinityCat
