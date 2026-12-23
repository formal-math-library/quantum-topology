import Canon.LanglandsStatement.HeckeActionOperad
import Mathlib.Data.Fintype.EquivFin

/-!
# Operations of Hecke actions, one scalar first

An operation of Hecke actions factors through the tuple in which the scalars over one scalar of
the output are replaced by it: first only these scalars are multiplied, then everything else.

## Main results

* `LanglandsTheory.HeckeSteps.firstScalar_comp_secondScalar`: the composite is the operation.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement

noncomputable section

namespace LanglandsTheory.HeckeSteps

variable {X Y : HeckeActionOperad.{w}} (f : X ⟶ Y) (s : Fin Y.scalars.card)

/-- The scalars in the middle: the product and the other scalars. -/
abbrev ScalarSet : Type :=
  {o : Option (Fin X.scalars.card) // ∀ a, o = some a → f.scalars a ≠ MarkedPos.elem s}

/-- An enumeration of the scalars in the middle. -/
def scalarEquiv : Fin (Fintype.card (ScalarSet f s)) ≃ ScalarSet f s :=
  (Fintype.equivFin _).symm

/-- The scalar in the middle under a scalar. -/
def toScalar (a : Fin X.scalars.card) : ScalarSet f s :=
  if h : f.scalars a = MarkedPos.elem s then ⟨none, fun _ h => nomatch h⟩
  else ⟨some a, fun _ e => Option.some_injective _ e ▸ h⟩

/-- The tuple in the middle. -/
def scalarMiddle : HeckeActionOperad.{w} where
  points := X.points
  scalars := MarkedFin.of (Fintype.card (ScalarSet f s))
  size := X.size

/-- The first step: only the scalars over the given one are multiplied. -/
def firstScalar : X ⟶ scalarMiddle f s :=
  { HeckeActionOperad.Hom.id X with
    scalars := fun a => MarkedPos.elem ((scalarEquiv f s).symm (toScalar f s a)) }

/-- The scalar of the output at a scalar in the middle. -/
def secondScalarOf : Option (Fin X.scalars.card) → MarkedPos Unit Y.scalars.card
  | none => MarkedPos.elem s
  | some a => f.scalars a

/-- The second step: everything else. -/
def secondScalar : scalarMiddle f s ⟶ Y :=
  { f with scalars := fun j => secondScalarOf f s (scalarEquiv f s j).1 }

/-- **The operation is the composite of the two steps.** -/
theorem firstScalar_comp_secondScalar : firstScalar f s ≫ secondScalar f s = f := by
  have h := HeckeActionOperad.Hom.id_comp f
  refine HeckeActionOperad.Hom.ext_of ?_ ?_ (fun a => ?_) ?_ fun a a' => ?_
  · have e := congrArg HeckeActionOperad.Hom.points h
    exact e
  · funext a
    change secondScalarOf f s (scalarEquiv f s ((scalarEquiv f s).symm (toScalar f s a))).1 = _
    rw [Equiv.apply_symm_apply]
    by_cases ha : f.scalars a = MarkedPos.elem s
    · rw [toScalar, dif_pos ha]
      exact ha.symm
    · rw [toScalar, dif_neg ha]
      rfl
  · exact congrFun (congrArg HeckeActionOperad.Hom.act h) a
  · have e := congrArg HeckeActionOperad.Hom.label h
    exact e
  · exact Iff.of_eq (congrFun (congrFun (congrArg HeckeActionOperad.Hom.before h) a) a')

end LanglandsTheory.HeckeSteps
