import Canon.CategoryTheory.Bicategory.Monad.SeparableMonad
import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.Completion
import Canon.TensorCat.SeparableAlgebra
import Mathlib.CategoryTheory.Bicategory.SingleObj

/-!
# Separable algebras of the Drinfeld centre

An algebra of the Drinfeld centre of a monoidal category is called separable when its
multiplication has a section in the category itself, not in the centre, that is a map of bimodules.
This says that the underlying algebra is separable, and also that it is a separable monad on the
one object of the category seen as a bicategory.

## Main results

* `Published2.Links.CentralAlgebra.isSeparable_iff_isSeparableAlgebra`: the underlying algebra.
* `Published2.Links.CentralAlgebra.isSeparable_iff_isSeparableMonad`: the monad.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj
open scoped Obj

namespace Published2.Links.CentralAlgebra

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **A separable central algebra is one whose underlying algebra is separable**: the two notions
agree along the forgetful functor of the Drinfeld centre. -/
theorem isSeparable_iff_isSeparableAlgebra (A : Center C) [MonObj A] :
    Canon.CentralAlgebra.IsSeparable A ↔
      TensorCat.IsSeparableAlgebra ((Center.forget C).obj A) := by
  have hμ : μ[(Center.forget C).obj A] = Canon.CentralAlgebra.mul A := Category.id_comp _
  refine exists_congr fun s => and_congr ?_ (and_congr ?_ ?_) <;> rw [hμ]
  · rfl
  · exact eq_comm
  · exact eq_comm

/-- An algebra of a monoidal category is a monad on the one object of the category seen as a
bicategory. -/
@[instance_reducible]
def monadOfAlgebra (X : C) [MonObj X] :
    @MonObj (MonoidalSingleObj.star C ⟶ MonoidalSingleObj.star C) _
      (instMonoidalCategoryHom (MonoidalSingleObj.star C)) X :=
  @MonObj.mk _ _ (instMonoidalCategoryHom (MonoidalSingleObj.star C)) X η[X] μ[X]
    (MonObj.one_mul X) (MonObj.mul_one X) (MonObj.mul_assoc X)

/-- **A separable algebra of a monoidal category is a separable monad** on the one object of the
category seen as a bicategory. -/
theorem isSeparableAlgebra_iff_isSeparableMonad (X : C) [MonObj X] :
    TensorCat.IsSeparableAlgebra X ↔
      letI := monadOfAlgebra X
      Bicategory.IsSeparableMonad (a := MonoidalSingleObj.star C) X :=
  exists_congr fun _ => ⟨fun ⟨h, hl, hr⟩ => ⟨hl.symm, hr.symm, h⟩,
    fun ⟨hl, hr, h⟩ => ⟨h, hl.symm, hr.symm⟩⟩

/-- **A central algebra is separable exactly when its underlying algebra is a separable monad** on
the one object of the category seen as a bicategory. -/
theorem isSeparable_iff_isSeparableMonad (A : Center C) [MonObj A] :
    Canon.CentralAlgebra.IsSeparable A ↔
      letI := monadOfAlgebra ((Center.forget C).obj A)
      Bicategory.IsSeparableMonad (a := MonoidalSingleObj.star C) ((Center.forget C).obj A) :=
  (isSeparable_iff_isSeparableAlgebra A).trans (isSeparableAlgebra_iff_isSeparableMonad _)

end Published2.Links.CentralAlgebra
