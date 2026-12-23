import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.InternalHom.Rigid
import Canon.Lemmas.Ostrik.InternalHom
import Canon.Other.Proofs.Lemmas.Category.InternalEnd.Basic
import Canon.TensorCat.InternalHomOperations
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Evaluation, composition and lineators of internal Homs given by a right adjoint

Let a monoidal category `A` act on a category `N`, and let `U` be right adjoint to the action on an
object `g` of `N`.  A proof in the library gives the objects `U n` an evaluation, an action of
`U g`, a unit and lineators.  They are the official operations of internal Homs, and the structure
maps of the official module functor `Hom(g, -)`.

## Main results

* `comparison_ev`, `comparison_act`, `comparison_one`: the three operations.
* `rightAdjointUniq_tau`: the lineators.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat Canon.InternalEnd
open Functor.LaxLeftLinear

noncomputable section

namespace Published3.Links.InternalEndOperations

variable {A : Type*} [Category A] [MonoidalCategory A] {N : Type*} [Category N]
  [MonoidalLeftAction A N] {g : N} {U : N ⥤ A} (adj : actionRight A g ⊣ U)

section Operations

variable (h : ∀ M₁ M₂ : N, InternalHom A M₁ M₂)

/-- An internal Hom out of `g` is the value of the right adjoint. -/
def comparison (n : N) : (h g n).obj ≅ U.obj n where
  hom := transpose adj (h g n).ev
  inv := (h g n).homEquiv _ (ev adj n)
  hom_inv_id := (h g n).hom_ext_ev (by simp [InternalHom.homEquiv_actionHomLeft_comp_ev])
  inv_hom_id := Canon.InternalEnd.ext adj (by simp [InternalHom.homEquiv_actionHomLeft_comp_ev])

/-- **The evaluation.** -/
@[reassoc]
theorem comparison_ev (n : N) :
    (comparison adj h n).hom ⊵ₗ g ≫ ev adj n = (InternalHom.operations h).1 g n :=
  transpose_ev adj _

/-- **The composition.** -/
theorem comparison_act (n : N) :
    ((comparison adj h n).hom ⊗ₘ (comparison adj h g).hom) ≫ act adj n =
      (InternalHom.operations h).2.1 g g n ≫ (comparison adj h n).hom := by
  refine Canon.InternalEnd.ext adj ?_
  have h1 := InternalHom.comp_ev (h g g) (h g n) (h g n)
  rw [comp_actionHomLeft, comp_actionHomLeft, Category.assoc, Category.assoc, comparison_ev, act_ev,
    tensorHom_def', comp_actionHomLeft, whiskerRight_actionHomLeft, whiskerLeft_actionHomLeft]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← action_exchange_assoc, comparison_ev, ← actionHomRight_comp_assoc, comparison_ev]
  exact h1.symm

/-- **The unit.** -/
theorem comparison_one :
    (InternalHom.operations h).2.2 g ≫ (comparison adj h g).hom = one adj := by
  refine Canon.InternalEnd.ext adj ?_
  rw [comp_actionHomLeft, Category.assoc, comparison_ev, one_ev]
  exact (h g g).unit_ev

end Operations

/-- **The lineators.** -/
theorem rightAdjointUniq_tau [HasInternalHom A N] [RightRigidCategory A] (c : A) (n : N) :
    letI := internalHomFunctorLeftLinear A g
    μₗ (internalHomFunctor A g) c n ≫
        ((internalHomAdjunction A g).rightAdjointUniq adj).hom.app (c ⊙ₗ n) =
      c ◁ ((internalHomAdjunction A g).rightAdjointUniq adj).hom.app n ≫ tau adj c n := by
  have he (n : N) : ((internalHomAdjunction A g).rightAdjointUniq adj).hom.app n ⊵ₗ g ≫ ev adj n =
      internalHomEv A g n := Adjunction.rightAdjointUniq_hom_app_counit _ adj n
  have hμ : μₗ (internalHomFunctor A g) c n ⊵ₗ g ≫ internalHomEv A g (c ⊙ₗ n) =
      (αₗ c ((internalHomFunctor A g).obj n) g).hom ≫ c ⊴ₗ internalHomEv A g n :=
    ((internalHomAdjunction A g).homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)
  refine Canon.InternalEnd.ext adj ?_
  rw [comp_actionHomLeft, comp_actionHomLeft, Category.assoc, Category.assoc, he, tau_ev,
    whiskerLeft_actionHomLeft]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← actionHomRight_comp, he]
  exact hμ

end Published3.Links.InternalEndOperations

end
