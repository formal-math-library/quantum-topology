import Canon.Lemmas.Links3.Proofs.Category.InternalEndOperations
import Canon.Lemmas.TensorCat.ModuleAdjoint.RightAction
import Canon.Other.Proofs.Lemmas.Category.LoopedAction.InternalEnd
import Mathlib.CategoryTheory.Monoidal.Action.End

/-!
# Internal morphisms out of an object for a right action

A right action of a monoidal category `A` is a left action of its monoidal opposite.  Let `G` be
right adjoint to acting on an object `O`.  A proof in the library gives `G` lineators and lets `G O`
act on every `G P`.  These are the official structure maps and compositions of internal Homs for the
left action.

## Main results

* `actOn_mop`: the compositions.
* `tau_mop`, `tauIso_mop`: the lineators.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite TensorCat Canon
open Functor.LaxLeftLinear

noncomputable section

namespace Published3.Links.RightActionEnd

variable {A : Type*} [Category A] [MonoidalCategory A] {E : Type*} [Category E]

attribute [local instance] endofunctorMonoidalCategory

/-- The left action of the monoidal opposite that a right action gives. -/
@[instance_reducible]
def leftAction (act : A ⥤ E ⥤ E) [act.Monoidal] : MonoidalLeftAction Aᴹᵒᵖ E :=
  letI := MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor act
  monoidalOppositeLeftAction A E

variable {act : A ⥤ E ⥤ E} [act.Monoidal] {O : E} {G : E ⥤ A} (adj : act.flip.obj O ⊣ G)

/-- The right adjoint, for the left action of the monoidal opposite. -/
def mopAdj : letI := leftAction act
    actionRight Aᴹᵒᵖ O ⊣ G ⋙ mopFunctor A :=
  (mopEquiv A).symm.toAdjunction.comp adj

/-- The two evaluations agree. -/
theorem ev_mopAdj (P : E) : letI := leftAction act
    InternalEnd.ev (mopAdj adj) P = RightActionEnd.ev adj P := by
  let := leftAction act
  have h : InternalEnd.ev (mopAdj adj) P =
      (act.map (𝟙 (G.obj P))).app O ≫ RightActionEnd.ev adj P := by
    simp only [InternalEnd.ev, mopAdj, Adjunction.comp_counit_app]
    rfl
  simpa using h

/-- The two lineators agree. -/
theorem tau_mopAdj (P : E) (c : A) : letI := leftAction act
    InternalEnd.tau (mopAdj adj) (mop c) P = (RightActionEnd.tau adj P c).mop := by
  let := leftAction act
  refine InternalEnd.ext (mopAdj adj) ?_
  rw [InternalEnd.tau_ev, ev_mopAdj, ev_mopAdj]
  exact (RightActionEnd.tau_ev adj P c).symm

/-- The two actions on the objects `G P` agree. -/
theorem act_mopAdj (P : E) : letI := leftAction act
    InternalEnd.act (mopAdj adj) P = (RightActionEnd.actOn adj P).mop := by
  let := leftAction act
  refine InternalEnd.ext (mopAdj adj) ?_
  rw [InternalEnd.act_ev, ev_mopAdj, ev_mopAdj]
  exact (RightActionEnd.actOn_ev adj P).symm

/-- **The composition.** -/
theorem actOn_mop (P : E) : letI := leftAction act
    ∀ h : ∀ P₁ P₂ : E, InternalHom Aᴹᵒᵖ P₁ P₂,
      ((InternalEndOperations.comparison (mopAdj adj) h P).hom ⊗ₘ
          (InternalEndOperations.comparison (mopAdj adj) h O).hom) ≫
          (RightActionEnd.actOn adj P).mop =
        (InternalHom.operations h).2.1 O O P ≫
          (InternalEndOperations.comparison (mopAdj adj) h P).hom := by
  let := leftAction act
  intro h
  rw [← act_mopAdj]
  exact InternalEndOperations.comparison_act (mopAdj adj) h P

/-- **The lineators.** -/
theorem tau_mop [LeftRigidCategory A] (P : E) (c : A) :
    letI := leftAction act
    letI := rightRigidCategoryMop A
    ∀ [HasInternalHom Aᴹᵒᵖ E],
      letI := internalHomFunctorLeftLinear Aᴹᵒᵖ O
      letI i := (internalHomAdjunction Aᴹᵒᵖ O).rightAdjointUniq (mopAdj adj)
      μₗ (internalHomFunctor Aᴹᵒᵖ O) (mop c) P ≫ i.hom.app (mop c ⊙ₗ P) =
        mop c ◁ i.hom.app P ≫ (RightActionEnd.tau adj P c).mop := by
  intro _
  let := leftAction act
  let := rightRigidCategoryMop A
  rw [← tau_mopAdj]
  exact InternalEndOperations.rightAdjointUniq_tau (mopAdj adj) (mop c) P

/-- **The lineators as isomorphisms.** -/
theorem tauIso_mop [LeftRigidCategory A] (P : E) (c : A) :
    letI := leftAction act
    letI := rightRigidCategoryMop A
    ∀ [HasInternalHom Aᴹᵒᵖ E],
      letI := internalHomFunctorLeftLinear Aᴹᵒᵖ O
      letI i := (internalHomAdjunction Aᴹᵒᵖ O).rightAdjointUniq (mopAdj adj)
      Functor.LeftLinear.μₗIso (internalHomFunctor Aᴹᵒᵖ O) (mop c) P ≪≫ i.app (mop c ⊙ₗ P) =
        whiskerLeftIso (mop c) (i.app P) ≪≫ (RightActionEnd.tauIso adj P c).mop := by
  intro _
  exact Iso.ext (tau_mop adj P c)

end Published3.Links.RightActionEnd

end
