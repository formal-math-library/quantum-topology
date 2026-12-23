/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HigherFusion.FusionTwo.SuperWords
import Canon.Lemmas.ShortProofs.WittVertices.StrictExtension
import Canon.Lemmas.ShortProofs.WittVertices.UnitActions

/-!
# Functors from the delooping of super vector spaces

The map from `sVec` of a linear Gray monoid with a central functor extends to a compatible functor
from the delooping of `sVec`, which is a weak equivalence only for the monoid of `sVec` itself.

* `HigherFusion.Delooping.ofSuper X`: the functor.
-/

open CategoryTheory Bicategory MonoidalCategory DouglasReutter TensorCat
open ShortProofs.HigherFusion.WittVertices

namespace HigherFusion.Delooping

variable {k : Type 1} [Field k] (X : CentralCat.{1, 1} k (Fin 1) (SuperVec k).1)

instance fn_additive : (X.central.fn 0).Additive := (X.central.linear 0).1

instance fn_linear : (X.central.fn 0).Linear k := (X.central.linear 0).2

/-- Forgetting the word of a super vector space gives it back. -/
noncomputable def superForgetIso :
    superWord k ⋙ SignedWord.forget (SuperVec k).1 ≅ 𝟭 (SuperVec k).1 :=
  (SignedWord.forget (SuperVec k).1).asEquivalence.counitIso

theorem superForgetIso_isMonoidal : NatTrans.IsMonoidal (superForgetIso (k := k)).hom :=
  @counit_isMonoidal _ _ _ _ _ _ (SignedWord.forget (SuperVec k).1).asEquivalence
    (inferInstance : (SignedWord.forget (SuperVec k).1).Braided).toMonoidal

/-- On the words of super vector spaces the extension is the map from `sVec`. -/
noncomputable def superEvalIso :
    (superWord k ⋙ toEndUnit k (SuperVec k).1 0) ⋙ (extend (X.central.fn 0)).endMap 0 ≅
      X.central.fn 0 :=
  Functor.associator _ _ _ ≪≫
  Functor.isoWhiskerLeft (superWord k)
      (extendEndIso (X.central.fn 0) ≪≫ (evalIso (X.central.fn 0)).symm) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (superForgetIso (k := k)) (X.central.fn 0) ≪≫
    (X.central.fn 0).leftUnitor

theorem superEvalIso_isMonoidal : NatTrans.IsMonoidal (superEvalIso X).hom := by
  have := superForgetIso_isMonoidal (k := k)
  unfold superEvalIso
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom]
  infer_instance

/-- **The delooping of `sVec` maps to every linear Gray monoid** with a central functor from `sVec`,
compatibly with the central functors. -/
noncomputable def ofSuper : superCentralCat k ⟶ X where
  functor := extend (X.central.fn 0)
  compat :=
    { iso := fun i => match i with
        | 0 => superEvalIso X
      isMonoidal := fun i => match i with
        | 0 => superEvalIso_isMonoidal X
      halfBraiding := fun e {i j} _ => match i, j with
        | 0, 0 => (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
            (halfBraiding_unit_square X.central e 0 _ _ _) }

end HigherFusion.Delooping
