import Canon.Lemmas.Links2.CentralRestriction.RepVect
import Canon.Published2.CentralRestriction.AlgFunctor

/-!
# The forgetful functor of representations as a functor of central algebras

The representations of a monoid `G` and the vector spaces are central algebras over the vector
spaces on both sides, with central functor `(V, W) ↦ V ⊗ W`, the monoid acting trivially.

* `Published2.CentralRestriction.forgetRep k G`: the forgetful functor from the first to the second.
-/

namespace Published2.CentralRestriction

open CategoryTheory Limits MonoidalCategory PrTensor PrTensorLemmas
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

variable (k : Type u) [Field k] (G : Type) [Monoid G]

/-- The forgetful functor from the representations of a monoid `G` to the vector spaces, as a
functor of central algebras over the vector spaces on both sides. -/
noncomputable def forgetRep :
    CentralAlgFunctor (repVectCentralAlg k G) (regularCentralAlg (BrTensCat.vect k)) where
  functor := Action.forget (ModuleCat.{u} k) G
  isCocontinuousLinear :=
    ⟨inferInstanceAs (Action.forget (ModuleCat.{u} k) G).Additive,
      inferInstanceAs ((Action.forget (ModuleCat.{u} k) G).Linear k),
      inferInstanceAs (PreservesColimitsOfSize.{u, u} (Action.forget (ModuleCat.{u} k) G))⟩
  monoidal := (inferInstance : (Action.forget (ModuleCat.{u} k) G).Monoidal)
  iso := NatIso.ofComponents (fun _ => Iso.refl _)
    fun _ => (Category.comp_id _).trans (Category.id_comp _).symm
  iso_tensor p q := (Category.id_comp _).trans ((hom_δ k G p q).symm.trans
    ((Category.comp_id _).symm.trans (congrArg₂ (· ≫ ·) (Category.comp_id _).symm
      (id_tensorHom_id _ _).symm)))
  iso_halfBraiding p c := (congrArg₂ (· ≫ ·) ((Category.id_comp _).trans (Category.comp_id _))
    (whiskerLeft_id _ _)).trans ((Category.comp_id _).trans ((hom_halfBraiding k G p c).trans
      ((Category.id_comp _).symm.trans (congrArg (· ≫ _) (id_whiskerRight _ _).symm))))

end Published2.CentralRestriction
