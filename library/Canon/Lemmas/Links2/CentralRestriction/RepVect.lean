import Canon.Lemmas.PrTensor.InflatedFunctor
import Canon.Lemmas.PrTensor.RepVectCentral

/-!
# The central algebra of the representations of a monoid, on underlying vector spaces

The representations of a monoid `G` and the vector spaces are central algebras over the vector
spaces on both sides, with central functor `(V, W) ↦ V ⊗ W`, the monoid acting trivially. The
forgetful functor carries the structure maps of the first to those of the second.

* `Published2.CentralRestriction.hom_halfBraiding`: the half-braidings.
* `Published2.CentralRestriction.hom_δ`: the tensor structures of the central functors.
-/

namespace Published2.CentralRestriction

open CategoryTheory MonoidalCategory PrTensor PrTensorLemmas
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

variable (k : Type u) [Field k] (G : Type) [Monoid G]

/-- The half-braidings on underlying vector spaces. -/
theorem hom_halfBraiding (p : ModuleCat.{u} k × ModuleCat.{u} k)
    (c : Action (ModuleCat.{u} k) G) :
    (((repVectCentralAlg k G).functor.obj p).2.β c).hom.hom =
      (((regularCentralAlg (BrTensCat.vect k)).functor.obj p).2.β c.V).hom := by
  refine (congrArg Action.Hom.hom (regularFunctor_obj_β_hom _ ((trivialFunctor k G).obj p.1)
    ((trivialFunctor k G).obj p.2) c)).trans ?_
  simp
  rfl

private theorem hom_tensorμ (x y z w : Action (ModuleCat.{u} k) G) :
    (@tensorμ _ _ _ (reverseBraiding _) x y z w).hom =
      @tensorμ _ _ _ (reverseBraiding _) x.V y.V z.V w.V := by
  simp [tensorμ]
  rfl

private theorem hom_μ (p q : ModuleCat.{u} k × ModuleCat.{u} k) :
    (μ (repVectCentralAlg k G).functor p q).f.hom =
      (μ (regularCentralAlg (BrTensCat.vect k)).functor p q).f := by
  refine (congrArg Action.Hom.hom (@restrictedRegularFunctor_μ_f _ _ _ _ _ _ _ _
    (trivialFunctor k G) (trivialFunctorSymmBraided k G) p q)).trans ?_
  refine Eq.trans ?_ (regularFunctor_μ_f _ p q).symm
  refine (congrArg (· ≫ _) (hom_tensorμ k G _ _ _ _)).trans ?_
  exact (congrArg (_ ≫ ·) (id_tensorHom_id _ _)).trans (Category.comp_id _)

/-- The inverses of the tensor structures of the central functors on underlying vector spaces. -/
theorem hom_δ (p q : ModuleCat.{u} k × ModuleCat.{u} k) :
    (δ (repVectCentralAlg k G).functor p q).f.hom =
      (δ (regularCentralAlg (BrTensCat.vect k)).functor p q).f := by
  have h₁ : (δ (repVectCentralAlg k G).functor p q).f.hom ≫
      (μ (regularCentralAlg (BrTensCat.vect k)).functor p q).f = 𝟙 _ :=
    (congrArg (_ ≫ ·) (hom_μ k G p q).symm).trans
      (congrArg (fun t => t.f.hom) (Functor.Monoidal.δ_μ (repVectCentralAlg k G).functor p q))
  have h₂ : (μ (regularCentralAlg (BrTensCat.vect k)).functor p q).f ≫
      (δ (regularCentralAlg (BrTensCat.vect k)).functor p q).f = 𝟙 _ :=
    congrArg Center.Hom.f
      (Functor.Monoidal.μ_δ (regularCentralAlg (BrTensCat.vect k)).functor p q)
  exact ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) h₂.symm)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans (Category.id_comp _)))

end Published2.CentralRestriction
