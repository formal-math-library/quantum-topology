/-
The forgetful module 2-functor of equivariant objects.
-/
import Canon.HigherFusion.FusionTwo.ModuleComposite
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.Module

/-!
# Forgetting equivariant structures

The underlying object is a module 2-functor out of equivariant objects, with identity comparisons:
its equations are those of the identity of the module 2-category downstairs.

* `HigherFusion.Reduction.ModuleMerge.forgetModule`: the module 2-functor.
-/

universe w₁ v₁ u₁ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction.ModuleMerge

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u} [Bicategory.{w, v} M] {A : ModuleTwoCategory MC M}
  {K : Type} [Mul K] (W : ModuleMerge A K)

/-- The comparison of forgetting with the actions: identities. -/
def forgetχ :
    ((Pseudofunctor.id C).prod (MergeData.Equivariant.forget W.mergeData)).comp A.act ⟶
      W.act.comp (MergeData.Equivariant.forget W.mergeData) where
  app p := 𝟙 (A.actObj p.1 p.2.obj)
  naturality f := (idχ A).naturality (f.1 ×ₘ f.2.1.hom)
  naturality_naturality {_ _ f g} η :=
    (idχ A).naturality_naturality (f := f.1 ×ₘ f.2.1.hom) (g := g.1 ×ₘ g.2.1.hom) (η.1 ×ₘ η.2.1)
  naturality_id p := (idχ A).naturality_id (p.1, p.2.obj)
  naturality_comp f g := (idχ A).naturality_comp (f.1 ×ₘ f.2.1.hom) (g.1 ×ₘ g.2.1.hom)

/-- Forgetting the equivariant structure, with the comparison. -/
def forgetData : ModuleTwoFunctorData W.equivariantModule A where
  toPseudofunctor := MergeData.Equivariant.forget W.mergeData
  χ := W.forgetχ
  χ_isEquivalence p := idχ_isEquivalence A (p.1, p.2.obj)

/-- Forgetting the equivariant structure is a module 2-functor. -/
def forgetModule : ModuleTwoFunctor W.equivariantModule A where
  toModuleTwoFunctorData := W.forgetData
  ω a b x := idω A a b x.obj
  ω_naturality f g x := idω_naturality A f g x.1.hom
  γ x := idγ A x.obj
  γ_naturality x := idγ_naturality A x.1.hom
  assoc_axiom a b c x := id_assoc_axiom A a b c x.obj
  unit_axiom a x := id_unit_axiom A a x.obj

end HigherFusion.Reduction.ModuleMerge
