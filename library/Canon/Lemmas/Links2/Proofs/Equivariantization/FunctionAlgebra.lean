import Canon.Lemmas.Links2.Proofs.Equivariantization.Induction
import Canon.Lemmas.TensorCat.EquivariantFusion.FunctionAlgebra
import Canon.Published2.Induction.LaxMonoidal

/-!
# The algebra of functions on a group

The algebra of functions on a finite group, in the equivariantization of a category on which the
group acts, is induced from the unit object. The proofs use `TensorCat.Equivariant.funAlg`, which is
the official algebra `Published2.Induction.functionAlgebra`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w v u

namespace Published2.Links.EquivariantInduction

variable {G : Type w} [Group G] [Fintype G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [HasFiniteBiproducts C] (T : GroupAction G C) [∀ g, (T.F g).Additive]

/-- The algebra of functions of the proofs is the official one. -/
theorem funAlg_eq : Equivariant.funAlg T = Published2.Induction.functionAlgebra T := by
  have key {Y : C} {u u' : ∀ g, (T.F g).obj Y ≅ Y} (hu : u = u') {c c'}
      {m : MonObj (⟨Y, u, c⟩ : Equivariant T)} {m' : MonObj (⟨Y, u', c'⟩ : Equivariant T)}
      (h : m.mul.1 = m'.mul.1) :
      @Mon.mk (Equivariant T) _ _ ⟨Y, u, c⟩ m = @Mon.mk (Equivariant T) _ _ ⟨Y, u', c'⟩ m' := by
    subst hu
    exact congrArg (@Mon.mk (Equivariant T) _ _ ⟨Y, u, c⟩) (MonObj.ext _ _ (Subtype.ext h))
  exact key (funext fun h => Iso.ext (indHom_eq T _ h)) rfl

end Published2.Links.EquivariantInduction
