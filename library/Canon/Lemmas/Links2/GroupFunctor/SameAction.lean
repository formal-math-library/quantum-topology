/-
Representations of a group functor on one module with the same actions.
-/
import Canon.Published2.GroupFunctor.Rep

/-!
# Representations with the same actions

* `Published2.GroupFunctor.Rep.isoOfAct`: the identity of a module is an isomorphism between two
  representations on it whose points act in the same way.
-/

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Published2.GroupFunctor.Rep

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}

/-- Two representations on one module with the same actions are isomorphic. -/
def isoOfAct {V : Type u} [AddCommGroup V] [Module k V]
    (ρ σ : AffineGroupScheme.Representation G V) (h : ∀ (R : CommAlgCat.{u} k) (g : G.obj R),
      ((ρ.app R).hom g).val = ((σ.app R).hom g).val) : (⟨V, ρ⟩ : Rep G) ≅ ⟨V, σ⟩ :=
  isoOfLinearEquiv (LinearEquiv.refl k V) fun R g => comp_refl_baseChange (h R g).symm

end Published2.GroupFunctor.Rep
