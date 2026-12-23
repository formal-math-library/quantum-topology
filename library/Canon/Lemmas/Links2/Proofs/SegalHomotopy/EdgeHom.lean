/-
The classes of the arrows of a Segal space in the two versions of its homotopy category.
-/
import Canon.Bridge.Proofs.HigherCat.HomotopyCategory.Comparison
import Canon.CobordismLow.DimensionOne.Proofs.Power.EdgeTransformation
import Canon.Published2.SegalHomotopy

/-!
# The classes of the arrows of a Segal space in the two versions of its homotopy category

The proofs about field theories in dimension one use a homotopy category of a Segal space whose
morphisms are the path components of the fibres of the map to the ends of an arrow.  The published
homotopy category is given by generators and relations.  The two are equivalent, and the
equivalence takes the published class of an arrow to its class in the proofs.

## Main definitions and statements

* `Published2.Links.SegalHomotopy.comparison`: the equivalence of the two homotopy categories.
* `Published2.Links.SegalHomotopy.edgeHom_eq`: the class of an arrow is the same in both.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionOne (edgeHom)

namespace Published2.Links.SegalHomotopy

variable {X : Canon.SimplicialSpace.{0}} (hX : X.IsSegalSpace)

/-- The functor from the published homotopy category of a Segal space to that of the proofs: on
objects it is the identity. -/
noncomputable def comparison :
    hoCat (ofSimplicial.obj X) ⥤ Canon.SimplicialSpace.HomotopyCategory X hX :=
  Bridge.toSegalHomotopy (X := ofSimplicial.obj X) (Bridge.isSegalSpace_of_canon hX)

/-- The two homotopy categories of a Segal space are equivalent. -/
instance comparison_isEquivalence : (comparison hX).IsEquivalence :=
  Bridge.toSegalHomotopy_isEquivalence (X := ofSimplicial.obj X) (Bridge.isSegalSpace_of_canon hX)

/-- The comparison of the two homotopy categories is the identity on objects. -/
theorem comparison_obj (x : (X _⦋0⦌) _⦋0⦌) :
    (comparison hX).obj (hoCat.mk (X := ofSimplicial.obj X) x) = ⟨x⟩ :=
  congrArg Canon.SimplicialSpace.HomotopyCategory.mk (ofSimplicial_objZero X x)

/-- **The class of an arrow of a Segal space.**  The equivalence of the two homotopy categories
takes the published class of an arrow to the class of the proofs, for all names `u` and `v` of the
ends of the arrow. -/
theorem edgeHom_eq (σ : (X _⦋1⦌) _⦋0⦌) {u v : (X _⦋0⦌) _⦋0⦌}
    (hu : u = (X.vertexMap ⦋1⦌ 0).app _ σ) (hv : v = (X.vertexMap ⦋1⦌ 1).app _ σ) :
    edgeHom (hX := hX) σ hu hv =
      eqToHom ((congrArg Canon.SimplicialSpace.HomotopyCategory.mk hu).trans
          (comparison_obj hX (edgeSource X σ)).symm) ≫
        (comparison hX).map (Published2.SegalHomotopy.edgeHom X σ) ≫
          eqToHom ((comparison_obj hX (edgeTarget X σ)).trans
            (congrArg Canon.SimplicialSpace.HomotopyCategory.mk hv.symm)) := by
  subst hu hv
  have key : ∀ {C : Type} [Category.{0} C] {a b c d : C} (f : a ⟶ b) (h₁ : a = c) (h₂ : c = a)
      (k₁ : b = d) (k₂ : d = b),
      f = eqToHom h₁ ≫ (eqToHom h₂ ≫ f ≫ eqToHom k₁) ≫ eqToHom k₂ := by
    intro C _ a b c d f h₁ h₂ k₁ k₂
    subst h₁ k₁
    simp
  exact (key (edgeHom (hX := hX) σ rfl rfl) _ _ _ _).trans (congrArg (eqToHom _ ≫ · ≫ eqToHom _)
    (Bridge.toSegalHomotopy_map_homOfEdge (X := ofSimplicial.obj X)
      (Bridge.isSegalSpace_of_canon hX) σ (ofSimplicial_objZero X _).symm
      (ofSimplicial_objZero X _).symm).symm)

end Published2.Links.SegalHomotopy
