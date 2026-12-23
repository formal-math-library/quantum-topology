import Canon.Lemmas.FurtherNotions.ObjectFamilies.Cartesian

/-!
# Morphisms of families whose operations are isomorphisms

A morphism of families of infinity-categories is strictly coCartesian when its operations are
isomorphisms.

## Main results

* `InfinityCat.CatFamily.isStrictlyCoCartesian_of_isIso`
-/

universe u

open CategoryTheory Simplicial SimplicialCategory Opposite

namespace InfinityCat.CatFamily

variable {X Y : CatFamily.{u}} (f : X ⟶ Y)

/-- A morphism of families whose operations are isomorphisms is strictly coCartesian. -/
theorem isStrictlyCoCartesian_of_isIso (h : ∀ j, IsIso (operation f j)) :
    CoherentNerve.IsStrictlyCoCartesian indexFunctor f := by
  have e : homMk X Y (index f) (operation f) = f :=
    Sigma.ext rfl (heq_of_eq (funext fun j => Subtype.ext ((homEquiv' _ _).apply_symm_apply _)))
  exact e ▸ FurtherNotions.CartesianTuples.isStrictlyCoCartesian_homMk _ _ h

/-- The values of an operation of a morphism of families. -/
theorem operation_app (j : Fin Y.card) {c : SimplexCategoryᵒᵖ} (φ : op ⦋0⦌ ⟶ c)
    (x : (X.inputs (index f) j).obj c) :
    (operation f j).app c x = evalSimplex (f.2 j).1 c φ x := by
  conv_rhs => rw [← (homEquiv' _ _).apply_symm_apply (f.2 j).1]
  rfl

end InfinityCat.CatFamily
