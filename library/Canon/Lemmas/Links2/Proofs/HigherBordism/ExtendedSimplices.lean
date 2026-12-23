import Canon.CobordismLow.Structured.Proofs.SmallSimplices.OpenCover
import Canon.CobordismSingularities.Structured.OrthogonalSing

/-!
# The simplices of a space on extended simplices

For a topological space `X` the proofs use the simplicial set `CobordismLow.extComplex X` of the
continuous maps from extended simplices to `X`.  The official simplicial group
`CobordismSingularities.orthogonalSing d` is the case `X = O(d)`, with the pointwise product.  For
every `X`, restriction to the standard simplices compares `CobordismLow.extComplex X` with the
singular simplicial set of Mathlib by a trivial fibration, which is a weak equivalence.

## Main results

* `Published2.Links.ExtendedSimplices.extComplex_orthogonalGroup`: the two simplicial sets agree at
  the orthogonal group.
* `Published2.Links.ExtendedSimplices.mul_extComplex_orthogonalGroup`: so do the products.
* `Published2.Links.ExtendedSimplices.rlp_toSing`: the comparison with Mathlib for any space.
-/

open CategoryTheory Simplicial HigherCat HigherBord Opposite Set

namespace Published2.Links.ExtendedSimplices

/-- At the orthogonal group `O(d)` the simplices on extended simplices of the proofs are the
official simplicial group of `O(d)`: the official notion is the special case `X = O(d)`. -/
theorem extComplex_orthogonalGroup (d : ℕ) :
    CobordismLow.extComplex (Matrix.orthogonalGroup (Fin d) ℝ) =
      CobordismSingularities.orthogonalSing d :=
  rfl

/-- The product of the official simplicial group of `O(d)` is, on two simplices of the proofs, the
pointwise product of matrices. -/
theorem mul_extComplex_orthogonalGroup (d : ℕ) (c : SimplexCategoryᵒᵖ)
    (a b : C(ExtSimplex c.unop.len, Matrix.orthogonalGroup (Fin d) ℝ)) :
    (MonObj.mul (X := CobordismSingularities.orthogonalSing d)).app c
        ((a, b) : (CobordismLow.extComplex (Matrix.orthogonalGroup (Fin d) ℝ)).obj c ×
          (CobordismLow.extComplex (Matrix.orthogonalGroup (Fin d) ℝ)).obj c) =
      (⟨fun s => a s * b s, a.continuous.mul b.continuous⟩ :
        C(ExtSimplex c.unop.len, Matrix.orthogonalGroup (Fin d) ℝ)) :=
  rfl

/-- For every space, restriction of the simplices on extended simplices to the standard simplices
has the right lifting property against all inclusions of simplicial sets. -/
theorem rlp_toSing (X : Type) [TopologicalSpace X] :
    (MorphismProperty.monomorphisms SSet.{0}).rlp (extSing.toSing X) := by
  have h : (MorphismProperty.monomorphisms SSet.{0}).rlp
      (CobordismLow.restrictSub (univ : Set X)) := by
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact CobordismLow.hasLiftingProperty_restrictSub univ n
  let i : CobordismLow.extComplex X ⟶ (CobordismLow.extSub (univ : Set X)).toSSet :=
    SSet.Subcomplex.lift (𝟙 _) (fun c x _ s => mem_univ _)
  let j : TopCat.toSSet.obj (TopCat.of X) ⟶ (CobordismLow.topSub (univ : Set X)).toSSet :=
    SSet.Subcomplex.lift (𝟙 _) (fun c x _ s => mem_univ _)
  have : IsIso i := ⟨⟨(CobordismLow.extSub univ).ι, rfl, rfl⟩⟩
  have : IsIso (CobordismLow.topSub (univ : Set X)).ι := ⟨⟨j, rfl, rfl⟩⟩
  exact (MorphismProperty.rlp _).comp_mem i _ ((MorphismProperty.rlp _).of_isIso i)
    ((MorphismProperty.rlp _).comp_mem _ (CobordismLow.topSub univ).ι h
      ((MorphismProperty.rlp _).of_isIso _))

end Published2.Links.ExtendedSimplices
