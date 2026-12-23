import Canon.HigherCat.EssentiallyConstant
import Canon.Lemmas.HigherCat.SegalSpaceInvariance
import Canon.Lemmas.HigherCat.ToConstGamma

/-!
# Essentially constant diagrams of Kan complexes are complete Segal spaces

An n-uple simplicial space with Kan complexes as levels that is essentially constant receives a
levelwise weak equivalence from the constant diagram on its space of objects. So it is a complete
n-fold Segal space: this is how an `∞`-groupoid is an `(∞, n)`-category.

## Main results

* `HigherCat.IsEssentiallyConstant.isCompleteNFoldSegal`
-/

universe u

open CategoryTheory Opposite

namespace HigherCat

variable {n : ℕ}

/-- An essentially constant n-uple simplicial space with Kan complexes as levels is a complete
n-fold Segal space. -/
theorem IsEssentiallyConstant.isCompleteNFoldSegal {X : NUpleSimplicialSpace.{u} n}
    (h : IsEssentiallyConstant X) (hX : ∀ k, SSet.KanComplex (X.obj k)) :
    IsCompleteNFoldSegal X :=
  have : SSet.KanComplex X.core := hX _
  (isCompleteNFoldSegal_iff_of_isWeakEquivalence X.constCoreMap (fun k => h k.unop)
    (fun _ => this) hX).1 (isCompleteNFoldSegal_const_of_kanComplex n X.core)

end HigherCat
