import Canon.HigherCat.DwyerKan
import Canon.Lemmas.HigherCat.ConstantSegal
import Canon.Lemmas.HigherCat.EmptyLevels

/-!
# Completions of the empty diagram

The constant n-uple simplicial space at a simplicial set without vertices is a complete n-fold
Segal space, and the natural map from its underlying n-fold Segal space exhibits it as a
completion: neither space has an object.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

/-- The constant n-uple simplicial space at a simplicial set without vertices is a complete
n-fold Segal space. -/
theorem isCompleteNFoldSegal_const_of_isEmpty (n : ℕ) (K : SSet.{u}) [IsEmpty (K _⦋0⦌)] :
    IsCompleteNFoldSegal (NUpleSimplicialSpace.const n K) :=
  have hK : SSet.KanComplex K := kanComplex_of_isEmpty K
  ⟨⟨fun _ _ => (isSegalSpace_const_iff _).2 hK, fun _ _ _ => isWeakEquivalence_id _⟩,
    fun _ => hK, fun _ _ => (isCompleteSegalSpace_const_iff _).2 hK⟩

/-- The natural map from the underlying Segal space of the constant uple simplicial space at a
simplicial set without vertices exhibits the constant space as a completion: there is no
object on either side. -/
theorem isCompletion_underlyingSegalCounit_const_of_isEmpty (n : ℕ) (K : SSet.{u})
    [hK : IsEmpty (K _⦋0⦌)] :
    IsCompletion ((underlyingSegalCounit (n + 1)).app
      (NUpleSimplicialSpace.const (n + 1) K)) :=
  ⟨isNFoldSegal_underlyingSegal_of_isEmpty (n + 1) _ fun _ => hK,
    isCompleteNFoldSegal_const_of_isEmpty (n + 1) K,
    fun y => (hK.false y).elim,
    fun x _ => (hK.false (objMap ((underlyingSegalCounit (n + 1)).app _) x)).elim⟩

end HigherCat
