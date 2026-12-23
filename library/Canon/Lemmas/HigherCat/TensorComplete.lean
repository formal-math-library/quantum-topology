import Canon.Lemmas.HigherCat.HoPullbackComplete
import Canon.Lemmas.HigherCat.HomSpaceSegal
import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.Lemmas.HigherCat.KanFibration

/-!
# Products of complete n-fold Segal spaces

The levelwise product of two complete n-fold Segal spaces is a complete n-fold Segal space, and
the product of a levelwise weak homotopy equivalence between n-uple simplicial spaces with Kan
levels with the identity of a third one is a levelwise weak homotopy equivalence.
-/

universe u

open CategoryTheory MonoidalCategory Opposite

namespace HigherCat

variable {n : ℕ}

/-- The levelwise product of two complete n-fold Segal spaces is a complete n-fold Segal
space. -/
theorem IsCompleteNFoldSegal.tensor {A B : NUpleSimplicialSpace.{u} n}
    (hA : IsCompleteNFoldSegal A) (hB : IsCompleteNFoldSegal B) :
    IsCompleteNFoldSegal (A ⊗ B) := by
  refine ⟨isNFoldSegal_tensor hA.1 hB.1, fun k => ?_, fun i => (hA.2.2 i).tensor (hB.2.2 i)⟩
  have := hA.2.1 k
  have := hB.2.1 k
  exact kanComplex_tensor _ _

/-- The product of a levelwise weak homotopy equivalence `f : A ⟶ A'` with the identity of `B`
is a levelwise weak homotopy equivalence, when all levels of `A`, `A'` and `B` are Kan
complexes. -/
theorem isWeakEquivalence_whiskerRight_app {A A' : NUpleSimplicialSpace.{u} n} {f : A ⟶ A'}
    (B : NUpleSimplicialSpace.{u} n) (k : Fin n → SimplexCategory)
    [SSet.KanComplex (A.obj (op k))] [SSet.KanComplex (A'.obj (op k))]
    [SSet.KanComplex (B.obj (op k))] (hf : IsWeakEquivalence (f.app (op k))) :
    IsWeakEquivalence ((f ▷ B).app (op k)) :=
  isWeakEquivalence_whiskerRight_of_kanComplex hf (B.obj (op k))

end HigherCat
