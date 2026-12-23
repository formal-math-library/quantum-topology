/-
The two notions of an n-fold Segal space agree.
-/
import Canon.Bridge.Proofs.HigherCat.NFoldConverse
import Canon.Lemmas.HigherCat.UnderlyingSegalNUple

/-!
# n-fold Segal spaces

The conditions on an n-uple simplicial space to be an n-uple, an n-fold or a complete n-fold Segal
space were written twice. They agree for every positive number of directions. With no direction
the older conditions still ask the single level to be a Kan complex, and the official ones ask
this only of complete spaces.

## Main results

* `Published2.Links.HigherCat.isSegalSpace_iff`, `isCompleteSegalSpace_iff`: one direction.
* `Published2.Links.HigherCat.isNFoldSegalSpace_iff`, `isNFoldSegalSpace_iff_and_kanComplex`
* `Published2.Links.HigherCat.isCompleteNFoldSegalSpace_iff`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace Published2.Links.HigherCat

open _root_.HigherCat _root_.HigherCat.Bridge

/-- **The two notions of a Segal space agree.** -/
theorem isSegalSpace_iff {X : SimplicialObject SSet.{u}} :
    Canon.SimplicialSpace.IsSegalSpace X ↔ IsSegalSpace X :=
  ⟨isSegalSpace_of_canon, canon_isSegalSpace⟩

/-- **The two notions of a complete Segal space agree.** -/
theorem isCompleteSegalSpace_iff {X : SimplicialObject SSet.{u}} :
    Canon.SimplicialSpace.IsCompleteSegalSpace X ↔ IsCompleteSegalSpace X := by
  refine ⟨isCompleteSegalSpace_of_canon, fun h => ⟨canon_isSegalSpace h.1, ?_⟩⟩
  have key : ∀ (A B : (X _⦋1⦌).Subcomplex) (hA : SSet.Subcomplex.range (X.σ 0) ≤ A)
      (hB : SSet.Subcomplex.range (X.σ 0) ≤ B), A = B →
      IsWeakEquivalence (SSet.Subcomplex.lift (X.σ 0) hA) →
      IsWeakEquivalence (SSet.Subcomplex.lift (X.σ 0) hB) := by
    rintro A _ hA hB rfl hw
    exact hw
  exact (isWeakEquivalence_iff _).2 (key _ _ _ _ (invertibleEdges_eq h.1.1).symm h.2)

variable {n : ℕ}

/-- An n-fold Segal space in the older sense is one in the official sense all of whose levels are
Kan complexes. -/
theorem isNFoldSegalSpace_iff_and_kanComplex {X : NUpleSimplicialSpace.{u} n} :
    Canon.MultiSimplicialSpace.IsNFoldSegalSpace X ↔
      IsNFoldSegal X ∧ ∀ K, SSet.KanComplex (X.obj K) :=
  ⟨fun h => ⟨isNFoldSegal_of_canon h, h.isKan⟩, fun h => canon_isNFoldSegalSpace h.1 h.2⟩

/-- **The two notions of an n-fold Segal space agree**, for any positive number of directions. -/
theorem isNFoldSegalSpace_iff {X : NUpleSimplicialSpace.{u} (n + 1)} :
    Canon.MultiSimplicialSpace.IsNFoldSegalSpace X ↔ IsNFoldSegal X :=
  isNFoldSegalSpace_iff_and_kanComplex.trans
    (and_iff_left_of_imp fun h K => h.1.kanComplex_obj 0 K.unop)

/-- **The two notions of a complete n-fold Segal space agree.** -/
theorem isCompleteNFoldSegalSpace_iff {X : NUpleSimplicialSpace.{u} n} :
    Canon.MultiSimplicialSpace.IsCompleteNFoldSegalSpace X ↔ IsCompleteNFoldSegal X := by
  refine ⟨isCompleteNFoldSegal_of_canon, fun h =>
    ⟨canon_isNFoldSegalSpace h.1 fun K => h.2.1 K.unop, fun i k hk => ?_⟩⟩
  have e : zeroAfter i k = k := funext fun j => by
    by_cases hj : i < j
    · rw [zeroAfter, if_pos hj, hk j hj]
    · rw [zeroAfter, if_neg hj]
  exact isCompleteSegalSpace_iff.2 (e ▸ h.2.2 i k)

end Published2.Links.HigherCat
