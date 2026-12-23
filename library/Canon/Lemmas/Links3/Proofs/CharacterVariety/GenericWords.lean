import Canon.Lemmas.LowDimensionalTopology.MoveBound.RigidHolonomy.Words
import Canon.Published3.CharacterVariety.RepresentationIdeal

/-!
# Words in generic two-by-two matrices

The proofs attach to an element of the free group on `n` generators the product of generic matrices
and their adjugates along its reduced word.  This is the official value of the reduced word at the
generic matrices.

## Main results

* `Published3.Links.GenericWords.word_eq_wordMatrix`
-/

namespace Published3.Links.GenericWords

/-- **Words in generic matrices.**  The matrix of an element of a free group is the official one of
its reduced word. -/
theorem word_eq_wordMatrix {n : ℕ} (u : FreeGroup (Fin n)) :
    LowDimensionalTopology.RigidHolonomy.word u = CharacterVariety.wordMatrix ℤ 2 u.toWord := by
  refine congrArg List.prod (List.map_congr_left fun a _ => ?_)
  obtain ⟨j, _ | _⟩ := a <;> rfl

end Published3.Links.GenericWords
