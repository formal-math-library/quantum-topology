import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.WindowSteps
import Canon.Lemmas.StrandChord.BraidRepSymbol
import Canon.Published2.LevelValue

/-!
# The chord series of a crossing: the two versions agree

Officially the element of a crossing of two strands is the exponential of half the chord between
them, or its inverse. The proofs about windows have this element for two neighbouring strands, as
the image of the element on two strands.

## Main results

* `Published2.Links.Kontsevich.crossingEl_eq`: the two elements are equal.
* `Published2.Links.Kontsevich.crossingEl_of_le`: the version of the proofs is trivial when there
  are no such strands.
-/

open StrandChord StrandChord.CompletedChordAlgebra SkeinStructure.NullType
open StrandChord.SlicedPlat (rPair)

namespace Published2.Links.Kontsevich

variable (R : Type*) [CommRing R] [Algebra ℚ R] {N P : ℕ}

/-- **The element of a crossing.** For neighbouring strands `P` and `P + 1` among `N` strands, the
element of a crossing in the proofs is the official one, for both signs. -/
theorem crossingEl_eq (h : P + 1 < N) (s : Bool) :
    crossingEl R N P s = LevelValue.crossing R (⟨P, by omega⟩ : Fin N) ⟨P + 1, h⟩ s := by
  have : rPair N P = rMatrix R (⟨P, by omega⟩ : Fin N) ⟨P + 1, h⟩ :=
    BraidRep.pullU_pair_rMatrix R N ⟨P, by omega⟩
  rw [crossingEl, LevelValue.crossing, this]

/-- If there is no strand `P + 1` among the `N` strands, the element in the proofs is `1`. -/
theorem crossingEl_of_le (h : N ≤ P + 1) (s : Bool) : crossingEl R N P s = 1 := by
  have : (rPair N P : (CompletedChordAlgebra R (Fin N))ˣ) = 1 :=
    pullU_rMatrix_eq_one _ 1 fun c => by
      unfold BraidRep.pair
      split_ifs <;> first | omega | simp
  rw [crossingEl, this, inv_one, ite_self]

end Published2.Links.Kontsevich
