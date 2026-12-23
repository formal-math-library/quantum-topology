import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.MarkovMoves
import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.SignedStabilisation

/-!
# Symplectic Khovanov cohomology with signs and Markov moves

All data of a braid have the same symplectic Khovanov cohomology over every commutative ring, for
all coherent orientations, and it does not change under the two Markov moves.

## Main results

* `SymplecticKhovanov.InvariantData.nonempty_cohomologyOver_equiv`
* `SymplecticKhovanov.InvariantData.nonempty_cohomologyOver_equiv_conj`
* `SymplecticKhovanov.InvariantData.nonempty_cohomologyOver_equiv_stabilise`
-/

open Braid
open HeegaardFloer (CoherentOrientation)

namespace SymplecticKhovanov.InvariantData

variable {n : ℕ} {β : BraidGroup n}

/-- **All data of one braid** have the same cohomology. -/
theorem nonempty_cohomologyOver_equiv (hn : 1 ≤ n) (R : Type) [CommRing R]
    (D D' : InvariantData n β)
    (o : CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet)
    (o' : CoherentOrientation {D'.floer.J} D'.floer.firstSet D'.floer.secondSet) (k : ℤ) :
    Nonempty (D.cohomologyOver R o k ≃ₗ[R] D'.cohomologyOver R o' k) :=
  SeidelSmith.nonempty_cohomologyOver_equiv_of_data hn R D D' o o' _

/-- **The first Markov move**: conjugation with a generator. -/
theorem nonempty_cohomologyOver_equiv_conj (hn : 1 ≤ n) (R : Type) [CommRing R] (i : Fin (n - 1))
    (D : InvariantData n β) (D' : InvariantData n ((BraidGroup.σ i)⁻¹ * β * BraidGroup.σ i))
    (o : CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet)
    (o' : CoherentOrientation {D'.floer.J} D'.floer.firstSet D'.floer.secondSet) (k : ℤ) :
    Nonempty (D.cohomologyOver R o k ≃ₗ[R] D'.cohomologyOver R o' k) := by
  change Nonempty
    (D.floer.cohomologyOver R o _ ≃ₗ[R] D'.floer.cohomologyOver R o' (floerDegree _ k))
  rw [floerDegree_conj]
  exact SeidelSmith.nonempty_cohomologyOver_equiv_conj hn R i D D' o o' _

/-- **The second Markov move**, for both signs of the new crossing. -/
theorem nonempty_cohomologyOver_equiv_stabilise (R : Type) [CommRing R] (b : Bool) (i : Fin n)
    (hi : i.val + 1 = n) (D : InvariantData n β) (D' : InvariantData (n + 1)
      (BraidGroup.inclSucc n β * BraidGroup.mk (n + 1) (FreeGroup.mk [(⟨i.val, by omega⟩, b)])))
    (o : CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet)
    (o' : CoherentOrientation {D'.floer.J} D'.floer.firstSet D'.floer.secondSet) (k : ℤ) :
    Nonempty (D.cohomologyOver R o k ≃ₗ[R] D'.cohomologyOver R o' k) := by
  change Nonempty
    (D.floer.cohomologyOver R o _ ≃ₗ[R] D'.floer.cohomologyOver R o' (floerDegree _ k))
  rw [floerDegree_stabilise]
  exact SeidelSmith.nonempty_cohomologyOver_equiv_stabilise R b i hi D D' o o' _

end SymplecticKhovanov.InvariantData
