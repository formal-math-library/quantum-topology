import Canon.Lemmas.TemperleyLieb.TraceJonesWenzl
import Canon.Lemmas.TemperleyLieb.WordStack

/-!
# The generators of a Temperley–Lieb algebra

## Main results

* `genSet_eq_range`: the set of generators of the proofs consists of the official generators.
* `basis_cupCapOrId`: the diagram that the proofs attach to a letter gives the official generator,
  or the unit if the letter is no generator.
-/

namespace Published2.Links.TemperleyLieb

open TemperleyLiebB

universe u

variable {k : Type u} [CommRing k] {δ : k} {n : ℕ}

/-- The set of generators that the proofs use consists of the `n - 1` official generators of the
Temperley–Lieb algebra on `n` strands. -/
theorem genSet_eq_range :
    genSet k δ n = Set.range fun i : Fin (n - 1) => TL.gen k δ i (by omega) := by
  ext x
  exact ⟨fun ⟨i, hi, hx⟩ => ⟨⟨i, by omega⟩, hx.symm⟩, fun ⟨i, hx⟩ => ⟨i, by omega, hx.symm⟩⟩

/-- The diagram that the proofs attach to the letter `i` gives the official generator `gen i` if
`i + 1 < n`, and the unit otherwise. -/
theorem basis_cupCapOrId (i : ℕ) :
    TL.basis k δ n (Diagram.cupCapOrId n i) = if h : i + 1 < n then TL.gen k δ i h else 1 := by
  split_ifs with h
  · rw [Diagram.cupCapOrId_of_lt h]
    rfl
  · rw [Diagram.cupCapOrId_of_not_lt h]
    exact congrFun Finsupp.coe_basisSingleOne _

end Published2.Links.TemperleyLieb
