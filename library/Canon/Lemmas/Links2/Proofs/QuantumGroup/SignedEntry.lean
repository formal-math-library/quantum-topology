import Canon.Lemmas.Links2.Proofs.QuantumGroup.CoordinateSL2
import Canon.Other.Proofs.Skein.Stated.Bigon

/-!
# The quantum matrix with rows and columns indexed by signs

The proofs about stated skein algebras index the generators of the quantum coordinate algebra of
SL(2) by pairs of signs.  They are the official generators, where the sign `+` stands for the index
`0` and the sign `-` for the index `1`.
-/

open Canon.Skein.BigonSkeinAlgebra

namespace Published2.Links.CoordinateSL2

variable {R : Type*} [CommRing R] (q : Rˣ)

/-- **The generators indexed by signs** are the official generators, with the index `0` for `+` and
the index `1` for `-`. -/
theorem equivQuantumSLTwo_standardEntry (ν μ : ℤˣ) :
    equivQuantumSLTwo q (standardEntry q ν μ) =
      QuantumSLTwo.gen (if ν = 1 then 0 else 1) (if μ = 1 then 0 else 1) := by
  unfold standardEntry
  split_ifs <;> exact equivQuantumSLTwo_gen q _

end Published2.Links.CoordinateSL2
