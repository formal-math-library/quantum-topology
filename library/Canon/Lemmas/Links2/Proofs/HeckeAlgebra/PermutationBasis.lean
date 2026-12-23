import Canon.Lemmas.LMOV.Congruence.BlockDecomposition
import Canon.Lemmas.Links2.Proofs.HeckeAlgebra.Crossings

/-!
# The basis of crossings in the Hecke algebra

The proof of the integrality theorem of Labastida, Mariño, Ooguri and Vafa has a basis of the Hecke
algebra with parameter `s²` whose vector at a permutation is the product of the crossings along a
reduced word, and whose coordinates are read off by the standard trace.

## Main results

* `Published2.Links.HeckeCrossing.permBasis_eq`: it is the official basis of positive permutation
  braids, with the inverse permutations as indices.
-/

open LMOV.Congruence Published2.HeckeA

namespace Published2.Links.HeckeCrossing

/-- **The basis of crossings**, the standard basis `T_π` with the vectors multiplied by `s ^ (-l)`,
for `l` the number of inversions of `π`, is the official basis of positive permutation braids with
the framing parameter `x = 1`. Its vector at `π` is the official braid of `π⁻¹`. -/
theorem permBasis_eq {R : Type*} [CommRing R] (s : Rˣ) (m : ℕ) :
    permBasis s = (permutationBraidBasis s 1 (m + 1)).reindex (Equiv.inv _) :=
  Module.Basis.eq_of_apply_eq fun w => by
    rw [permBasis_apply, permCross_eq, Module.Basis.reindex_apply, Equiv.inv_symm, Equiv.inv_apply]

end Published2.Links.HeckeCrossing
