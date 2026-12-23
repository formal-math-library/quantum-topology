/-
Two lengths on the symmetric group of three letters.
-/
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign

/-!
# Lengths of permutations of three letters

* `Published3.PermThree.inversions`: the number of inversions, which is the Coxeter length.
* `Published3.PermThree.transpositions`: the least number of transpositions in a product.
* `Published3.PermThree.rank`: an order of the three transpositions.
-/

namespace Published3.PermThree

open Equiv

/-- The number of inversions of a permutation of three letters. -/
def inversions (g : Perm (Fin 3)) : ℕ :=
  (Finset.univ.filter fun p : Fin 3 × Fin 3 => p.1 < p.2 ∧ g p.2 < g p.1).card

/-- The least number of transpositions in a product equal to a permutation of three letters. -/
def transpositions (g : Perm (Fin 3)) : ℕ :=
  if g = 1 then 0 else if g.sign = -1 then 1 else 2

/-- The place of a transposition in the order `(0 1), (0 2), (1 2)`. -/
def rank (g : Perm (Fin 3)) : ℕ :=
  if g = swap 0 1 then 0 else if g = swap 0 2 then 1 else 2

end Published3.PermThree
