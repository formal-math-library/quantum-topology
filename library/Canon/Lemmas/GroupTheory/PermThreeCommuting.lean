/-
The classes of the pairs of commuting permutations of three letters under conjugation.
-/
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Classes of commuting pairs of permutations of three letters

The `18` pairs of commuting elements of the symmetric group on three letters fall into eight
classes under simultaneous conjugation: with `t` a transposition and `c` a cycle of length
three, the classes of `(1, 1)`, `(1, t)`, `(1, c)`, `(t, 1)`, `(t, t)`, `(c, 1)`, `(c, c)` and
`(c, c⁻¹)`.  Eight is the number of the isomorphism classes of the flat bundles on the torus
with this group.

## Main definitions and results

* `Equiv.Perm.commutingPairsFinThree`: the eight pairs.
* `Equiv.Perm.exists_conj_mem_commutingPairsFinThree`,
  `Equiv.Perm.eq_of_conj_commutingPairsFinThree`: every pair of commuting permutations is
  conjugate to exactly one of them.
* `Equiv.Perm.card_commutingPairsFinThree`: they are eight pairs of commuting permutations.
-/

namespace Equiv.Perm

/-- Eight pairs of commuting permutations of three letters: with `t` a transposition and `c` a
cycle of length three, the pairs `(1, 1)`, `(1, t)`, `(1, c)`, `(t, 1)`, `(t, t)`, `(c, 1)`,
`(c, c)` and `(c, c⁻¹)`. -/
def commutingPairsFinThree : Finset (Perm (Fin 3) × Perm (Fin 3)) :=
  {(1, 1), (1, Equiv.swap 0 1), (1, finRotate 3), (Equiv.swap 0 1, 1),
    (Equiv.swap 0 1, Equiv.swap 0 1), (finRotate 3, 1), (finRotate 3, finRotate 3),
    (finRotate 3, (finRotate 3)⁻¹)}

/-- No two of the eight pairs are conjugate. -/
theorem eq_of_conj_commutingPairsFinThree :
    ∀ q ∈ commutingPairsFinThree, ∀ q' ∈ commutingPairsFinThree,
      (∃ g : Perm (Fin 3), q' = (g * q.1 * g⁻¹, g * q.2 * g⁻¹)) → q' = q := by
  decide

/-- Every pair of commuting permutations of three letters is conjugate to one of the eight
pairs. -/
theorem exists_conj_mem_commutingPairsFinThree :
    ∀ p : Perm (Fin 3) × Perm (Fin 3), p.1 * p.2 = p.2 * p.1 →
      ∃ q ∈ commutingPairsFinThree, ∃ g : Perm (Fin 3), q = (g * p.1 * g⁻¹, g * p.2 * g⁻¹) := by
  decide

/-- The eight pairs are pairs of commuting permutations, and they are eight. -/
theorem card_commutingPairsFinThree :
    Nat.card {p : {p : Perm (Fin 3) × Perm (Fin 3) // p.1 * p.2 = p.2 * p.1} //
      p.1 ∈ commutingPairsFinThree} = 8 := by
  rw [Nat.card_eq_fintype_card]
  decide

end Equiv.Perm
