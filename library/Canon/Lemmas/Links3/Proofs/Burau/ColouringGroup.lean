import Canon.Lemmas.Burau.Alexander
import Canon.Lemmas.Burau.ColouringGroup
import Canon.Lemmas.Burau.Rep
import Canon.Published3.Burau.ColouringGroup

/-!
# The relations of the colouring group of a closed braid

The proofs present the colouring group of the closure of a braid by the subgroup
`Burau.colouringRelations` of relations. It is the subgroup by which the official group
`Published3.colouringGroup` is a quotient.

## Main results

* `Published3.Links.ColouringGroup.colouringMatrix_eq`: the Burau matrix at `t = -1`.
* `Published3.Links.ColouringGroup.colouringRelations_eq`: the relations.
* `Published3.Links.ColouringGroup.quotientEquiv`: the quotient is the official group.
-/

namespace Published3.Links.ColouringGroup

/-- The official Burau matrix at `t = -1` is the one of the proofs. -/
theorem colouringMatrix_eq {n : ℕ} (β : Braid.BraidGroup n) :
    colouringMatrix β = (Burau.rep (-1 : ℤˣ) 1 n β : Matrix (Fin n) (Fin n) ℤ) := by
  have h : Units.map (LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1) : LaurentPolynomial ℤ →* ℤ)
      Burau.tUnit = -1 := Units.ext (by simp [Burau.tUnit_val])
  rw [colouringMatrix, Burau.burau_eq_rep, ← Burau.rep_map, h, map_one]

/-- **The relations of the colouring group.** The two subgroups of relations are equal. -/
theorem colouringRelations_eq {n : ℕ} (β : Braid.BraidGroup (n + 1)) :
    Burau.colouringRelations β = Published3.colouringRelations β := by
  rw [Burau.colouringRelations, Published3.colouringRelations, Set.union_singleton,
    colouringMatrix_eq]
  rfl

/-- **The colouring group.** The quotient of `ℤ ^ (n + 1)` by the relations of the proofs is the
official colouring group, with the same classes of vectors. -/
def quotientEquiv {n : ℕ} (β : Braid.BraidGroup (n + 1)) :
    (Fin (n + 1) → ℤ) ⧸ Burau.colouringRelations β ≃+ colouringGroup β :=
  QuotientAddGroup.quotientAddEquivOfEq (colouringRelations_eq β)

/-- The isomorphism of the colouring groups sends the class of a vector to its class. -/
theorem quotientEquiv_mk {n : ℕ} (β : Braid.BraidGroup (n + 1)) (x : Fin (n + 1) → ℤ) :
    quotientEquiv β (QuotientAddGroup.mk x) = QuotientAddGroup.mk x :=
  rfl

end Published3.Links.ColouringGroup
