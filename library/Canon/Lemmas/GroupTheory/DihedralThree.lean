import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# The dihedral group of order six

The dihedral group of order six is the symmetric group on three letters: a rotation acts on
the three residues modulo three by a translation, a reflection by a reflection.
-/

namespace DihedralGroup

/-- The permutation of the residues modulo three given by an element of the dihedral group of
order six: the rotation `r i` is the translation by `i`, and the reflection `sr i` is the
reflection `x ↦ -i - x`. -/
def toPermThree : DihedralGroup 3 → Equiv.Perm (ZMod 3)
  | r i => Equiv.addRight i
  | sr i => (Equiv.neg (ZMod 3)).trans (Equiv.addRight (-i))

/-- The action of the dihedral group of order six on the residues modulo three is
multiplicative. -/
theorem toPermThree_mul (a b : DihedralGroup 3) :
    toPermThree (a * b) = toPermThree a * toPermThree b := by
  revert a b
  decide

/-- The action of the dihedral group of order six on the residues modulo three is a bijection
onto the permutations. -/
theorem toPermThree_bijective : Function.Bijective toPermThree := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨by decide, ?_⟩
  rw [DihedralGroup.card, Fintype.card_perm, ZMod.card]
  rfl

/-- The dihedral group of order six is the symmetric group on three letters. -/
theorem nonempty_mulEquiv_perm_three : Nonempty (DihedralGroup 3 ≃* Equiv.Perm (Fin 3)) :=
  ⟨MulEquiv.ofBijective (MonoidHom.mk' toPermThree toPermThree_mul) toPermThree_bijective⟩

end DihedralGroup
