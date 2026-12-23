/-
The homomorphisms from the colouring group of a braid to a cyclic group.
-/
import Canon.Lemmas.Burau.ColouringHom
import Canon.Lemmas.Links3.Burau.ColouringGroup

/-!
# Homomorphisms from the colouring group of a braid

`Burau.colouringHomEquiv q β` lists the homomorphisms from the colouring group of a braid `β` to
`ℤ/q`, and `Published3.colouringGroupHomEquiv β A` those to any abelian group `A`.  Both read a
homomorphism as the vector of its values on the strands.  For `A = ℤ/q` the two groups, the two
sets of vectors and the two bijections are the same.

## Main results

* `Published3.Links.ColouringHom.colouringRelations_eq`: the two groups have the same relations.
* `Published3.Links.ColouringHom.mulVec_eq_and_iff`: the two sets of vectors are the same.
* `Published3.Links.ColouringHom.colouringHomEquiv_apply`: the two bijections are the same.
-/

open Matrix

namespace Published3.Links.ColouringHom

variable {n : ℕ}

/-- The two colouring groups of a braid have the same relations. -/
theorem colouringRelations_eq (β : Braid.BraidGroup (n + 1)) :
    Burau.colouringRelations β = colouringRelations β := by
  rw [Burau.colouringRelations, colouringRelations, Set.union_singleton, colouringMatrix_eq_rep]
  rfl

/-- The vectors over `ℤ/q` that the Burau matrix at `t = -1` fixes and whose first entry is zero are
the colourings in `ℤ/q` whose first strand has the colour `0`. -/
theorem mulVec_eq_and_iff (q : ℕ) (β : Braid.BraidGroup (n + 1)) (c : Fin (n + 1) → ZMod q) :
    ((Burau.rep (-1 : (ZMod q)ˣ) 1 (n + 1) β).val *ᵥ c = c ∧ c 0 = 0) ↔
      c 0 = 0 ∧ ∀ k, c k = ∑ l, colouringMatrix β k l • c l := by
  rw [and_comm, ← colouringMatrix_map, funext_iff]
  refine and_congr_right fun _ => forall_congr' fun k => eq_comm.trans ?_
  simp [mulVec, dotProduct]

/-- **The bijections agree.**  The two bijections take a homomorphism from the colouring group of a
braid to `ℤ/q` to the same vector. -/
theorem colouringHomEquiv_apply (q : ℕ) (β : Braid.BraidGroup (n + 1))
    (g : ((Fin (n + 1) → ℤ) ⧸ Burau.colouringRelations β) →+ ZMod q) :
    (Burau.colouringHomEquiv q β g : Fin (n + 1) → ZMod q) =
      colouringGroupHomEquiv β (ZMod q)
        (g.comp (QuotientAddGroup.quotientAddEquivOfEq (colouringRelations_eq β)).symm) :=
  rfl

end Published3.Links.ColouringHom
