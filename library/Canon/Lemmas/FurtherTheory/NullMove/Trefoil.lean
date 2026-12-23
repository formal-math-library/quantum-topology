/-
The trefoil can be coloured with three colours and the unknot cannot.
-/
import Canon.Lemmas.Knot.GroupHomCount
import Canon.Lemmas.Knot.UnknotGroup
import Canon.Lemmas.StatementNotions.NullType.Colourable

/-!
# Colourings of the trefoil and of the unknot

The group of the trefoil has a homomorphism to the permutations of three letters with
non-commutative image; the group of the unknot is commutative.

## Main results

* `FurtherTheory.NullMove.isColourable_trefoil`, `FurtherTheory.NullMove.not_isColourable_unknot`.
-/

open Equiv StatementNotions.NullType

namespace FurtherTheory.NullMove

/-- The trefoil can be coloured with three colours. -/
theorem isColourable_trefoil :
    IsColourable (Perm (Fin 3)) (Knot.torusKnot 2 3 (by decide)).complement := by
  have := Knot.pathConnectedSpace_complement_torusKnot 2 3 (by decide)
  obtain ⟨x⟩ : Nonempty (Knot.torusKnot 2 3 (by decide)).complement := inferInstance
  obtain ⟨e⟩ := Knot.nonempty_mulEquiv_fundamentalGroup_complement_torusKnot 2 3 (by decide) x
  obtain ⟨φ, hφ⟩ := (PresentedGroup.zpowRelatorHomEquiv 2 3 (Perm (Fin 3))).surjective
    ⟨(swap 0 1, finRotate 3), by decide⟩
  refine ⟨x, φ.comp e.toMonoidHom, e.symm (PresentedGroup.of 0), e.symm (PresentedGroup.of 1), ?_⟩
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply,
    show φ (PresentedGroup.of 0) = swap 0 1 from congrArg (fun g => g.1.1) hφ,
    show φ (PresentedGroup.of 1) = finRotate 3 from congrArg (fun g => g.1.2) hφ]
  decide

/-- The unknot, whose group is commutative, cannot. -/
theorem not_isColourable_unknot : ¬ IsColourable (Perm (Fin 3)) Knot.unknot.toSphere.complement :=
  fun ⟨x, φ, g, g', h⟩ => h (by
    rw [← map_mul, ← map_mul]
    exact congrArg φ (Knot.unknotGroup_mul_comm x g g'))

end FurtherTheory.NullMove
