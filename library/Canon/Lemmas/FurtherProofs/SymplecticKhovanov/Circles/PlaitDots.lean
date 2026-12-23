/-
The cohomology with dots of plaits.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Circles.ClassTriangle
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Circles.EdgeRanks
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.Plaits
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.TwoSphere.Basis

/-!
# The cohomology with dots of plaits

The Floer cohomology of two plaits, with its dots, belongs to the calculus of small arcs and half
twists.

## Main definitions

* `SeidelSmith.arcPlait`: the plait of one arc.
* `SeidelSmith.plaitDots F`: the cohomology with dots of two plaits.

## Main results

* `SeidelSmith.isTurning_ranks_plaitDots`: half twists of small arcs keep the ranks.
-/

open SymplecticKhovanov

noncomputable section

attribute [local instance] SeidelSmith.DottedSpace.addCommGroup SeidelSmith.DottedSpace.module

namespace SeidelSmith

variable (F : Type) [Field F]

/-- The plait of one arc. -/
def arcPlait : {X // IsPlait X} :=
  ⟨(exists_isNested le_rfl).choose.toClass le_rfl,
    .nested le_rfl (exists_isNested le_rfl).choose_spec⟩

/-- **The cohomology with dots of plaits.** -/
def plaitDots : (plaitCalculus F).Dots F where
  value A B := dottedClass F A B
  arc := arcPlait
  value_twist := dottedClass_twist
  value_cup_left := dottedClass_cup_left
  value_cup_right := dottedClass_cup_right
  value_turn _ := dottedClass_turn
  triangle {_ _ A _} _ hs hi := dottedClass_triangle hs hi (A.2.cupClass_cupClass le_rfl hi)
  size_arc := rfl
  cup_arc := by
    have h := (exists_isNested le_rfl).choose_spec
    obtain ⟨L, hL⟩ := exists_isArc le_rfl (Nat.zero_le 2) (exists_isNested le_rfl).choose
    obtain ⟨M, hM⟩ := exists_isArc le_rfl (le_refl 2) (exists_isNested le_rfl).choose
    exact Subtype.ext ((cupClass_toClass le_rfl (le_refl 2) hM).trans (((toClass_eq_iff _).2
      (hL.carries_one_of_isNested h hM)).symm.trans
        (cupClass_toClass le_rfl (Nat.zero_le 2) hL).symm))
  exists_basis := exists_basis_dottedClass F (exists_isNested le_rfl).choose_spec

/-- **Half twists of small arcs** keep the ranks. -/
theorem isTurning_ranks_plaitDots : (plaitDots F).ranks.IsTurning where
  left hs hi := (dottedClass_turn (F := F) hs hi).finrank_eq
  right hs hi := (dottedClass_turn_snd F hs hi).finrank_eq

end SeidelSmith
