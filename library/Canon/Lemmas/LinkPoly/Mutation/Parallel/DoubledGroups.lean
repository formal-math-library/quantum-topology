/-
The groups of a doubled code, and turns as operations on insides.
-/
import Canon.Lemmas.LinkPoly.Mutation.Parallel.DoubleCircle
import Canon.Lemmas.LinkPoly.Mutation.Parallel.GroupTwist
import Canon.Lemmas.LinkPoly.Mutation.Parallel.TurnInvariance
import Canon.Lemmas.LinkPoly.Mutation.Parallel.TwistOutside

/-!
# The groups of a doubled code

The two copies at a mark of a code with four marks form a group of the doubled code, with one
direction, and two of the four groups enter.  A turn of the disc that keeps given directions of
eight marks acts on outsides by the same turn, and so does a twist of a group.

## Main statements

* `LinkPoly.Mutation.MarkedCode.dir_doubled_groupMark`: the directions of the groups.
* `LinkPoly.Mutation.MarkedCode.exists_two_entering`: the two entering marks.
* `LinkPoly.Mutation.MarkedCode.isAdjointable_turnBy`, `isAdjointable_groupTwist`: turns and
  twists act on outsides.
-/

namespace LinkPoly

namespace Mutation

open Diagram Descent

/-- The two points of a group are the copies of one mark. -/
theorem doubleGroup_groupMark : ∀ k : ZMod 4,
    doubleGroup (groupMark k) = k ∧ doubleGroup (groupMark k + 1) = k := by
  decide

namespace MarkedCode

variable (K : MarkedCode 4)

/-- A group of the doubled code has the direction of its mark. -/
theorem dir_doubled_groupMark (k : ZMod 4) :
    K.doubled.dir (groupMark k) = K.dir k ∧
      K.doubled.dir (groupMark k + 1) = K.doubled.dir (groupMark k) := by
  rw [K.dir_doubled, K.dir_doubled, (doubleGroup_groupMark k).1, (doubleGroup_groupMark k).2]
  exact ⟨rfl, rfl⟩

/-- Two of four marks enter. -/
theorem exists_two_entering :
    ∃ A B : ZMod 4, A ≠ B ∧ K.dir A = true ∧ K.dir B = true ∧
      ∀ e, K.dir e = true → e = A ∨ e = B := by
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod 4)))
    (fun p => K.dir p = true)
  have := card_entering_eq_card_leaving (T := K)
  simp only [Bool.not_eq_true, Finset.card_univ, ZMod.card] at hsum
  obtain ⟨A, B, hAB, h⟩ := Finset.card_eq_two.1
    (show (Finset.univ.filter fun p => K.dir p = true).card = 2 by omega)
  have hmem : ∀ e, K.dir e = true ↔ e = A ∨ e = B := fun e => by
    simpa using Finset.ext_iff.1 h e
  exact ⟨A, B, hAB, (hmem A).2 (Or.inl rfl), (hmem B).2 (Or.inr rfl), fun e => (hmem e).1⟩

variable {R : Type*} [CommRing R] {a : Rˣ} {z δ : R}

/-- **A turn that keeps the directions acts on outsides.** -/
theorem isAdjointable_turnBy (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) {d : ZMod 8 → Bool}
    {t : Fin 3} {v : Bool} (hd : ∀ p, (d (turnPoint t p) != v) = d p) :
    IsAdjointable a z δ d fun X => X.turnBy t v :=
  ⟨fun X hX => funext fun p => (dir_turnBy X t v p).trans (by rw [hX]; exact hd p),
    fun U => ⟨U.turnBy t v, fun X _ => (value_turnBy_right hδ X U t v).symm⟩⟩

/-- **A twist of a group acts on outsides.** -/
theorem isAdjointable_groupTwist (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) {d : ZMod 8 → Bool}
    (hd : ∀ k, d (groupMark k + 1) = d (groupMark k)) (k : Fin 4) (ov : Bool) :
    IsAdjointable a z δ d fun X => X.groupTwist k ov := by
  refine ⟨fun X hX => (dir_groupTwist X k ov).trans hX, fun U => ?_⟩
  obtain ⟨U', -, hU'⟩ := exists_value_twist_eq ov hδ (groupMark k) U
  refine ⟨U', fun X hX => ?_⟩
  rw [groupTwist_eq ov (canTwist_groupMark hd hX k)]
  exact hU' X _

end MarkedCode

end Mutation

end LinkPoly
