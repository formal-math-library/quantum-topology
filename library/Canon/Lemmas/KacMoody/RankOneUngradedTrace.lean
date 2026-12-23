/-
The number of states of the three-dimensional representation of `sl₂` as an invariant of classes.
-/
import Canon.Lemmas.Bicategory.PresentedStateTotal
import Canon.Lemmas.KacMoody.RankOneThree

/-!
# The trace of the three-dimensional representation of `sl₂`

Without a grading, the trace of a 2-endomorphism on all the states of its word in the state
model of the three-dimensional representation of `sl₂` is additive on the split Grothendieck
category of Rouquier's 2-category `KacMoody.A` of `sl₂`; on the identity of a 1-morphism it is
the number of its states (`KacMoody.RankOne.exists_stateTotal_A`). The words `E E` from the
weight `-2` and `F F` from `2` have two states each.
-/

namespace KacMoody.RankOne

open CategoryTheory Bicategory PresentedBicategory

variable {k : Type*} [CommRing k]

/-- For every two weights there is an additive map on the morphisms of the split Grothendieck
category of Rouquier's 2-category of `sl₂` that sends the class of a 1-morphism to the number of
its states in the three-dimensional representation. -/
theorem exists_stateTotal_A (a b : ℤ) :
    ∃ χ : ((SplitGrothendieck.mk (A.obj k root coroot (fun _ _ => 0) a) :
          SplitGrothendieck (A k root coroot (fun _ _ => 0))) ⟶
        SplitGrothendieck.mk (A.obj k root coroot (fun _ _ => 0) b)) →+ k,
      ∀ (f : A.obj k root coroot (fun _ _ => 0) a ⟶ A.obj k root coroot (fun _ _ => 0) b),
        χ (SplitGrothendieck.classOf f) =
          ((statesOfDeg (act root) okLabel (fun _ => 0) a f.1 0).card : k) :=
  exists_stateTotal (loc_mem_states (k := k)) loc_exch stateOp_rel a b

/-- The word `E E` at the weight `-2` has two states. -/
theorem card_statesOfDeg_zero_EE :
    (statesOfDeg (act root) okLabel (fun _ => 0) (-2 : ℤ) [(1, ()), (1, ())] 0).card = 2 := by
  rw [show statesOfDeg (act root) okLabel (fun _ => 0) (-2 : ℤ) [(1, ()), (1, ())] 0 =
    {[none, some false, none], [none, some true, none]} from Finset.ext fun s => by
      rw [mem_statesOfDeg, isState_EE_iff]
      constructor
      · rintro ⟨⟨-, c, rfl⟩, -⟩
        cases c <;> simp
      · intro hs
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl <;> simp [labelsDeg]]
  rfl

/-- The states of the word `F F`: the base weight is `2`, and the middle label is `1` or `x`. -/
theorem isState_FF_iff {i j : Unit} {b : ℤ} {s : List (Option Bool)} :
    IsState (act root) okLabel b [(-1, i), (-1, j)] s ↔
      b = 2 ∧ ∃ c, s = [none, some c, none] := by
  constructor
  · intro h
    simp only [IsState, regions, regionsLeft, List.cons_append, List.nil_append,
      List.forall₂_cons_left_iff, List.forall₂_nil_left_iff, wordAct_cons, wordAct_nil] at h
    obtain ⟨c₁, l₁, h₁, ⟨c₂, l₂, h₂, ⟨c₃, l₃, h₃, rfl, rfl⟩, rfl⟩, rfl⟩ := h
    rcases c₁ with _ | c₁ <;> rcases c₂ with _ | c₂ <;> rcases c₃ with _ | c₃ <;>
      simp [okLabel, act, root] at h₁ h₂ h₃ ⊢ <;> omega
  · rintro ⟨rfl, c, rfl⟩
    simp [IsState, regions, regionsLeft, wordAct, okLabel, act, root]

/-- The word `F F` at the weight `2` has two states. -/
theorem card_statesOfDeg_zero_FF :
    (statesOfDeg (act root) okLabel (fun _ => 0) (2 : ℤ) [(-1, ()), (-1, ())] 0).card = 2 := by
  rw [show statesOfDeg (act root) okLabel (fun _ => 0) (2 : ℤ) [(-1, ()), (-1, ())] 0 =
    {[none, some false, none], [none, some true, none]} from Finset.ext fun s => by
      rw [mem_statesOfDeg, isState_FF_iff]
      constructor
      · rintro ⟨⟨-, c, rfl⟩, -⟩
        cases c <;> simp
      · intro hs
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl <;> simp [labelsDeg]]
  rfl

end KacMoody.RankOne
