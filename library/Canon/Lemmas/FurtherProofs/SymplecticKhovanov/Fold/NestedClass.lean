/-
The class of the nested matching up to isotopy.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Nested.Joined
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.ArcWord
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.Classes
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.SideBySide

/-!
# The class of the nested matching

Up to isotopy and the addition of an integer to the grading the nested matching of the symmetric
points is made of small arcs, each in the middle of the others.

## Main results

* `SeidelSmith.exists_carries_of_isNested`: the nested matching has one class up to a shift.
* `SeidelSmith.exists_toClass_of_isNested`: it is made of small arcs.
-/

open Set Function EmbeddedKahler SymplecticKhovanov FurtherTheory.SymplecticKhovanov
open scoped ContDiff

namespace SeidelSmith

variable {n : ℕ} {A B : GradedSubmanifold n}

/-- Graded submanifolds of the nested matching are isotopic up to a shift of the grading. -/
theorem exists_carries_of_isNested (hn : 1 ≤ n)
    (hA : IsNestedMatchingLagrangian n (symmetricPoints n) A.carrier)
    (hB : IsNestedMatchingLagrangian n (symmetricPoints n) B.carrier) :
    ∃ s : ℤ, Carries 1 A (B.shift s) := by
  have ht := strictMono_symmetricPoints n
  obtain ⟨s, hs⟩ := exists_areJoined_of_isNested hn (t := fun _ => symmetricPoints n) contDiff_const
    (fun _ _ => ht) hA hB A.isGrading B.isGrading
  have hγ := isBraidLoop_one ht (sum_symmetricPoints n)
  obtain ⟨p, hp⟩ := exists_hasTrace_loop hγ.1 (isConfigurationOf_real ht)
  exact ⟨s, _, _, p, hγ, hp, _, p, hγ.1.1, hp, .refl p, hs⟩

/-- **The nested matching** is made of small arcs, up to a shift of the grading. -/
theorem exists_toClass_of_isNested (hn : 1 ≤ n) {C : GradedSubmanifold 1}
    (hC : IsNestedMatchingLagrangian 1 (symmetricPoints 1) C.carrier)
    (hA : IsNestedMatchingLagrangian n (symmetricPoints n) A.carrier) :
    ∃ s : ℤ, (A.shift s).toClass hn =
      (ArcWord.nest (n - 1) 1).foldr cupClass (C.toClass le_rfl) := by
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨s, hs⟩ := exists_carries_of_isNested le_rfl hC hA
    exact ⟨s, ((toClass_eq_iff le_rfl).2 hs).symm⟩
  | succ n hn ih =>
    obtain ⟨B, hB⟩ := exists_isNested hn
    obtain ⟨s, hs⟩ := ih hB
    obtain ⟨m, hm⟩ := exists_isArc_of_isNested hn (A := B.shift s) hB hA
    refine ⟨m, (cupClass_toClass hn (by omega) hm).symm.trans ?_⟩
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [hs]
    exact congrArg (cupClass · ((ArcWord.nest q 1).foldr cupClass _)) (add_comm q 1)

end SeidelSmith
