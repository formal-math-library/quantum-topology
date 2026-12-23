/-
The lifts of a merge and a split at spread weights.
-/
import Canon.Lemmas.FoamCategories.BulletClosed.Lift
import Canon.Lemmas.FoamCategories.BulletClosed.SpreadWeight
import Canon.Lemmas.FoamCategories.BulletClosed.ThinTravel
import Canon.Lemmas.FoamCategories.BulletClosed.TravelDegree

/-!
# Lifts of vertices

A merge lifts to a travelling strand and a split to the word back, by mates.  A split with a
front edge of label `1` is its lift.

* `FoamCat.mergeTravel`, `FoamCat.mergeIncl`, `FoamCat.mergeProj`: the lift of a merge.
* `FoamCat.IsSplitLift`, `FoamCat.splitLift`: a lift of a split, chosen once.
* `FoamCat.isWordLift_merge`, `FoamCat.isSplitLift_splitLift`: both are lifts.
-/

universe u

open PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable (k : Type u) [CommRing k] (n m : ℕ) (A : List ℕ) (a b : ℕ) (B : List ℕ)

/-- The word that merges `b` into `a` after the labels `A`. -/
abbrev mergeTravel : List (Letter (Fin (m - 1))) :=
  travelWord m (spreadSlots A).length b (2 * a - 1)

/-- From a merge to the ladder of its word. -/
def mergeIncl : FoamCell k :=
  travelSplit k (List.replicate (2 * b - 1) 0 ++ spreadSlots B) (spreadSlots A) a b (2 * a - 1)

/-- From the ladder of the word of a merge to the merge. -/
def mergeProj : FoamCell k :=
  travelMerge k (List.replicate (2 * b - 1) 0 ++ spreadSlots B) (spreadSlots A) a b (2 * a - 1)

/-- The foams `p` lift the split of `a + b` to the word back, the zip and the cap come from
diagrams, and nothing is retracted if `b = 1`. -/
def IsSplitLift (p : FoamCell k × FoamCell k) : Prop :=
  IsWordLift k n (spreadWeight m (A ++ [a + b] ++ B)) (spreadWeight m (A ++ [a, b] ++ B))
      (reverseWord (mergeTravel m A a b)) (splitWord A a b) p.1 p.2 ∧
    FromDiagram k n (spreadWeight m (A ++ [a, b] ++ B)) []
      (reverseWord (mergeTravel m A a b) ++ mergeTravel m A a b)
      (pieceCell k A (.zip a b) B * (PresentedBicategory.whisk k [] (mergeWord A a b) p.1 *
        PresentedBicategory.whisk k (rungWord n (reverseWord (mergeTravel m A a b))
          (spreadWeight m (A ++ [a + b] ++ B))) [] (mergeIncl k A a b B))) ∧
    FromDiagram k n (spreadWeight m (A ++ [a + b] ++ B))
      (mergeTravel m A a b ++ reverseWord (mergeTravel m A a b)) []
      ((PresentedBicategory.whisk k (rungWord n (mergeTravel m A a b)
          (spreadWeight m (A ++ [a, b] ++ B))) [] p.2 *
        PresentedBicategory.whisk k [] (splitWord A a b) (mergeProj k A a b B)) *
          pieceCell k A (.cap a b) B) ∧
    (b = 1 → p.1 = 1 ∧ p.2 = 1)

open scoped Classical in
/-- The lift of a split, with a homogeneous inclusion. -/
def splitLift : FoamCell k × FoamCell k :=
  Classical.epsilon fun p => IsSplitLift k n m A a b B p ∧ ∃ d, FoamHomogeneous.IsDeg p.1 d

variable {k n m A a b B}

/-- Vertices and pieces at spread slots are those at the labels. -/
theorem spreadSlots_congr (A B : List ℕ) (a b : ℕ) :
    mergeWord (spreadSlots A) a b = mergeWord A a b ∧
      splitWord (spreadSlots A) a b = splitWord A a b ∧
      ∀ π, pieceCell k (spreadSlots A) π (List.replicate (2 * b - 1) 0 ++ spreadSlots B) =
        pieceCell k A π B := by
  refine ⟨by simp [mergeWord, eraseZeros_spreadSlots], by simp [splitWord, eraseZeros_spreadSlots],
    fun π => pieceCell_congr π (eraseZeros_spreadSlots A) ?_⟩
  rw [eraseZeros_append, eraseZeros_spreadSlots]
  simp [eraseZeros]

/-- **The lift of a merge.** -/
theorem isWordLift_merge (h : FitLabels n m (A ++ [a, b] ++ B)) (hab : a + b ≤ n) :
    IsWordLift k n (spreadWeight m (A ++ [a, b] ++ B)) (spreadWeight m (A ++ [a + b] ++ B))
      (mergeTravel m A a b) (mergeWord A a b) (mergeIncl k A a b B) (mergeProj k A a b B) := by
  obtain ⟨-, hw, hact, hr⟩ := h.merge_travel hab
  set R := List.replicate (2 * b - 1) 0 ++ spreadSlots B
  have ho : weightLabels n (spreadWeight m (A ++ [a, b] ++ B)) =
      some (eraseZeros (spreadSlots A ++ [a, b] ++ R)) := by
    rw [weightLabels, if_pos h.isBounded, h.labels_eq, FitLabels.spreadSlots_pair,
      (eraseZeros_travel (R := R) (spreadSlots A) a b (2 * a - 1)).2]
  obtain ⟨hM, hS⟩ := travel_mem (k := k) (n := n) (R := R) (j := 2 * a - 1) (P := spreadSlots A)
    hab
  have hwm := (spreadSlots_congr (k := k) A B a b).1
  rw [← ho, hwm] at hM hS
  refine ⟨hw, hact, ?_, by rw [hr]; exact hS, by rw [hr]; exact hM, ?_, ?_⟩
  · rw [h.weightLabels_eq, (h.merge hab).weightLabels_eq, ← h.eraseZeros_eq,
      ← (h.merge hab).eraseZeros_eq, wordAct_mergeWord A a b B hab]
  · have e := travelSplit_mul_travelMerge (k := k) (n := n) (R := R) (j := 2 * a - 1)
      (P := spreadSlots A) hab
    rwa [← ho, hwm] at e
  · exact fromDiagram_travelIdempotent h.isBounded
      (by rw [h.labels_eq, FitLabels.spreadSlots_pair]) hab

/-- A split has a lift with a homogeneous inclusion. -/
theorem exists_isSplitLift (h : FitLabels n m (A ++ [a, b] ++ B)) (hab : a + b ≤ n) :
    ∃ p, IsSplitLift k n m A a b B p ∧ ∃ d, FoamHomogeneous.IsDeg p.1 d := by
  obtain ⟨hx, hw, hact, hr⟩ := h.merge_travel hab
  have hW := isWebAdjoint_merge (k := k) A a b B hab
  rw [h.eraseZeros_eq, (h.merge hab).eraseZeros_eq, ← h.weightLabels_eq,
    ← (h.merge hab).weightLabels_eq] at hW
  by_cases hb : b = 1
  swap
  · obtain ⟨d, hd⟩ := Supplements.exists_isDeg_travelMerge (k := k)
      (R := List.replicate (2 * b - 1) 0 ++ spreadSlots B) (2 * a - 1) (spreadSlots A) a b
    obtain ⟨u', v', h₁, h₂, h₃, h₄⟩ := (isWordLift_merge (k := k) h hab).exists_mate hx hW hd
      (FoamHomogeneous.isDeg_pieceCell ..)
    exact ⟨(u', v'), ⟨h₁, h₂, h₃, fun e => absurd e hb⟩, h₄⟩
  subst hb
  obtain ⟨s₁, s₂, s₃, s₄, -, -⟩ := thinTravel_spec (k := k) (j := 2 * a - 1) (P := spreadSlots A)
    (R := List.replicate (2 * 1 - 1) 0 ++ spreadSlots B) h.isBounded
    (by rw [h.labels_eq, FitLabels.spreadSlots_pair]) hab
  obtain ⟨-, ew, eπ⟩ := spreadSlots_congr (k := k) A B a 1
  rw [eπ] at s₃ s₄
  rw [hact] at s₁ s₂ s₄
  rw [ew] at s₂
  obtain ⟨t₁, t₂, t₃⟩ := travel_one (k := k)
    (R := List.replicate (2 * 1 - 1) 0 ++ spreadSlots B) (2 * a - 1) (spreadSlots A) a
  refine ⟨(1, 1), ⟨⟨s₁, ?_, hW.act_right, ?_, ?_, .of_eq (one_mul 1),
    by rw [one_mul]; exact .one⟩, ?_, ?_, fun _ => ⟨rfl, rfl⟩⟩, 0, FoamHomogeneous.isDeg_one⟩
  · rw [← hact]; exact wordAct_reverseWord _ _
  · rw [s₂]; exact one_mem_cells _ _
  · rw [s₂]; exact one_mem_cells _ _
  · simp only [mergeIncl, t₃, map_one, mul_one]
    exact s₃
  · simp only [mergeProj, t₂, map_one, one_mul]
    exact s₄

/-- **The chosen lift of a split is one.** -/
theorem isSplitLift_splitLift (h : FitLabels n m (A ++ [a, b] ++ B)) (hab : a + b ≤ n) :
    IsSplitLift k n m A a b B (splitLift k n m A a b B) :=
  (Classical.epsilon_spec (exists_isSplitLift h hab)).1

/-- The cup and the unzip of a thin edge in front come from diagrams. -/
theorem fromDiagram_cup_unzip_one (h : FitLabels n m (A ++ [a, 1] ++ B)) (ha : a + 1 ≤ n) :
    FromDiagram k n (spreadWeight m (A ++ [a + 1] ++ B)) []
        (mergeTravel m A a 1 ++ reverseWord (mergeTravel m A a 1)) (pieceCell k A (.cup a 1) B) ∧
      FromDiagram k n (spreadWeight m (A ++ [a, 1] ++ B))
        (reverseWord (mergeTravel m A a 1) ++ mergeTravel m A a 1) []
        (pieceCell k A (.unzip a 1) B) := by
  obtain ⟨-, -, hact, -⟩ := h.merge_travel ha
  obtain ⟨-, -, -, -, s₅, s₆⟩ := thinTravel_spec (k := k) (j := 2 * a - 1) (P := spreadSlots A)
    (R := List.replicate (2 * 1 - 1) 0 ++ spreadSlots B) h.isBounded
    (by rw [h.labels_eq, FitLabels.spreadSlots_pair]) ha
  rw [(spreadSlots_congr (k := k) A B a 1).2.2] at s₅ s₆
  rw [hact] at s₅
  exact ⟨s₅, s₆⟩

end FoamCat
