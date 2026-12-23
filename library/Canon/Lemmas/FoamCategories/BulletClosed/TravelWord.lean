/-
A block of strands that travels through zeros into a merge.
-/
import Canon.Lemmas.FoamCategories.BulletClosed.BlockDiagrams

/-!
# A thick strand that travels through zeros

A label `b` moves to the left through zeros, one block of `b` equal letters a step, and is merged
with the label `A`.  The ladder of this word retracts onto the merge: the steps through zeros are
thick rungs without vertices.

* `FoamCat.travelWord`, `FoamCat.travelLadder`: the word and its ladder.
* `FoamCat.travelMerge`, `FoamCat.travelSplit`: between the ladder and the merge.
* `FoamCat.travelWord_spec`: the weights and the ladder of the word.
* `FoamCat.travelSplit_mul_travelMerge`, `FoamCat.fromDiagram_travelIdempotent`: the retract, its
  idempotent coming from a diagram.
-/

universe u

open PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

/-- `r` letters `E` of the node at the position `i`, or none if there is no such node. -/
def blockAt (m i r : ℕ) : List (Letter (Fin (m - 1))) :=
  if h : i < m - 1 then List.replicate r (1, ⟨i, h⟩) else []

/-- A strand `b` at the position `S + j + 1` moves to the position `S`. -/
def travelWord (m S b : ℕ) : ℕ → List (Letter (Fin (m - 1)))
  | 0 => blockAt m S b
  | j + 1 => blockAt m S b ++ travelWord m (S + 1) b j

/-- The ladder of `travelWord` from `P`, `A`, `j` zeros, `b`. -/
def travelLadder (P : List ℕ) (A b : ℕ) : ℕ → List WebStep
  | 0 => ladder P A b 0
  | j + 1 => ladder P A b 0 ++ travelLadder (P ++ [A]) 0 b j

variable (k : Type u) [CommRing k] (R : List ℕ)

/-- From the ladder of a travelling strand to the merge. -/
def travelMerge (P : List ℕ) (A b : ℕ) : ℕ → FoamCell k
  | 0 => thickMerge k P A R b 0
  | j + 1 => whisk k (ladder P A b 0) [] (travelMerge (P ++ [A]) 0 b j) *
      thickMerge k P A (List.replicate (j + 1) 0 ++ R) b 0

/-- From the merge to the ladder of a travelling strand. -/
def travelSplit (P : List ℕ) (A b : ℕ) : ℕ → FoamCell k
  | 0 => thickSplit k P A R b 0 * ladderStair k P A R b 0
  | j + 1 => thickSplit k P A (List.replicate (j + 1) 0 ++ R) b 0 *
      ladderStair k P A (List.replicate (j + 1) 0 ++ R) b 0 *
      whisk k (ladder P A b 0) [] (travelSplit (P ++ [A]) 0 b j)

variable {k} {n m : ℕ} {R}

/-- An upright taking all of its right neighbour by one rung is the merge. -/
theorem eRung_full (P : List ℕ) (A b : ℕ) : eRung P A 0 b = mergeWord P A b := by
  simp [eRung, splitWord]

/-- The labels under a travelling strand, zeros erased. -/
theorem eraseZeros_travel (P : List ℕ) (A b j : ℕ) :
    eraseZeros (P ++ [A] ++ [0, b] ++ R) = eraseZeros (P ++ [A, b] ++ R) ∧
      eraseZeros (P ++ A :: (List.replicate j 0 ++ b :: R)) = eraseZeros (P ++ [A, b] ++ R) := by
  constructor <;> simp [eraseZeros, List.filter_cons]

/-- **The word of a travelling strand**: its weights and its ladder. -/
theorem travelWord_spec : ∀ {j : ℕ} {P : List ℕ} {A b : ℕ} {lam : Fin m → ℤ},
    IsBounded n lam → labels lam = P ++ A :: (List.replicate j 0 ++ b :: R) → A + b ≤ n →
    (∀ l ∈ travelWord m P.length b j, l.1 = 1) ∧
      WordBounded n (travelWord m P.length b j) lam ∧
      labels (wordAct (act (glRoot m)) (travelWord m P.length b j) lam) =
        P ++ (A + b) :: (List.replicate (j + 1) 0 ++ R) ∧
      rungWord n (travelWord m P.length b j) lam = travelLadder P A b j
  | 0, P, A, b, lam, h, hd, hA => by
    have hlt : P.length < m - 1 := by
      have e := congrArg List.length hd
      simp [labels] at e
      omega
    obtain ⟨hw, -, hl, hr⟩ := rungWord_replicate_of_cut (i := ⟨P.length, hlt⟩) (L := P) rfl
      (r := b) (f := 0) h (A := A) (R := R) (by simpa using hd) hA
    rw [travelWord, blockAt, dif_pos hlt]
    exact ⟨fun l hl' => by rw [List.eq_of_mem_replicate hl'], hw, by simpa using hl, hr⟩
  | j + 1, P, A, b, lam, h, hd, hA => by
    have hlt : P.length < m - 1 := by
      have e := congrArg List.length hd
      simp [labels] at e
      omega
    obtain ⟨h₁, hw, hl, hr⟩ := travelWord_spec (j := j) (P := P ++ [A]) (A := 0) (b := b) h
      (by rw [hd]; simp [List.replicate_succ]) (by omega)
    rw [List.length_append, List.length_singleton] at h₁ hw hl hr
    obtain ⟨hw', -, hl', hr'⟩ := rungWord_replicate_of_cut (i := ⟨P.length, hlt⟩) (L := P) rfl
      (r := b) (f := 0) hw.target (A := A) (R := List.replicate (j + 1) 0 ++ R)
      (by rw [hl]; simp) hA
    rw [travelWord, blockAt, dif_pos hlt]
    refine ⟨fun l hl => ?_, (Translation.good_append _ _).2 ⟨hw, hw'⟩, ?_, ?_⟩
    · rcases List.mem_append.1 hl with hl | hl
      · rw [List.eq_of_mem_replicate hl]
      · exact h₁ _ hl
    · rw [wordAct_append, hl']
      simp [List.replicate_succ]
    · rw [rungWord_append, hr, hr', travelLadder]

/-- The ladder of a travelling strand leads to the merged labels. -/
theorem wordAct_travelLadder : ∀ {j : ℕ} {P : List ℕ} {A b : ℕ}, A + b ≤ n →
    wordAct (webAct n) (travelLadder P A b j) (some (eraseZeros (P ++ [A, b] ++ R))) =
      some (eraseZeros (P ++ [A + b] ++ R))
  | 0, P, A, b, h => by
    have e := wordAct_ladder (n := n) (L := P) (A := A) (R := R) (r := b) (f := 0) h
    simp only [ladderLabels, Nat.add_zero] at e
    rw [travelLadder, e]
    simp [eraseZeros, List.filter_cons]
  | j + 1, P, A, b, h => by
    have e := wordAct_ladder (n := n) (L := P) (A := A) (R := R) (r := b) (f := 0) h
    simp only [ladderLabels, Nat.add_zero] at e
    rw [travelLadder, wordAct_append, ← (eraseZeros_travel P A b 0).1,
      wordAct_travelLadder (P := P ++ [A]) (A := 0) (by omega),
      show eraseZeros (P ++ [A] ++ [0 + b] ++ R) = eraseZeros (P ++ [A, b] ++ R) by simp, e]
    simp [eraseZeros, List.filter_cons]

/-- Zeros under the right labels are erased. -/
theorem ladderLabels_travel (P : List ℕ) (A b j : ℕ) :
    ladderLabels P A b 0 (List.replicate j 0 ++ R) = some (eraseZeros (P ++ [A, b] ++ R)) := by
  simp [ladderLabels, eraseZeros, List.filter_cons]

/-- Between the ladder of a travelling strand and the merge are foams. -/
theorem travel_mem : ∀ {j : ℕ} {P : List ℕ} {A b : ℕ}, A + b ≤ n →
    travelMerge k R P A b j ∈ foamCells k n (some (eraseZeros (P ++ [A, b] ++ R)))
        (travelLadder P A b j) (mergeWord P A b) ∧
      travelSplit k R P A b j ∈ foamCells k n (some (eraseZeros (P ++ [A, b] ++ R)))
        (mergeWord P A b) (travelLadder P A b j)
  | 0, P, A, b, h => by
    have ho := ladderLabels_travel (R := R) P A b 0
    rw [List.replicate_zero, List.nil_append] at ho
    rw [← ho, ← eRung_full]
    exact ⟨thickMerge_mem h (by omega), mul_mem_cells (thickSplit_mem h (by omega))
      (ladderStair_mem h)⟩
  | j + 1, P, A, b, h => by
    obtain ⟨hM, hS⟩ := travel_mem (j := j) (P := P ++ [A]) (A := 0) (b := b) (by omega)
    rw [(eraseZeros_travel P A b 0).1, mergeWord_eq_nil _ _ _ (.inl rfl)] at hM hS
    have h₁ := thickMerge_mem (k := k) (n := n) (L := P) (A := A)
      (R := List.replicate (j + 1) 0 ++ R) (r := b) (f := 0) h (by omega)
    have h₂ := mul_mem_cells (thickSplit_mem (k := k) (n := n) (L := P) (A := A)
      (R := List.replicate (j + 1) 0 ++ R) (r := b) (f := 0) h (by omega)) (ladderStair_mem h)
    rw [ladderLabels_travel, eRung_full] at h₁ h₂
    exact ⟨mul_mem_cells (whisk_mem _ _ hM rfl (by simp [travelLadder]) (by simp)) h₁,
      mul_mem_cells h₂ (whisk_mem _ _ hS rfl (by simp) (by simp [travelLadder]))⟩

/-- **The retraction** onto the merge. -/
theorem travelSplit_mul_travelMerge : ∀ {j : ℕ} {P : List ℕ} {A b : ℕ}, A + b ≤ n →
    FoamEq k n (some (eraseZeros (P ++ [A, b] ++ R))) (mergeWord P A b) (mergeWord P A b)
      (travelSplit k R P A b j * travelMerge k R P A b j) 1
  | 0, P, A, b, h => by
    have ho := ladderLabels_travel (R := R) P A b 0
    rw [List.replicate_zero, List.nil_append] at ho
    rw [← ho, ← eRung_full]
    exact thickSplit_mul_stair_mul_thickMerge h (by omega)
  | j + 1, P, A, b, h => by
    have ih := travelSplit_mul_travelMerge (j := j) (P := P ++ [A]) (A := 0) (b := b)
      (by omega)
    rw [(eraseZeros_travel P A b 0).1, mergeWord_eq_nil _ _ _ (.inl rfl)] at ih
    have h₁ := thickMerge_mem (k := k) (n := n) (L := P) (A := A)
      (R := List.replicate (j + 1) 0 ++ R) (r := b) (f := 0) h (by omega)
    have h₂ := mul_mem_cells (thickSplit_mem (k := k) (n := n) (L := P) (A := A)
      (R := List.replicate (j + 1) 0 ++ R) (r := b) (f := 0) h (by omega)) (ladderStair_mem h)
    have e₂ := thickSplit_mul_stair_mul_thickMerge (k := k) (n := n) (L := P) (A := A)
      (R := List.replicate (j + 1) 0 ++ R) (r := b) (f := 0) h (by omega)
    rw [ladderLabels_travel, eRung_full] at h₁ h₂ e₂
    have e₁ := FoamEq.mul_left h₂ ((ih.whisk (o := some (eraseZeros (P ++ [A, b] ++ R)))
      (ladder P A b 0) [] rfl (X := ladder P A b 0) (Y := ladder P A b 0) (by simp)
        (by simp)).mul_right h₁)
    simp only [travelSplit, travelMerge, map_mul, map_one, one_mul, mul_assoc] at e₁ e₂ ⊢
    exact e₁.trans e₂

/-- **The idempotent of a travelling strand comes from a diagram.** -/
theorem fromDiagram_travelIdempotent : ∀ {j : ℕ} {P : List ℕ} {A b : ℕ} {lam : Fin m → ℤ},
    IsBounded n lam → labels lam = P ++ A :: (List.replicate j 0 ++ b :: R) → A + b ≤ n →
    FromDiagram k n lam (travelWord m P.length b j) (travelWord m P.length b j)
      (travelMerge k R P A b j * travelSplit k R P A b j)
  | 0, P, A, b, lam, h, hd, hA => by
    have hlt : P.length < m - 1 := by
      have e := congrArg List.length hd
      simp [labels] at e
      omega
    rw [travelWord, blockAt, dif_pos hlt]
    exact fromDiagram_thickIdempotent (i := ⟨P.length, hlt⟩) (L := P) rfl h (by simpa using hd) hA
      (by omega)
  | j + 1, P, A, b, lam, h, hd, hA => by
    have hlt : P.length < m - 1 := by
      have e := congrArg List.length hd
      simp [labels] at e
      omega
    have hd' : labels lam = P ++ [A] ++ 0 :: (List.replicate j 0 ++ b :: R) := by
      rw [hd]; simp [List.replicate_succ]
    obtain ⟨-, hw, hl, hr⟩ := travelWord_spec (j := j) (P := P ++ [A]) (A := 0) (b := b) h hd'
      (by omega)
    have ih := fromDiagram_travelIdempotent (j := j) (P := P ++ [A]) (A := 0) (b := b)
      h hd' (by omega)
    rw [List.length_append, List.length_singleton] at hw hl hr ih
    have hdB : labels (wordAct (act (glRoot m)) (travelWord m (P.length + 1) b j) lam) =
        P ++ A :: (b + 0) :: (List.replicate (j + 1) 0 ++ R) := by rw [hl]; simp
    have hB := fromDiagram_thickIdempotent (k := k) (i := ⟨P.length, hlt⟩) (L := P) rfl hw.target
      hdB hA (by omega)
    obtain ⟨-, -, -, hrB⟩ := rungWord_replicate_of_cut (i := ⟨P.length, hlt⟩) (L := P) rfl
      hw.target hdB hA
    have t₁ := hB.whisk [] (travelWord m (P.length + 1) b j) hw rfl
    rw [hr] at t₁
    have t₂ := ih.whisk (List.replicate b ((1 : ℤˣ), (⟨P.length, hlt⟩ : Fin (m - 1)))) []
      h (by rw [wordAct_nil])
    simp only [List.append_nil, List.nil_append, rungWord, hrB] at t₁ t₂
    rw [travelWord, blockAt, dif_pos hlt]
    refine (t₂.mul (t₁.mul t₂)).congr ?_
    have hE : weightLabels n lam = some (eraseZeros (P ++ [A, b] ++ R)) := by
      rw [weightLabels, if_pos h, hd, (eraseZeros_travel P A b (j + 1)).2]
    rw [hE, rungWord_append, hrB, hr]
    set o := some (eraseZeros (P ++ [A, b] ++ R))
    set R' := List.replicate (j + 1) 0 ++ R
    set lad := ladder P A b 0
    set tl := travelLadder (P ++ [A]) 0 b j
    obtain ⟨mM, mS⟩ := travel_mem (k := k) (n := n) (R := R) (j := j) (P := P ++ [A]) (A := 0)
      (b := b) (by omega)
    have eI := travelSplit_mul_travelMerge (k := k) (n := n) (R := R) (j := j) (P := P ++ [A])
      (A := 0) (b := b) (by omega)
    rw [(eraseZeros_travel P A b 0).1, mergeWord_eq_nil _ _ _ (.inl rfl)] at mM mS eI
    have mB : thickMerge k P A R' b 0 * (thickSplit k P A R' b 0 * ladderStair k P A R' b 0) ∈
        foamCells k n o lad lad := by
      have e := mul_mem_cells (thickMerge_mem (k := k) (n := n) (L := P) (A := A) (R := R')
        (r := b) (f := 0) hA (by omega)) (mul_mem_cells (thickSplit_mem hA (by omega))
          (ladderStair_mem hA))
      rwa [ladderLabels_travel] at e
    -- the idempotent above slides past the lower merging
    have hlt' : wordAct (webAct n) tl o = o := by
      have e := wordAct_travelLadder (n := n) (R := R) (j := j) (P := P ++ [A]) (A := 0) (b := b)
        (by omega)
      rw [(eraseZeros_travel P A b 0).1] at e
      simpa [o] using e
    have ex : FoamEq k n o (lad ++ tl) lad
        (whisk k [] tl (thickMerge k P A R' b 0 *
            (thickSplit k P A R' b 0 * ladderStair k P A R' b 0)) *
          whisk k lad [] (travelMerge k R (P ++ [A]) 0 b j))
        (whisk k lad [] (travelMerge k R (P ++ [A]) 0 b j) *
          (thickMerge k P A R' b 0 *
            (thickSplit k P A R' b 0 * ladderStair k P A R' b 0))) := by
      have e := FoamEq.exchange mM hlt' mB
      simp only [whisk_nil, List.append_nil] at e
      exact e
    have wM : whisk k lad [] (travelMerge k R (P ++ [A]) 0 b j) ∈
        foamCells k n o (lad ++ tl) lad := whisk_mem _ _ mM rfl (by simp [tl]) (by simp)
    have wS : whisk k lad [] (travelSplit k R (P ++ [A]) 0 b j) ∈
        foamCells k n o lad (lad ++ tl) := whisk_mem _ _ mS rfl (by simp) (by simp [tl])
    have eW := eI.whisk (o := o) lad [] rfl (X := lad) (Y := lad) (by simp) (by simp)
    rw [map_mul, map_one] at eW
    have f₁ := FoamEq.mul_left wM (FoamEq.mul_left wS (ex.mul_right wS))
    have f₂ := FoamEq.mul_left wM (eW.mul_right (mul_mem_cells mB wS))
    simp only [travelMerge, travelSplit, map_mul, mul_assoc, one_mul] at f₁ f₂ ⊢
    exact f₂.symm.trans f₁.symm

end FoamCat
