/-
A thick rung as a retract of a ladder of rungs of label `1`.
-/
import Canon.Lemmas.FoamCategories.Bending.RungSplit
import Canon.Lemmas.FoamCategories.FoamKLR.SameColour.RungAssoc
import Canon.Lemmas.FoamCategories.Foamation.GeneratorFoams

/-!
# A thick rung and its ladder

The rung `r` between two uprights is a retract of the ladder of `r` rungs of label `1`: the
topmost rung is merged last and split off first.

* `FoamCat.ladder`: the ladder; `FoamCat.wordAct_ladder`: where it leads.
* `FoamCat.thickMerge`, `FoamCat.thickSplit`: the two foams.
* `FoamCat.ladderStair`: the staircase of dots.
* `FoamCat.thickSplit_mul_stair_mul_thickMerge`: the retraction.
* `FoamCat.ladderCross_mul_thickMerge`: crossings of neighbouring rungs vanish under merging.
-/

universe u

open PresentedBicategory

namespace FoamCat

/-- The ladder of `r` rungs of label `1` from the uprights `A`, `r + f`. -/
def ladder (L : List ℕ) (A : ℕ) : ℕ → ℕ → List WebStep
  | 0, _ => []
  | r + 1, f => eRung L (A + r) f 1 ++ ladder L A r (1 + f)

/-- The labels under a ladder of `r` rungs. -/
def ladderLabels (L : List ℕ) (A r f : ℕ) (R : List ℕ) : Option (List ℕ) :=
  some (eraseZeros (L ++ [A, r + f] ++ R))

variable (k : Type u) [CommRing k] (L : List ℕ) (A : ℕ) (R : List ℕ)

/-- From the ladder of `r` rungs to the rung `r`: the topmost rung is merged last. -/
noncomputable def thickMerge : ℕ → ℕ → FoamCell k
  | 0, _ => 1
  | 1, _ => 1
  | r + 2, f => whisk k (eRung L (A + (r + 1)) f 1) [] (thickMerge (r + 1) (1 + f)) *
      rungsMerge k L A (r + 1) 1 f R

/-- From the rung `r` to the ladder of `r` rungs: the topmost rung is split off first. -/
noncomputable def thickSplit : ℕ → ℕ → FoamCell k
  | 0, _ => 1
  | 1, _ => 1
  | r + 2, f => rungsSplit k L A (r + 1) f R *
      whisk k (eRung L (A + (r + 1)) f 1) [] (thickSplit (r + 1) (1 + f))

/-- A dot on the topmost of `r + 1` rungs. -/
noncomputable def topDot (r f : ℕ) : FoamCell k :=
  whisk k [] (ladder L A r (1 + f)) (dotFoam k L (A + r) f R)

/-- The crossing of the two topmost of `r + 2` rungs. -/
noncomputable def topCross (r f : ℕ) : FoamCell k :=
  whisk k [] (ladder L A r (1 + (1 + f))) (eeCrossing k L (A + r) f R)

/-- The staircase of dots on a ladder: `r - 1` on the topmost rung, then one less each step. -/
noncomputable def ladderStair : ℕ → ℕ → FoamCell k
  | 0, _ => 1
  | r + 1, f =>
    topDot k L A R r f ^ r * whisk k (eRung L (A + r) f 1) [] (ladderStair r (1 + f))

/-- The crossing of the rungs in the places `j` and `j + 1` from the top. -/
noncomputable def ladderCross : ℕ → ℕ → ℕ → FoamCell k
  | r + 2, f, 0 => topCross k L A R r f
  | r + 1, f, j + 1 => whisk k (eRung L (A + r) f 1) [] (ladderCross r (1 + f) j)
  | _, _, _ => 0

variable {k L A R} {n : ℕ}

/-- The labels under a ladder do not depend on where the topmost rung is counted. -/
theorem ladderLabels_succ (r f : ℕ) :
    ladderLabels L A (r + 1) f R = ladderLabels L A r (1 + f) R := by
  simp [ladderLabels, Nat.add_assoc]

/-- The empty rung is no web. -/
theorem eRung_zero (f : ℕ) : eRung L A f 0 = [] := by
  simp [eRung, mergeWord_eq_nil, splitWord_eq_nil]

/-- A ladder moves `r` strands of label `1` to the left. -/
theorem wordAct_ladder : ∀ {r f : ℕ}, A + r ≤ n →
    wordAct (webAct n) (ladder L A r f) (ladderLabels L A r f R) =
      some (eraseZeros (L ++ [A + r, f] ++ R))
  | 0, f, _ => by simp [ladder, ladderLabels]
  | r + 1, f, h => by
    rw [ladder, wordAct_append, ladderLabels_succ, wordAct_ladder (by omega),
      wordAct_eRung L (A + r) f 1 R (by omega), Nat.add_assoc]

/-- A foam on a ladder with more rungs above it. -/
theorem under_top_mem {r f : ℕ} {y z : List WebStep} {m : FoamCell k}
    (hm : m ∈ foamCells k n (ladderLabels L A r (1 + f) R) y z) :
    whisk k (eRung L (A + r) f 1) [] m ∈ foamCells k n (ladderLabels L A (r + 1) f R)
      (eRung L (A + r) f 1 ++ y) (eRung L (A + r) f 1 ++ z) :=
  whisk_mem _ _ hm (by rw [wordAct_nil, ladderLabels_succ]) (by simp) (by simp)

/-- Equal foams on a ladder stay equal under more rungs. -/
theorem FoamEq.under_top {r f : ℕ} {y z : List WebStep} {m m' : FoamCell k}
    (h : FoamEq k n (ladderLabels L A r (1 + f) R) y z m m') :
    FoamEq k n (ladderLabels L A (r + 1) f R) (eRung L (A + r) f 1 ++ y)
      (eRung L (A + r) f 1 ++ z) (PresentedBicategory.whisk k (eRung L (A + r) f 1) [] m)
      (PresentedBicategory.whisk k (eRung L (A + r) f 1) [] m') :=
  h.whisk _ _ (by rw [wordAct_nil, ladderLabels_succ]) (by simp) (by simp)

/-- Merging is a foam. -/
theorem thickMerge_mem : ∀ {r f : ℕ}, A + r ≤ n → r + f ≤ n →
    thickMerge k L A R r f ∈ foamCells k n (ladderLabels L A r f R) (ladder L A r f)
      (eRung L A f r)
  | 0, f, _, _ => by simpa [thickMerge, ladder, eRung_zero] using one_mem_cells _ _
  | 1, f, _, _ => by simpa [thickMerge, ladder] using one_mem_cells _ _
  | r + 2, f, hA, hf => by
    rw [thickMerge, ladder]
    refine mul_mem_cells (under_top_mem (thickMerge_mem (by omega) (by omega))) ?_
    have h := rungsMerge_mem (k := k) (n := n) (L := L) (A := A) (r := r + 1) (s := 1) (f := f)
      (R := R) (by omega) hf
    simpa [ladderLabels, Nat.add_assoc] using h

/-- Splitting is a foam. -/
theorem thickSplit_mem : ∀ {r f : ℕ}, A + r ≤ n → r + f ≤ n →
    thickSplit k L A R r f ∈ foamCells k n (ladderLabels L A r f R) (eRung L A f r)
      (ladder L A r f)
  | 0, f, _, _ => by simpa [thickSplit, ladder, eRung_zero] using one_mem_cells _ _
  | 1, f, _, _ => by simpa [thickSplit, ladder] using one_mem_cells _ _
  | r + 2, f, hA, hf => by
    rw [thickSplit, ladder]
    refine mul_mem_cells ?_ (under_top_mem (thickSplit_mem (by omega) (by omega)))
    have h := rungsSplit_mem (k := k) (n := n) (L := L) (A := A) (r := r + 1) (f := f) (R := R)
      (by omega) hf
    rw [ladderLabels, show r + 2 + f = r + 1 + (1 + f) by omega]
    exact h

/-- The dot on the topmost rung is a foam. -/
theorem topDot_mem {r f : ℕ} (hA : A + r ≤ n) :
    topDot k L A R r f ∈ foamCells k n (ladderLabels L A (r + 1) f R) (ladder L A (r + 1) f)
      (ladder L A (r + 1) f) := by
  rw [ladder]
  refine whisk_mem _ _ (dotFoam_mem L (A + r) f R) ?_ rfl rfl
  rw [ladderLabels_succ, wordAct_ladder hA, Nat.add_comm 1 f]

/-- The crossing of the two topmost rungs is a foam. -/
theorem topCross_mem {r f : ℕ} (hA : A + (r + 2) ≤ n) :
    topCross k L A R r f ∈ foamCells k n (ladderLabels L A (r + 2) f R) (ladder L A (r + 2) f)
      (ladder L A (r + 2) f) := by
  refine whisk_mem _ _ (eeCrossing_mem (L := L) (A := A + r) (f := f) (R := R) (by omega)) ?_
    (by simp [ladder, eeWeb, Nat.add_assoc]) (by simp [ladder, eeWeb, Nat.add_assoc])
  rw [ladderLabels_succ, ladderLabels_succ, wordAct_ladder (by omega),
    show 1 + (1 + f) = f + 2 by omega]

/-- The staircase is a foam. -/
theorem ladderStair_mem : ∀ {r f : ℕ}, A + r ≤ n →
    ladderStair k L A R r f ∈ foamCells k n (ladderLabels L A r f R) (ladder L A r f)
      (ladder L A r f)
  | 0, _, _ => one_mem_cells _ _
  | r + 1, f, hA => by
    rw [ladderStair]
    exact mul_mem_cells (pow_mem_cells (topDot_mem (by omega)) r)
      (under_top_mem (ladderStair_mem (by omega)))

/-- The crossings are foams. -/
theorem ladderCross_mem : ∀ {r f j : ℕ}, A + r ≤ n →
    ladderCross k L A R r f j ∈ foamCells k n (ladderLabels L A r f R) (ladder L A r f)
      (ladder L A r f)
  | r + 2, f, 0, hA => by rw [ladderCross]; exact topCross_mem hA
  | r + 1, f, j + 1, hA => by
    rw [ladderCross, ladder]
    exact under_top_mem (ladderCross_mem (by omega))
  | 0, _, _, _ => by rw [ladderCross] <;> simp
  | 1, _, 0, _ => by rw [ladderCross] <;> simp

/-- What happens on the topmost rung commutes with what happens below it. -/
theorem FoamEq.top_exchange {r f : ℕ} {p m : FoamCell k} {q q' y z : List WebStep}
    (hp : p ∈ foamCells k n (some (eraseZeros (L ++ [A + r, 1 + f] ++ R))) q q')
    (hm : m ∈ foamCells k n (ladderLabels L A r (1 + f) R) y z)
    (hy : wordAct (webAct n) y (ladderLabels L A r (1 + f) R) =
      some (eraseZeros (L ++ [A + r, 1 + f] ++ R))) :
    FoamEq k n (ladderLabels L A (r + 1) f R) (q ++ y) (q' ++ z)
      (PresentedBicategory.whisk k [] y p * PresentedBicategory.whisk k q' [] m)
      (PresentedBicategory.whisk k q [] m * PresentedBicategory.whisk k [] z p) := by
  rw [ladderLabels_succ]
  exact FoamEq.exchange hm hy hp

/-- The labels under a rung. -/
theorem wordAct_eRung_ladder {r f : ℕ} (hA : A + r ≤ n) :
    wordAct (webAct n) (eRung L A f r) (ladderLabels L A r f R) =
      some (eraseZeros (L ++ [A + r, f] ++ R)) :=
  wordAct_eRung L A f r R hA

/-- The dot on the thin one of two rungs, as a dot above the thick one. -/
theorem rungDot_eq (r f : ℕ) :
    rungDot k L A r f R = whisk k [] (eRung L A (1 + f) r) (dotFoam k L (A + r) f R) := by
  simp [rungDot, dotFoam, placed, whisk_whisk]

/-- **The retraction.** Splitting, the staircase and merging is the identity. -/
theorem thickSplit_mul_stair_mul_thickMerge : ∀ {r f : ℕ}, A + r ≤ n → r + f ≤ n →
    FoamEq k n (ladderLabels L A r f R) (eRung L A f r) (eRung L A f r)
      (thickSplit k L A R r f * ladderStair k L A R r f * thickMerge k L A R r f) 1
  | 0, f, _, _ => by simp [thickSplit, ladderStair, thickMerge, FoamEq.refl]
  | 1, f, _, _ => by simp [thickSplit, ladderStair, thickMerge, FoamEq.refl]
  | r + 2, f, hA, hf => by
    let d := dotFoam k L (A + (r + 1)) f R ^ (r + 1)
    have hd : d ∈ foamCells k n (some (eraseZeros (L ++ [A + (r + 1), 1 + f] ++ R)))
        (eRung L (A + (r + 1)) f 1) (eRung L (A + (r + 1)) f 1) :=
      pow_mem_cells (by rw [Nat.add_comm 1 f]; exact dotFoam_mem L _ f R) _
    have hS := thickSplit_mem (k := k) (n := n) (L := L) (A := A) (R := R) (r := r + 1)
      (f := 1 + f) (by omega) (by omega)
    have hM := thickMerge_mem (k := k) (n := n) (L := L) (A := A) (R := R) (r := r + 1)
      (f := 1 + f) (by omega) (by omega)
    have hC := ladderStair_mem (k := k) (n := n) (L := L) (A := A) (R := R) (r := r + 1)
      (f := 1 + f) (by omega)
    have hs := rungsSplit_mem (k := k) (n := n) (L := L) (A := A) (r := r + 1) (f := f) (R := R)
      (by omega) hf
    have hm := rungsMerge_mem (k := k) (n := n) (L := L) (A := A) (r := r + 1) (s := 1) (f := f)
      (R := R) (by omega) hf
    have hD := pow_mem_cells (rungDot_mem (k := k) (n := n) (L := L) (A := A) (r := r + 1) (f := f)
      (R := R) (by omega)) (r + 1)
    have hlab : ladderLabels L A (r + 2) f R =
        some (eraseZeros (L ++ [A, r + 1 + (1 + f)] ++ R)) := by
      rw [ladderLabels_succ]; rfl
    have hlab' : ladderLabels L A (r + 2) f R =
        some (eraseZeros (L ++ [A, r + 1 + 1 + f] ++ R)) := rfl
    rw [← hlab] at hs hD
    rw [← hlab'] at hm
    have e₁ := (FoamEq.mul_left hs (FoamEq.top_exchange hd hS
      (wordAct_eRung_ladder (by omega))).symm).mul_right
        (mul_mem_cells (under_top_mem hC) (mul_mem_cells (under_top_mem hM) hm))
    have e₂ := FoamEq.mul_left (mul_mem_cells hs hD)
      ((thickSplit_mul_stair_mul_thickMerge (r := r + 1) (f := 1 + f) (by omega)
        (by omega)).under_top.mul_right hm)
    have e₃ : FoamEq k n (ladderLabels L A (r + 2) f R) (eRung L A f (r + 2)) (eRung L A f (r + 2))
        (rungsSplit k L A (r + 1) f R * rungDot k L A (r + 1) f R ^ (r + 1) *
          rungsMerge k L A (r + 1) 1 f R) 1 := by
      rw [hlab]
      exact rungsSplit_mul_dot_mul_rungsMerge (by omega) hf
    rw [thickSplit, ladderStair, thickMerge]
    simp only [d, topDot, rungDot_eq, map_mul, map_pow, map_one, mul_assoc, one_mul] at e₁ e₂ e₃ ⊢
    exact e₁.trans (e₂.trans e₃)

/-- Merging the three topmost rungs starts with merging the upper two. -/
theorem topPair_mul_rungsMerge {r f : ℕ} (hA : A + (r + 1) + 2 ≤ n) (hf : r + 1 + 2 + f ≤ n) :
    FoamEq k n (ladderLabels L A (r + 1 + 2) f R)
      (eeWeb L (A + (r + 1)) f ++ eRung L A (1 + (1 + f)) (r + 1)) (eRung L A f (r + 1 + 2))
      (whisk k (eRung L (A + (r + 1 + 1)) f 1) [] (rungsMerge k L A (r + 1) 1 (1 + f) R) *
        rungsMerge k L A (r + 1 + 1) 1 f R)
      (whisk k [] (eRung L A (1 + (1 + f)) (r + 1))
          (rungsMerge k L (A + (r + 1)) 1 1 f R) *
        rungsMerge k L A (r + 1) (1 + 1) f R) := by
  have e := rungsMerge_assoc (k := k) (n := n) L A (r + 1) 1 1 f R (by omega) (by omega)
  rw [show r + 1 + (1 + (1 + f)) = r + 1 + 2 + f by omega] at e
  simpa [ladderLabels, eeWeb, Nat.add_assoc] using e

/-- A crossing under two merges of the same two rungs is zero. -/
theorem eeCrossing_mul_rungsMerge (h : A + 2 ≤ n) {f : ℕ} (hf : f + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, f + 2] ++ R))) (eeWeb L A f) (eRung L A f 2)
      (eeCrossing k L A f R * rungsMerge k L A 1 1 f R) 0 := by
  have hm : rungsMerge k L A 1 1 f R ∈ foamCells k n
      (some (eraseZeros (L ++ [A, f + 2] ++ R))) (eeWeb L A f) (eRung L A f 2) := by
    simpa [eeWeb, show 1 + 1 + f = f + 2 by omega] using
      rungsMerge_mem (k := k) (n := n) (L := L) (A := A) (r := 1) (s := 1) (f := f) (R := R)
        (by omega) (by omega)
  rw [eeCrossing_eq_rungsMerge, mul_assoc]
  exact (FoamEq.mul_left hm (eeSplit_mul_rungsMerge h hf)).trans (.of_eq (mul_zero _))

/-- The crossing of the two topmost rungs vanishes under merging them into a thick one. -/
theorem topCross_mul_merges {r f : ℕ} (hA : A + (r + 1) + 2 ≤ n) (hf : r + 1 + 2 + f ≤ n) :
    FoamEq k n (ladderLabels L A (r + 1 + 2) f R)
      (eeWeb L (A + (r + 1)) f ++ eRung L A (1 + (1 + f)) (r + 1)) (eRung L A f (r + 1 + 2))
      (whisk k [] (eRung L A (1 + (1 + f)) (r + 1)) (eeCrossing k L (A + (r + 1)) f R) *
        (whisk k (eRung L (A + (r + 1 + 1)) f 1) [] (rungsMerge k L A (r + 1) 1 (1 + f) R) *
          rungsMerge k L A (r + 1 + 1) 1 f R)) 0 := by
  have hlab : wordAct (webAct n) (eRung L A (1 + (1 + f)) (r + 1))
      (ladderLabels L A (r + 1 + 2) f R) =
        some (eraseZeros (L ++ [A + (r + 1), f + 2] ++ R)) := by
    rw [ladderLabels_succ, ladderLabels_succ, wordAct_eRung_ladder (by omega),
      show 1 + (1 + f) = f + 2 by omega]
  have hX := whisk_mem (k := k) [] _
    (eeCrossing_mem (k := k) (L := L) (f := f) (R := R) (by omega : A + (r + 1) + 2 ≤ n)) hlab
    rfl rfl
  have hm : rungsMerge k L A (r + 1) (1 + 1) f R ∈ foamCells k n
      (ladderLabels L A (r + 1 + 2) f R)
      (eRung L (A + (r + 1)) f (1 + 1) ++ eRung L A (1 + (1 + f)) (r + 1))
      (eRung L A f (r + 1 + 2)) := by
    rw [show 1 + (1 + f) = 1 + 1 + f by omega]
    simpa [ladderLabels, Nat.add_assoc] using rungsMerge_mem (k := k) (n := n) (L := L) (A := A)
      (r := r + 1) (s := 1 + 1) (f := f) (R := R) (by omega) (by omega)
  have z := ((eeCrossing_mul_rungsMerge (k := k) (L := L) (R := R) (A := A + (r + 1)) hA
    (f := f) (by omega)).whisk [] _ hlab rfl rfl).mul_right hm
  have e := FoamEq.mul_left hX (topPair_mul_rungsMerge (k := k) (L := L) (R := R) hA hf)
  simp only [map_mul, map_zero, zero_mul, List.nil_append, mul_assoc] at z e ⊢
  exact e.trans z

/-- **A crossing of two neighbouring rungs of a ladder vanishes under merging.** -/
theorem ladderCross_mul_thickMerge : ∀ {r f j : ℕ}, A + r ≤ n → r + f ≤ n →
    FoamEq k n (ladderLabels L A r f R) (ladder L A r f) (eRung L A f r)
      (ladderCross k L A R r f j * thickMerge k L A R r f) 0
  | 0, _, _, _, _ => .of_eq (by simp [ladderCross])
  | 1, _, 0, _, _ => .of_eq (by simp [ladderCross])
  | 1, f, j + 1, _, _ => .of_eq (by simp [ladderCross])
  | 2, f, 0, hA, hf => by
    have e := eeCrossing_mul_rungsMerge (k := k) (n := n) (L := L) (R := R) (A := A) hA (f := f)
      (by omega)
    rw [show f + 2 = 2 + f by omega] at e
    simpa [ladderCross, topCross, thickMerge, ladder, ladderLabels, eeWeb] using e
  | r + 2, f, j + 1, hA, hf => by
    have hm := rungsMerge_mem (k := k) (n := n) (L := L) (A := A) (r := r + 1) (s := 1) (f := f)
      (R := R) (by omega) hf
    have e := (ladderCross_mul_thickMerge (r := r + 1) (f := 1 + f) (j := j) (by omega)
      (by omega)).under_top.mul_right hm
    rw [ladderCross, thickMerge, ladder, ← mul_assoc, ← map_mul]
    simpa using e
  | r + 3, f, 0, hA, hf => by
    have hd : eeCrossing k L (A + (r + 1)) f R ∈ foamCells k n
        (some (eraseZeros (L ++ [A + (r + 1), 1 + (1 + f)] ++ R))) (eeWeb L (A + (r + 1)) f)
        (eeWeb L (A + (r + 1)) f) := by
      rw [show 1 + (1 + f) = f + 2 by omega]
      exact eeCrossing_mem (by omega)
    have hM := thickMerge_mem (k := k) (n := n) (L := L) (A := A) (R := R) (r := r + 1)
      (f := 1 + (1 + f)) (by omega) (by omega)
    have hlab : ladderLabels L A (r + 3) f R = ladderLabels L A (r + 1) (1 + (1 + f)) R := by
      rw [ladderLabels_succ, ladderLabels_succ]
    have ex := (FoamEq.exchange hM (wordAct_ladder (by omega)) hd)
    rw [← hlab] at ex hM
    have hm := rungsMerge_mem (k := k) (n := n) (L := L) (A := A) (r := r + 2) (s := 1) (f := f)
      (R := R) (by omega) hf
    have hm' := under_top_mem (r := r + 2) (f := f) (L := L) (A := A) (R := R)
      (y := eRung L (A + (r + 1)) (1 + f) 1 ++ eRung L A (1 + (1 + f)) (r + 1))
      (z := eRung L A (1 + f) (r + 2)) (m := rungsMerge k L A (r + 1) 1 (1 + f) R) (by
      simpa [ladderLabels, Nat.add_assoc] using rungsMerge_mem (k := k) (n := n) (L := L) (A := A)
        (r := r + 1) (s := 1) (f := 1 + f) (R := R) (by omega) (by omega))
    have hM' := whisk_mem (k := k) (eeWeb L (A + (r + 1)) f) [] hM (wordAct_nil _) rfl rfl
    have e := ex.mul_right (mul_mem_cells
      (by simpa [eeWeb, Nat.add_assoc] using hm') (by simpa [ladderLabels] using hm))
    have z := FoamEq.mul_left hM' (by
      simpa using topCross_mul_merges (k := k) (n := n) (L := L) (A := A) (R := R) (r := r)
        (f := f) (by omega) (by omega))
    simp only [ladderCross, topCross, thickMerge, ladder, eeWeb, map_mul, whisk_whisk,
      List.append_assoc, List.append_nil, Nat.add_assoc, mul_assoc, mul_zero,
      Nat.reduceAdd] at e z ⊢
    exact e.trans z

end FoamCat
