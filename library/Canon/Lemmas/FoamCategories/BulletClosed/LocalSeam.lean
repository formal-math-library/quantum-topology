/-
The seam crossings of merges at a block of rungs and a strand of label one.
-/
import Canon.Lemmas.FoamCategories.BulletClosed.BlockDiagrams
import Canon.Lemmas.FoamCategories.BulletClosed.ThinCrossings

/-!
# A block and a strand of label one

A block of `b` rungs and a strand of label `1` merge into their left neighbour one after the
other, or the strand first joins the block.  The seam crossings between the two webs come from
diagrams between the two words.

* `FoamCat.zip_mul_rungsMerge`, `FoamCat.rungsSplit_mul_unzip`: the seam crossings as merges and
  splits of two rungs.
* `FoamCat.fromDiagram_localSeam`: the diagrams.
-/

universe u

open PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {k : Type u} [CommRing k] {n m : ℕ}

/-- Merging rungs only sees the labels to the right that are not `0`. -/
theorem thickMerge_congr (L : List ℕ) (A : ℕ) {R R' : List ℕ} (h : eraseZeros R = eraseZeros R') :
    ∀ r f : ℕ, thickMerge k L A R r f = thickMerge k L A R' r f
  | 0, _ => rfl
  | 1, _ => rfl
  | r + 2, f => by
    have e : ∀ P π, pieceCell k P π R = pieceCell k P π R' := fun P π => pieceCell_congr π rfl h
    have e' : ∀ P π x, pieceCell k P π (x :: R) = pieceCell k P π (x :: R') := fun P π x =>
      pieceCell_congr π rfl
        (by rw [← List.singleton_append, eraseZeros_append, h, ← eraseZeros_append]; rfl)
    have e'' : ∀ P π x y, pieceCell k P π (x :: y :: R) = pieceCell k P π (x :: y :: R') :=
      fun P π x y => pieceCell_congr π rfl (by
        rw [← List.nil_append R, ← List.cons_append, ← List.cons_append, eraseZeros_append, h,
          ← eraseZeros_append]; rfl)
    simp only [thickMerge, thickMerge_congr L A h (r + 1) (1 + f), rungsMerge, swapUp, mergeCoassoc,
      placed, e, e', e'']

/-- Splitting rungs and the staircase only see the labels to the right that are not `0`. -/
theorem thickSplit_congr (L : List ℕ) (A : ℕ) {R R' : List ℕ} (h : eraseZeros R = eraseZeros R') :
    ∀ r f : ℕ, thickSplit k L A R r f = thickSplit k L A R' r f ∧
      ladderStair k L A R r f = ladderStair k L A R' r f
  | 0, _ => ⟨rfl, rfl⟩
  | 1, f => by
    refine ⟨rfl, ?_⟩
    simp [ladderStair]
  | r + 2, f => by
    have e : ∀ P π, pieceCell k P π R = pieceCell k P π R' := fun P π => pieceCell_congr π rfl h
    have e' : ∀ P π x, pieceCell k P π (x :: R) = pieceCell k P π (x :: R') := fun P π x =>
      pieceCell_congr π rfl
        (by rw [← List.singleton_append, eraseZeros_append, h, ← eraseZeros_append]; rfl)
    have e'' : ∀ P π x y, pieceCell k P π (x :: y :: R) = pieceCell k P π (x :: y :: R') :=
      fun P π x y => pieceCell_congr π rfl (by
        rw [← List.nil_append R, ← List.cons_append, ← List.cons_append, eraseZeros_append, h,
          ← eraseZeros_append]; rfl)
    obtain ⟨h₁, h₂⟩ := thickSplit_congr L A h (r + 1) (1 + f)
    constructor
    · simp only [thickSplit, h₁, rungsSplit, rungsFromDigon, swapDown, mergeAssoc, placed, e, e',
        e'']
    · show topDot k L A R (r + 1) f ^ (r + 1) * _ = topDot k L A R' (r + 1) f ^ (r + 1) * _
      rw [h₂]
      simp only [topDot, dotFoam, placed, e']

variable (L : List ℕ) (A b : ℕ) (R : List ℕ)

/-- A seam crossing of merges is a zip and a merge of two rungs. -/
theorem zip_mul_rungsMerge (hA : A + b + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, b, 1] ++ R)))
      (mergeWord L (A + b) 1 ++ mergeWord L A b)
      (mergeWord L A (b + 1) ++ mergeWord (L ++ [A]) b 1)
      (whisk k (mergeWord L (A + b) 1 ++ mergeWord L A b) []
          (pieceCell k (L ++ [A]) (.zip b 1) R) *
        whisk k [] (mergeWord (L ++ [A]) b 1) (rungsMerge k L A b 1 0 R))
      (mergeCoassoc k L A b 1 R) := by
  set o := some (eraseZeros (L ++ [A, b, 1] ++ R)) with ho
  have e0 : ∀ P π, pieceCell k P π (0 :: R) = pieceCell k P π R := fun P π =>
    pieceCell_congr π rfl (eraseZeros_cons_zero R)
  have e0' : ∀ P π x, pieceCell k P π (x :: 0 :: R) = pieceCell k P π (x :: R) := fun P π x =>
    pieceCell_congr π rfl (by by_cases hx : x = 0 <;> simp [eraseZeros, hx])
  have hz : pieceCell k (L ++ [A]) (.zip b 1) R ∈ foamCells k n o []
      (splitWord (L ++ [A]) b 1 ++ mergeWord (L ++ [A]) b 1) := by
    simpa [ho] using pieceCell_zip_mem (k := k) (n := n) (L ++ [A]) b 1 R (by omega)
  have hZ : mergeCoassoc k L A b 1 R ∈ foamCells k n o (mergeLeft L A b 1) (mergeRight L A b 1) :=
    mergeCoassoc_mem L A b 1 R hA
  have ex : FoamEq k n o (mergeLeft L A b 1 ++ [])
      (mergeRight L A b 1 ++ (splitWord (L ++ [A]) b 1 ++ mergeWord (L ++ [A]) b 1))
      (whisk k [] [] (mergeCoassoc k L A b 1 R) *
        whisk k (mergeRight L A b 1) [] (pieceCell k (L ++ [A]) (.zip b 1) R))
      (whisk k (mergeLeft L A b 1) [] (pieceCell k (L ++ [A]) (.zip b 1) R) *
        whisk k [] (splitWord (L ++ [A]) b 1 ++ mergeWord (L ++ [A]) b 1)
          (mergeCoassoc k L A b 1 R)) :=
    FoamEq.exchange hz rfl hZ
  have hW : wordAct (webAct n) (mergeWord (L ++ [A]) b 1) o =
      some (eraseZeros (L ++ [A] ++ [b + 1] ++ R)) := by
    rw [ho, wordAct_mergeWord' (L ++ [A]) b 1 R (by simp) (by omega)]
  have mc : whisk k (mergeWord L A (b + 1)) (mergeWord (L ++ [A]) b 1)
      (pieceCell k (L ++ [A]) (.cap b 1) R) ∈ foamCells k n o
        (mergeRight L A b 1 ++ (splitWord (L ++ [A]) b 1 ++ mergeWord (L ++ [A]) b 1))
        (mergeWord L A (b + 1) ++ mergeWord (L ++ [A]) b 1) :=
    whisk_mem _ _ (pieceCell_cap_mem (L ++ [A]) b 1 R (by omega)) hW
      (by simp [mergeRight]) (by simp)
  have e₁ := ex.symm.mul_right mc
  have zz := (isWebAdjoint_merge (k := k) (n := n) (L ++ [A]) b 1 R (by omega)).zigzag_left.whisk
    (o := o) (mergeWord L A (b + 1)) [] (by simp [ho])
    (X := mergeWord L A (b + 1) ++ mergeWord (L ++ [A]) b 1)
    (Y := mergeWord L A (b + 1) ++ mergeWord (L ++ [A]) b 1) (by simp) (by simp)
  rw [map_mul, map_one] at zz
  have e₂ := FoamEq.mul_left hZ zz
  simp only [rungsMerge, swap_eq_one _ _ _ _ _ (show 0 ∈ Vertex.labels (.merge A b) ++
      Vertex.labels (.split 1 0) by simp [Vertex.labels]),
    pieceCell_eq_one _ _ (show 0 ∈ FoamPiece.labels (.coassoc b 1 0) by simp [FoamPiece.labels]),
    splitRight, splitWord_eq_nil _ 1 0 (Or.inr rfl),
    splitWord_eq_nil (L ++ [A]) (b + 1) 0 (Or.inr rfl), Nat.add_zero, mergeCoassoc, placed, e0,
    e0', mergeLeft, mergeRight, map_mul, map_one, one_mul, mul_one, whisk_whisk,
    List.nil_append, List.append_nil, List.append_assoc, mul_assoc] at e₁ e₂ ⊢
  exact e₁.trans e₂

/-- The other seam crossing of merges is a split of two rungs and an unzip. -/
theorem rungsSplit_mul_unzip (hA : A + b + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, b, 1] ++ R)))
      (mergeWord L A (b + 1) ++ mergeWord (L ++ [A]) b 1)
      (mergeWord L (A + b) 1 ++ mergeWord L A b)
      (whisk k [] (mergeWord (L ++ [A]) b 1) (rungsSplit k L A b 0 R) *
        whisk k (mergeWord L (A + b) 1 ++ mergeWord L A b) []
          (pieceCell k (L ++ [A]) (.unzip b 1) R))
      (mergeAssoc k L A b 1 R) := by
  set o := some (eraseZeros (L ++ [A, b, 1] ++ R)) with ho
  have e0 : ∀ P π, pieceCell k P π (0 :: R) = pieceCell k P π R := fun P π =>
    pieceCell_congr π rfl (eraseZeros_cons_zero R)
  have e0' : ∀ P π x, pieceCell k P π (x :: 0 :: R) = pieceCell k P π (x :: R) := fun P π x =>
    pieceCell_congr π rfl (by by_cases hx : x = 0 <;> simp [eraseZeros, hx])
  have hu : pieceCell k (L ++ [A]) (.unzip b 1) R ∈ foamCells k n o
      (splitWord (L ++ [A]) b 1 ++ mergeWord (L ++ [A]) b 1) [] := by
    simpa [ho] using pieceCell_unzip_mem (k := k) (n := n) (L ++ [A]) b 1 R (by omega)
  have hZ : mergeAssoc k L A b 1 R ∈ foamCells k n o (mergeRight L A b 1) (mergeLeft L A b 1) :=
    mergeAssoc_mem L A b 1 R hA
  have hW : wordAct (webAct n) (mergeWord (L ++ [A]) b 1) o =
      some (eraseZeros (L ++ [A] ++ [b + 1] ++ R)) := by
    rw [ho, wordAct_mergeWord' (L ++ [A]) b 1 R (by simp) (by omega)]
  have hSM : wordAct (webAct n) (splitWord (L ++ [A]) b 1 ++ mergeWord (L ++ [A]) b 1) o = o := by
    rw [wordAct_append, hW, wordAct_splitWord' (L ++ [A]) b 1 R rfl, ho]
    simp
  have ex : FoamEq k n o
      (mergeRight L A b 1 ++ (splitWord (L ++ [A]) b 1 ++ mergeWord (L ++ [A]) b 1))
      (mergeLeft L A b 1 ++ [])
      (whisk k [] (splitWord (L ++ [A]) b 1 ++ mergeWord (L ++ [A]) b 1)
          (mergeAssoc k L A b 1 R) *
        whisk k (mergeLeft L A b 1) [] (pieceCell k (L ++ [A]) (.unzip b 1) R))
      (whisk k (mergeRight L A b 1) [] (pieceCell k (L ++ [A]) (.unzip b 1) R) *
        whisk k [] [] (mergeAssoc k L A b 1 R)) :=
    FoamEq.exchange hu hSM hZ
  have mc : whisk k (mergeWord L A (b + 1)) (mergeWord (L ++ [A]) b 1)
      (pieceCell k (L ++ [A]) (.cup b 1) R) ∈ foamCells k n o
        (mergeWord L A (b + 1) ++ mergeWord (L ++ [A]) b 1)
        (mergeRight L A b 1 ++ (splitWord (L ++ [A]) b 1 ++ mergeWord (L ++ [A]) b 1)) :=
    whisk_mem _ _ (pieceCell_cup_mem (L ++ [A]) b 1 R (by omega)) hW (by simp)
      (by simp [mergeRight])
  have e₁ := FoamEq.mul_left mc ex
  have zz := (isWebAdjoint_split (k := k) (n := n) (L ++ [A]) b 1 R (by omega)).zigzag_right.whisk
    (o := o) (mergeWord L A (b + 1)) [] (by simp [ho])
    (X := mergeWord L A (b + 1) ++ mergeWord (L ++ [A]) b 1)
    (Y := mergeWord L A (b + 1) ++ mergeWord (L ++ [A]) b 1) (by simp) (by simp)
  rw [map_mul, map_one] at zz
  have e₂ := zz.mul_right (by simpa [mergeRight] using hZ)
  simp only [rungsSplit, rungsFromDigon, swap_eq_one _ _ _ _ _ (show 0 ∈
      Vertex.labels (.merge A b) ++ Vertex.labels (.split 1 0) by simp [Vertex.labels]),
    pieceCell_eq_one _ _ (show 0 ∈ FoamPiece.labels (.assoc b 1 0) by simp [FoamPiece.labels]),
    splitRight, splitWord_eq_nil _ 1 0 (Or.inr rfl),
    splitWord_eq_nil (L ++ [A]) (b + 1) 0 (Or.inr rfl), Nat.add_zero, mergeAssoc, placed, e0,
    e0', mergeLeft, mergeRight, map_mul, map_one, one_mul, mul_one, whisk_whisk,
    List.nil_append, List.append_nil, List.append_assoc, mul_assoc] at e₁ e₂ ⊢
  exact e₁.trans e₂

/-- The labels of two merges, the block first. -/
theorem wordAct_twoMerges (hA : A + b + 1 ≤ n) :
    wordAct (webAct n) (mergeWord L A b) (some (eraseZeros (L ++ [A, b, 1] ++ R))) =
        some (eraseZeros (L ++ [A + b, 1] ++ R)) ∧
      wordAct (webAct n) (mergeWord (L ++ [A]) b 1) (some (eraseZeros (L ++ [A, b, 1] ++ R))) =
        some (eraseZeros (L ++ [A, b + 1] ++ R)) := by
  constructor
  · rw [wordAct_mergeWord' L A b (1 :: R) (by simp) (by omega)]; simp
  · rw [wordAct_mergeWord' (L ++ [A]) b 1 R (by simp) (by omega)]; simp

/-- A thick crossing of a rung that takes the whole upright is a zip, and back an unzip. -/
theorem thickAt_zero (hb : b + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, b, 1] ++ R))) (mergeWord L A b)
        (mergeWord L A b ++ (splitWord (L ++ [A]) b 1 ++ mergeWord (L ++ [A]) b 1))
        (thickDownAt k L A b 0 R)
        (whisk k (mergeWord L A b) [] (pieceCell k (L ++ [A]) (.zip b 1) R)) ∧
      FoamEq k n (some (eraseZeros (L ++ [A, b, 1] ++ R)))
        (mergeWord L A b ++ (splitWord (L ++ [A]) b 1 ++ mergeWord (L ++ [A]) b 1))
        (mergeWord L A b) (thickUpAt k L A b 0 R)
        (whisk k (mergeWord L A b) [] (pieceCell k (L ++ [A]) (.unzip b 1) R)) := by
  set P := L ++ [A]
  set o := some (eraseZeros (L ++ [A, b, 1] ++ R)) with ho
  have hz : pieceCell k P (.zip b 1) R ∈ foamCells k n o []
      (splitWord P b 1 ++ mergeWord P b 1) := by
    simpa [ho, P] using pieceCell_zip_mem (k := k) (n := n) P b 1 R hb
  have hu : pieceCell k P (.unzip b 1) R ∈ foamCells k n o
      (splitWord P b 1 ++ mergeWord P b 1) [] := by
    simpa [ho, P] using pieceCell_unzip_mem (k := k) (n := n) P b 1 R hb
  have z := (isWebAdjoint_split (k := k) (n := n) P b 1 R hb).zigzag_right.whisk
    (o := o) (splitWord P b 1) [] (by simp [ho, P])
    (X := splitWord P b 1 ++ mergeWord P b 1) (Y := splitWord P b 1 ++ mergeWord P b 1)
    (by simp) (by simp)
  have e₁ := (FoamEq.mul_left hz z).whisk (o := o) (mergeWord L A b) [] rfl
    (X := mergeWord L A b) (Y := mergeWord L A b ++ (splitWord P b 1 ++ mergeWord P b 1))
    (by simp) (by simp)
  have e₂ := (z.mul_right hu).whisk (o := o) (mergeWord L A b) [] rfl
    (X := mergeWord L A b ++ (splitWord P b 1 ++ mergeWord P b 1)) (Y := mergeWord L A b)
    (by simp) (by simp)
  have u : ∀ π Q C, 0 ∈ FoamPiece.labels π → pieceCell k Q π C = 1 := fun π Q C h =>
    pieceCell_eq_one Q C h
  simp only [thickDownAt, thickUpAt, squareToI, squareToN, mergeAssoc, mergeCoassoc, placed,
    swap_eq_one _ _ _ _ _ (show 0 ∈ Vertex.labels (.merge A b) ++ Vertex.labels (.merge 0 1) by
      simp [Vertex.labels]),
    u (.cap b 0) _ _ (by simp [FoamPiece.labels]), u (.cup b 0) _ _ (by simp [FoamPiece.labels]),
    u (.assoc b 0 1) _ _ (by simp [FoamPiece.labels]),
    u (.coassoc b 0 1) _ _ (by simp [FoamPiece.labels]),
    u (.cup 0 1) _ _ (by simp [FoamPiece.labels]), u (.unzip b 0) _ _ (by simp [FoamPiece.labels]),
    u (.unzip 0 1) _ _ (by simp [FoamPiece.labels]), squareI, squareN, mergeLeft, mergeRight,
    mergeWord_eq_nil _ b 0 (Or.inr rfl), mergeWord_eq_nil _ 0 1 (Or.inl rfl),
    splitWord_eq_nil _ b 0 (Or.inr rfl), splitWord_eq_nil _ 0 1 (Or.inl rfl),
    Nat.add_zero, zero_add, map_mul, map_one, mul_one, one_mul, whisk_whisk,
    List.append_nil, List.append_assoc, mul_assoc, P] at e₁ e₂ ⊢
  exact ⟨e₁, e₂⟩

variable {L A R}

/-- The labels around a block and a strand. -/
theorem ladderLabels_localSeam (r : ℕ) (hA : A + (r + 1) + 1 ≤ n) :
    some (eraseZeros (L ++ [A, r + 1, 1] ++ R)) = ladderLabels L A (r + 1) 0 (1 :: R) ∧
    wordAct (webAct n) (mergeWord (L ++ [A]) (r + 1) 1)
        (some (eraseZeros (L ++ [A, r + 1, 1] ++ R))) = ladderLabels L A (r + 1 + 1) 0 R ∧
      wordAct (webAct n) (mergeWord (L ++ [A]) (r + 1) 1)
        (some (eraseZeros (L ++ [A, r + 1, 1] ++ R))) = ladderLabels L A (r + 1) 1 R := by
  refine ⟨by simp [ladderLabels], ?_, ?_⟩ <;>
    · rw [(wordAct_twoMerges (n := n) L A (r + 1) R hA).2]
      simp [ladderLabels]

/-- Merging, the seam crossing and splitting, as crossings and the idempotent of a block. -/
theorem crossDownPassAt_mul_idempotent (r : ℕ) (hA : A + (r + 1) + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, r + 1, 1] ++ R)))
      (mergeWord L (A + (r + 1)) 1 ++ ladder L A (r + 1) 0)
      (ladder L A (r + 1 + 1) 0 ++ mergeWord (L ++ [A]) (r + 1) 1)
      (whisk k (mergeWord L (A + (r + 1)) 1) [] (thickMerge k L A (1 :: R) (r + 1) 0) *
          mergeCoassoc k L A (r + 1) 1 R *
        whisk k [] (mergeWord (L ++ [A]) (r + 1) 1)
          (thickSplit k L A R (r + 1 + 1) 0 * ladderStair k L A R (r + 1 + 1) 0))
      (whisk k (mergeWord L (A + (r + 1)) 1) [] (crossDownPassAt k L A R (r + 1) 0) *
        whisk k [] (mergeWord (L ++ [A]) (r + 1) 1)
          (thickMerge k L A R (r + 1 + 1) 0 *
            (thickSplit k L A R (r + 1 + 1) 0 * ladderStair k L A R (r + 1 + 1) 0))) := by
  set o := some (eraseZeros (L ++ [A, r + 1, 1] ++ R)) with ho
  obtain ⟨ho₁, hoB, hoB'⟩ := ladderLabels_localSeam (n := n) (L := L) (A := A) (R := R) r hA
  rw [← ho] at ho₁ hoB hoB'
  have mS : whisk k [] (mergeWord (L ++ [A]) (r + 1) 1)
      (thickSplit k L A R (r + 1 + 1) 0 * ladderStair k L A R (r + 1 + 1) 0) ∈ foamCells k n o
      (mergeWord L A (r + 1 + 1) ++ mergeWord (L ++ [A]) (r + 1) 1)
      (ladder L A (r + 1 + 1) 0 ++ mergeWord (L ++ [A]) (r + 1) 1) :=
    whisk_mem _ _ (mul_mem_cells (thickSplit_mem (by omega) (by omega))
      (ladderStair_mem (by omega))) hoB (by simp [eRung_full]) (by simp)
  have mT : whisk k [] (mergeWord (L ++ [A]) (r + 1) 1) (rungsMerge k L A (r + 1) 1 0 R) ∈
      foamCells k n o
      (mergeWord L (A + (r + 1)) 1 ++ (eRung L A 1 (r + 1) ++ mergeWord (L ++ [A]) (r + 1) 1))
      (mergeWord L A (r + 1 + 1) ++ mergeWord (L ++ [A]) (r + 1) 1) :=
    whisk_mem _ _ (rungsMerge_mem (by omega) (by omega)) (hoB.trans (by simp [ladderLabels]))
      (by simp [eRung_full]) (by simp [eRung_full])
  have mM : whisk k (mergeWord L (A + (r + 1)) 1) [] (thickMerge k L A (1 :: R) (r + 1) 0) ∈
      foamCells k n o (mergeWord L (A + (r + 1)) 1 ++ ladder L A (r + 1) 0)
      (mergeWord L (A + (r + 1)) 1 ++ mergeWord L A (r + 1)) :=
    whisk_mem _ _ (thickMerge_mem (by omega) (by omega)) (by rw [wordAct_nil, ho₁]) (by simp)
      (by simp [eRung_full])
  have pass := (thickMerge_mul_thickDownAt (k := k) (n := n) L A R (r := r) (f := 0) (by omega)
    (by omega)).whisk (o := o) (mergeWord L (A + (r + 1)) 1) [] (by simp [ho])
    (X := mergeWord L (A + (r + 1)) 1 ++ ladder L A (r + 1) 0)
    (Y := mergeWord L (A + (r + 1)) 1 ++ (eRung L A 1 (r + 1) ++ mergeWord (L ++ [A]) (r + 1) 1))
    (by simp [mergeWord_eq_nil]) (by simp)
  have hzip := (thickAt_zero (k := k) (n := n) L A (r + 1) R (by omega)).1.whisk (o := o)
    (mergeWord L (A + (r + 1)) 1) [] rfl
    (X := mergeWord L (A + (r + 1)) 1 ++ mergeWord L A (r + 1))
    (Y := mergeWord L (A + (r + 1)) 1 ++ (eRung L A 1 (r + 1) ++ mergeWord (L ++ [A]) (r + 1) 1))
    (by simp) (by simp [eRung])
  have s₀ := (FoamEq.mul_left mM hzip).mul_right (mul_mem_cells mT mS)
  have s₁ := pass.symm.mul_right (mul_mem_cells mT mS)
  have s₂ := FoamEq.mul_left mM
    ((zip_mul_rungsMerge (k := k) (n := n) L A (r + 1) R hA).mul_right mS)
  rw [show thickMerge k L A R (r + 1 + 1) 0 = whisk k (eRung L (A + (r + 1)) 0 1) []
    (thickMerge k L A R (r + 1) (1 + 0)) * rungsMerge k L A (r + 1) 1 0 R from rfl]
  simp only [eRung_full, Nat.add_zero, mergeWord_eq_nil _ _ _ (Or.inl rfl : (0 = 0 ∨ 1 = 0)),
    map_mul, whisk_whisk, List.append_nil, List.nil_append, mul_assoc]
    at s₀ s₁ s₂ ⊢
  exact (s₁.trans (s₀.trans s₂)).symm

/-- Merging, the reverse seam crossing and splitting, as crossings, the staircase and the
idempotent. -/
theorem longCross_mul_crossUpPassAt (r : ℕ) (hA : A + (r + 1) + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, r + 1, 1] ++ R)))
      (ladder L A (r + 1 + 1) 0 ++ mergeWord (L ++ [A]) (r + 1) 1)
      (mergeWord L (A + (r + 1)) 1 ++ ladder L A (r + 1) 0)
      (whisk k [] (mergeWord (L ++ [A]) (r + 1) 1) (thickMerge k L A R (r + 1 + 1) 0) *
          mergeAssoc k L A (r + 1) 1 R *
        whisk k (mergeWord L (A + (r + 1)) 1) []
          (thickSplit k L A (1 :: R) (r + 1) 0 * ladderStair k L A (1 :: R) (r + 1) 0))
      (whisk k [] (mergeWord (L ++ [A]) (r + 1) 1)
            (longCross k L A (0 :: R) (r + 1 + 1) 0 *
              whisk k (eRung L (A + (r + 1)) 0 1) [] (ladderStair k L A R (r + 1) 1)) *
          whisk k (mergeWord L (A + (r + 1)) 1) [] (crossUpPassAt k L A R (r + 1) 0) *
        whisk k (mergeWord L (A + (r + 1)) 1) []
          (thickMerge k L A (1 :: R) (r + 1) 0 *
            (thickSplit k L A (1 :: R) (r + 1) 0 * ladderStair k L A (1 :: R) (r + 1) 0))) := by
  set o := some (eraseZeros (L ++ [A, r + 1, 1] ++ R)) with ho
  obtain ⟨ho₁, hoB, hoB'⟩ := ladderLabels_localSeam (n := n) (L := L) (A := A) (R := R) r hA
  rw [← ho] at ho₁ hoB hoB'
  set mA := mergeWord L (A + (r + 1)) 1 with hmA
  set mB := mergeWord (L ++ [A]) (r + 1) 1 with hmB
  set MA := mergeWord L A (r + 1 + 1) with hMA
  set Mb := mergeWord L A (r + 1) with hMb
  have mS : whisk k mA [] (thickSplit k L A (1 :: R) (r + 1) 0 *
      ladderStair k L A (1 :: R) (r + 1) 0) ∈
      foamCells k n o (mA ++ Mb) (mA ++ ladder L A (r + 1) 0) :=
    whisk_mem _ _ (mul_mem_cells (thickSplit_mem (by omega) (by omega))
      (ladderStair_mem (by omega))) (by rw [wordAct_nil, ho₁]) (by simp [Mb, eRung_full]) (by simp)
  have mM : whisk k mA [] (thickMerge k L A (1 :: R) (r + 1) 0) ∈
      foamCells k n o (mA ++ ladder L A (r + 1) 0) (mA ++ Mb) :=
    whisk_mem _ _ (thickMerge_mem (by omega) (by omega)) (by rw [wordAct_nil, ho₁]) (by simp)
      (by simp [Mb, eRung_full])
  have mM' : whisk k [] mB (thickMerge k L A R (r + 1 + 1) 0) ∈
      foamCells k n o (ladder L A (r + 1 + 1) 0 ++ mB) (MA ++ mB) :=
    whisk_mem _ _ (thickMerge_mem (by omega) (by omega)) hoB (by simp) (by simp [MA, eRung_full])
  have mP : whisk k [] mB (rungsSplit k L A (r + 1) 0 R) ∈
      foamCells k n o (MA ++ mB) (mA ++ (eRung L A 1 (r + 1) ++ mB)) :=
    whisk_mem _ _ (rungsSplit_mem (by omega) (by omega)) (hoB.trans (by simp [ladderLabels]))
      (by simp [MA, eRung_full]) (by simp [mA, eRung_full])
  have mC : whisk k mA [] (crossUpPassAt k L A R (r + 1) 0) ∈
      foamCells k n o (mA ++ (ladder L A (r + 1) 1 ++ mB)) (mA ++ ladder L A (r + 1) 0) :=
    whisk_mem _ _ (crossUpPassAt_mem L A R (by omega) (by omega)) (by simp [ho]) (by simp [mB])
      (by simp [mergeWord_eq_nil])
  have mTS : whisk k mA mB (thickSplit k L A R (r + 1) 1) * whisk k mA mB
      (ladderStair k L A R (r + 1) 1) ∈
      foamCells k n o (mA ++ (eRung L A 1 (r + 1) ++ mB)) (mA ++ (ladder L A (r + 1) 1 ++ mB)) :=
    mul_mem_cells (y := mA ++ (ladder L A (r + 1) 1 ++ mB))
      (whisk_mem _ _ (thickSplit_mem (by omega) (by omega)) hoB' (by simp) (by simp))
      (whisk_mem _ _ (ladderStair_mem (by omega)) hoB' (by simp) (by simp))
  have hlad : ladder L A (r + 1 + 1) 0 = mA ++ ladder L A (r + 1) 1 := by
    rw [ladder, eRung_full, Nat.add_zero]
  have hu : whisk k (mA ++ Mb) [] (pieceCell k (L ++ [A]) (.unzip (r + 1) 1) R) ∈
      foamCells k n o (mA ++ (eRung L A 1 (r + 1) ++ mB)) (mA ++ Mb) :=
    whisk_mem _ _ (pieceCell_unzip_mem (L ++ [A]) (r + 1) 1 R (by omega)) (by simp [ho])
      (by simp [eRung, Mb, mB]) (by simp)
  -- longest crossings are merging and splitting
  have lcc := thickMerge_mul_thickSplit (k := k) (n := n) (L := L) (A := A) (R := 0 :: R)
    (r := r + 1 + 1) (f := 0) (by omega) (by omega)
  rw [thickMerge_congr L A (eraseZeros_cons_zero R),
    (thickSplit_congr L A (eraseZeros_cons_zero R) _ _).1,
    show ladderLabels L A (r + 1 + 1) 0 (0 :: R) = ladderLabels L A (r + 1 + 1) 0 R by
      simp [ladderLabels, eraseZeros, List.filter_cons]] at lcc
  have mst : whisk k (eRung L (A + (r + 1)) 0 1) [] (ladderStair k L A R (r + 1) 1) ∈
      foamCells k n (ladderLabels L A (r + 1 + 1) 0 R)
      (ladder L A (r + 1 + 1) 0) (ladder L A (r + 1 + 1) 0) :=
    under_top_mem (ladderStair_mem (by omega))
  have l₁ := ((lcc.mul_right mst).whisk (o := o) [] mB hoB
    (X := ladder L A (r + 1 + 1) 0 ++ mB) (Y := mA ++ (ladder L A (r + 1) 1 ++ mB)) (by simp)
    (by simp [hlad])).mul_right (mul_mem_cells mC (mul_mem_cells mM mS))
  have pass := (thickMerge_mul_thickUpAt (k := k) (n := n) L A R (r := r) (f := 0) (by omega)
    (by omega)).whisk (o := o) mA [] (by simp [ho])
    (X := mA ++ (ladder L A (r + 1) 1 ++ mB)) (Y := mA ++ Mb)
    (by simp [mB]) (by simp [Mb, eRung_full, mergeWord_eq_nil])
  have hunzip := (thickAt_zero (k := k) (n := n) L A (r + 1) R (by omega)).2.whisk (o := o) mA []
    rfl (X := mA ++ (eRung L A 1 (r + 1) ++ mB)) (Y := mA ++ Mb)
    (by simp [eRung, mB]) (by simp [Mb])
  have mMB : whisk k mA mB (thickMerge k L A R (r + 1) 1) ∈
      foamCells k n o (mA ++ (ladder L A (r + 1) 1 ++ mB)) (mA ++ (eRung L A 1 (r + 1) ++ mB)) :=
    whisk_mem _ _ (thickMerge_mem (by omega) (by omega)) hoB' (by simp) (by simp)
  have a := FoamEq.mul_left (mul_mem_cells mM' (mul_mem_cells mP mTS)) (pass.symm.mul_right mS)
  have b := FoamEq.mul_left (mul_mem_cells mM' (mul_mem_cells mP (mul_mem_cells mTS mMB)))
    (hunzip.mul_right mS)
  have retr := (thickSplit_mul_stair_mul_thickMerge (k := k) (n := n) (L := L) (A := A) (R := R)
    (r := r + 1) (f := 1) (by omega) (by omega)).whisk (o := o) mA mB hoB'
    (X := mA ++ (eRung L A 1 (r + 1) ++ mB)) (Y := mA ++ (eRung L A 1 (r + 1) ++ mB))
    (by simp) (by simp)
  have c := (FoamEq.mul_left (mul_mem_cells mM' mP) retr).mul_right (mul_mem_cells hu mS)
  have d := FoamEq.mul_left mM'
    ((rungsSplit_mul_unzip (k := k) (n := n) L A (r + 1) R hA).mul_right mS)
  rw [show thickSplit k L A R (r + 1 + 1) 0 = rungsSplit k L A (r + 1) 0 R *
    whisk k (eRung L (A + (r + 1)) 0 1) [] (thickSplit k L A R (r + 1) (1 + 0)) from rfl] at l₁
  simp only [eRung_full, Nat.add_zero, mergeWord_eq_nil _ _ _ (Or.inl rfl : (0 = 0 ∨ 1 = 0)),
    hmA, hmB, hMb, map_mul, map_one, one_mul, whisk_whisk, List.append_nil, List.nil_append,
    mul_assoc] at l₁ a b c d ⊢
  exact (((l₁.symm.trans a).trans b).trans (c.trans d)).symm

variable {b : ℕ} {lam : Fin m → ℤ}

/-- **The seam crossings between a block and a strand of label `1`** come from diagrams, both
ways. -/
theorem fromDiagram_localSeam {i j : Fin (m - 1)} (hi : L.length = i) (hj : (j : ℕ) = i + 1)
    (h : IsBounded n lam) (hd : labels lam = L ++ A :: b :: 1 :: R) (hb : 0 < b)
    (hA : A + b + 1 ≤ n) :
    FromDiagram k n lam ([((1 : ℤˣ), i), (1, j)] ++ List.replicate b (1, i))
        (List.replicate (b + 1) (1, i) ++ [((1 : ℤˣ), j)])
        (PresentedBicategory.whisk k (mergeWord L (A + b) 1) []
            (thickMerge k L A (1 :: R) b 0) * mergeCoassoc k L A b 1 R *
          PresentedBicategory.whisk k [] (mergeWord (L ++ [A]) b 1)
            (thickSplit k L A R (b + 1) 0 * ladderStair k L A R (b + 1) 0)) ∧
      FromDiagram k n lam (List.replicate (b + 1) (1, i) ++ [((1 : ℤˣ), j)])
        ([((1 : ℤˣ), i), (1, j)] ++ List.replicate b (1, i))
        (PresentedBicategory.whisk k [] (mergeWord (L ++ [A]) b 1)
            (thickMerge k L A R (b + 1) 0) * mergeAssoc k L A b 1 R *
          PresentedBicategory.whisk k (mergeWord L (A + b) 1) []
            (thickSplit k L A (1 :: R) b 0 * ladderStair k L A (1 :: R) b 0)) := by
  obtain ⟨r, rfl⟩ : ∃ r, b = r + 1 := ⟨b - 1, by omega⟩
  set o := some (eraseZeros (L ++ [A, r + 1, 1] ++ R)) with ho
  have hwl : weightLabels n lam = o := by rw [weightLabels, if_pos h, hd]; simp [ho]
  -- the strand below the block
  obtain ⟨hwj, hbj, hlj, hrj⟩ := rungWord_replicate_of_cut (i := j) (L := L ++ [A])
    (by simp; omega) (r := 1) (f := 0) (A := r + 1) (R := R) h (by rw [hd]; simp) (by omega)
  simp only [List.replicate_one, ladder, eRung_full, List.append_nil] at hwj hbj hlj hrj
  have hdj : labels (wordAct (act (glRoot m)) [((1 : ℤˣ), j)] lam) =
      L ++ A :: (r + 1 + 1 + 0) :: 0 :: R := by rw [hlj]; simp
  obtain ⟨-, -, -, hru⟩ := rungWord_replicate_of_cut hi hbj hdj (by omega)
  -- the block below the strand
  have hdb : labels lam = L ++ A :: (r + 1 + 0) :: 1 :: R := by simpa using hd
  obtain ⟨hwb, hbb, hlb, hrb⟩ := rungWord_replicate_of_cut hi h hdb (by omega)
  obtain ⟨hwjb, hbjb, hljb, hrjb⟩ := rungWord_replicate_of_cut (i := j) (L := L ++ [A + (r + 1)])
    (by simp; omega) (r := 1) (f := 0) (A := 0) (R := R) hbb (by rw [hlb]; simp) (by omega)
  simp only [List.replicate_one, ladder, eRung_full, List.append_nil, zero_add,
    mergeWord_eq_nil _ _ _ (Or.inl rfl : (0 = 0 ∨ 1 = 0))] at hwjb hbjb hljb hrjb
  obtain ⟨hwij, -, -, hrij⟩ := rungWord_replicate_of_cut (i := i) hi (r := 1) (f := 0)
    (A := A + (r + 1)) (R := 0 :: R) hbjb (by rw [hljb]; simp) (by omega)
  simp only [List.replicate_one, ladder, eRung_full, List.append_nil, Nat.add_zero] at hwij hrij
  obtain ⟨cd, cu⟩ := fromDiagram_crossPass (k := k) hi hj h hdb (by omega) (by omega)
  have hxy := wordAct_append_comm [((1 : ℤˣ), j)] (List.replicate (r + 1) (1, i)) lam
  -- the idempotents and the crossings
  have I' := fromDiagram_thickIdempotent (k := k) hi hbj hdj (by omega) (by omega)
  have I := fromDiagram_thickIdempotent (k := k) hi h hdb (by omega) (by omega)
  have lc := fromDiagram_longCross (k := k) hi hbj hdj (by omega)
  have st := (fromDiagram_ladderStair (k := k) hi (r := r + 1) (f := 1) hbj
    (A := A) (R := 0 :: R) (by rw [hdj]) (by omega)).under_top hi hbj hdj (by omega)
  have T₁ := cd.whisk [((1 : ℤˣ), i)] [] h hxy
  have T₂ := I'.whisk [] [((1 : ℤˣ), j)] hwj rfl
  have T₃ := (lc.mul st).whisk [] [((1 : ℤˣ), j)] hwj rfl
  have T₄ := cu.whisk [((1 : ℤˣ), i)] [] h hxy.symm
  have T₅ := I.whisk [((1 : ℤˣ), i), (1, j)] [] h rfl
  have hij : wordAct (act (glRoot m)) ([((1 : ℤˣ), j)] ++ List.replicate (r + 1) (1, i)) lam =
      wordAct (act (glRoot m)) [((1 : ℤˣ), j)]
        (wordAct (act (glRoot m)) (List.replicate (r + 1) (1, i)) lam) := wordAct_append ..
  have hpi : rungWord n [((1 : ℤˣ), i)] (wordAct (act (glRoot m))
      ([((1 : ℤˣ), j)] ++ List.replicate (r + 1) (1, i)) lam) = mergeWord L (A + (r + 1)) 1 := by
    rw [hij]; exact hrij
  have hpij : rungWord n [((1 : ℤˣ), i), (1, j)]
      (wordAct (act (glRoot m)) (List.replicate (r + 1) (1, i)) lam) =
      mergeWord L (A + (r + 1)) 1 := by
    rw [show [((1 : ℤˣ), i), ((1 : ℤˣ), j)] = [((1 : ℤˣ), i)] ++ [(1, j)] from rfl,
      rungWord_append, hrij, hrjb, List.append_nil]
  simp only [List.append_nil, List.nil_append] at T₁ T₂ T₃ T₄ T₅
  rw [← hxy] at T₄
  rw [hrj] at T₂ T₃
  rw [hpi] at T₁ T₄
  rw [hpij] at T₅
  simp only [rungWord] at T₁ T₂ T₃ T₄ T₅
  simp only [List.cons_append, List.nil_append] at T₁ T₂ T₃ T₄ T₅
  -- the webs
  have hx : rungWord n ([((1 : ℤˣ), i), (1, j)] ++ List.replicate (r + 1) (1, i)) lam =
      mergeWord L (A + (r + 1)) 1 ++ ladder L A (r + 1) 0 := by
    rw [rungWord_append, hpij, hrb]
  have hy : rungWord n (List.replicate (r + 1 + 1) (1, i) ++ [((1 : ℤˣ), j)]) lam =
      ladder L A (r + 1 + 1) 0 ++ mergeWord (L ++ [A]) (r + 1) 1 := by
    rw [rungWord_append, hru, hrj]
  simp only [List.cons_append, List.nil_append] at hx
  have hR : eraseZeros (0 :: R) = eraseZeros R := eraseZeros_cons_zero R
  obtain ⟨cs₁, cs₂⟩ := thickSplit_congr (k := k) L A hR (r + 1 + 1) 0
  obtain ⟨-, cs₃⟩ := thickSplit_congr (k := k) L A hR (r + 1) 1
  rw [Nat.add_zero] at T₂ T₃
  constructor
  · rw [← List.cons_append, ← List.replicate_succ] at T₁
    refine (T₁.mul T₂).congr ?_
    rw [hwl, hx, hy, thickMerge_congr L A hR, cs₁, cs₂]
    exact crossDownPassAt_mul_idempotent r hA
  · rw [← List.cons_append, ← List.replicate_succ] at T₄
    refine ((T₃.mul T₄).mul T₅).congr ?_
    rw [hwl, hx, hy, cs₃]
    exact longCross_mul_crossUpPassAt r hA

end FoamCat
