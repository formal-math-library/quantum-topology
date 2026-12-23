/-
Three rungs `E_{i+1} E_i E_{i+1}` as a web of three uprights between a merge and a split.
-/
import Canon.Lemmas.FoamCategories.FoamKLR.Braid.NormalForm

/-!
# Three rungs `E_{i+1} E_i E_{i+1}` and the relation on three uprights

The relation `R3KLR2` of Queffelec and Rose lives on the uprights `0`, `e`, `2`. On any uprights
`A`, `e`, `c + 2` the web `E_{i+1} E_i E_{i+1}` is isomorphic to that web with a merge above and
a split below.

* `FoamCat.braidWebDown`, `FoamCat.normalWebDown`: the two webs.
* `FoamCat.rungLift`, `FoamCat.rungLower`: a split and a rung as a merge on two splits.
* `FoamCat.toNormalDown`, `FoamCat.fromNormalDown`: the isomorphism.
* `FoamCat.eeToDigon_rungLift`: the foam to the digon through `rungLift`.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

/-- A split above a rung becomes a merge on two splits: an exchange of heights and a seam
crossing. -/
noncomputable def rungLift (k : Type u) [CommRing k] (L : List ℕ) (e c : ℕ) (R : List ℕ) :
    FoamCell k :=
  placed k [] L (.interchangeInv (.merge e 1) [] (.split 1 c)) R
      (splitWord (L ++ [e]) 1 (1 + c)) *
    whisk k (mergeWord L e 1) [] (pieceCell k (L ++ [e]) (.coassoc 1 1 c) R)

/-- The inverse of `rungLift`. -/
noncomputable def rungLower (k : Type u) [CommRing k] (L : List ℕ) (e c : ℕ) (R : List ℕ) :
    FoamCell k :=
  whisk k (mergeWord L e 1) [] (pieceCell k (L ++ [e]) (.assoc 1 1 c) R) *
    placed k [] L (.interchange (.merge e 1) [] (.split 1 c)) R (splitWord (L ++ [e]) 1 (1 + c))

/-- The web `E_{i+1} E_i E_{i+1}` out of the labels `A`, `e`, `c + 2`. -/
def braidWebDown (L : List ℕ) (A e c : ℕ) : List WebStep :=
  downWeb L A e c ++ eRung (L ++ [A]) e (1 + c) 1

/-- The web of the relation `R3KLR2`, between a merge above and a split below. -/
def normalWebDown (L : List ℕ) (A e c : ℕ) : List WebStep :=
  mergeWord L A 1 ++ (mergeWord (L ++ [A] ++ [1]) e 1 ++ splitWord (L ++ [A]) 1 e ++
    mergeWord (L ++ [A]) e 1 ++ splitWord (L ++ [A] ++ [e]) 1 1) ++
    splitWord (L ++ [A, e]) 2 c

/-- From `E_{i+1} E_i E_{i+1}` to the web of the relation on three uprights. -/
noncomputable def toNormalDown (k : Type u) [CommRing k] (L : List ℕ) (A e c : ℕ) (R : List ℕ) :
    FoamCell k :=
  whisk k [] (eRung (L ++ [A]) e (1 + c) 1) (downExchanges k L A e c R) *
    whisk k (mergeWord L A 1 ++ squareN (L ++ [A]) 1 1 e) [] (rungLift k (L ++ [A]) e c R)

/-- From the web of the relation on three uprights to `E_{i+1} E_i E_{i+1}`. -/
noncomputable def fromNormalDown (k : Type u) [CommRing k] (L : List ℕ) (A e c : ℕ)
    (R : List ℕ) : FoamCell k :=
  whisk k (mergeWord L A 1 ++ squareN (L ++ [A]) 1 1 e) [] (rungLower k (L ++ [A]) e c R) *
    whisk k [] (eRung (L ++ [A]) e (1 + c) 1) (upExchanges k L A e c R)

variable {L : List ℕ} {A e c : ℕ} {R : List ℕ}

/-- The labels above the split in a lifted rung. -/
theorem wordAct_rungSplit :
    wordAct (webAct n) (splitWord (L ++ [e]) 1 (1 + c))
        (some (eraseZeros (L ++ [e, c + 2] ++ R))) =
      some (eraseZeros (L ++ [e, 1, 1 + c] ++ R)) := by
  rw [wordAct_splitWord' (L ++ [e]) 1 (1 + c) R (by simp [show 1 + (1 + c) = c + 2 by omega])]
  simp

/-- The lift and its inverse are foams. -/
theorem rungLift_mem (he : e + 1 ≤ n) :
    rungLift k L e c R ∈ foamCells k n (some (eraseZeros (L ++ [e, c + 2] ++ R)))
        (splitWord (L ++ [e + 1]) 1 c ++ eRung L e (1 + c) 1)
        (mergeWord L e 1 ++ splitLeft (L ++ [e]) 1 1 c) ∧
      rungLower k L e c R ∈ foamCells k n (some (eraseZeros (L ++ [e, c + 2] ++ R)))
        (mergeWord L e 1 ++ splitLeft (L ++ [e]) 1 1 c)
        (splitWord (L ++ [e + 1]) 1 c ++ eRung L e (1 + c) 1) := by
  obtain ⟨hi, hi'⟩ := interchange_merge_split_mem (k := k) (n := n) L e c R (by omega)
  constructor
  · exact mul_mem_cells (y := mergeWord L e 1 ++ splitRight (L ++ [e]) 1 1 c)
      (placed_mem _ _ hi' wordAct_rungSplit (by simp [eRung]) (by simp [splitRight]))
      (whisk_mem _ _ (pieceCell_coassoc_mem (L ++ [e]) 1 1 c R)
        (by simp [show 1 + 1 + c = c + 2 by omega]) (by simp) (by simp))
  · exact mul_mem_cells (y := mergeWord L e 1 ++ splitRight (L ++ [e]) 1 1 c)
      (whisk_mem _ _ (pieceCell_assoc_mem (L ++ [e]) 1 1 c R)
        (by simp [show 1 + 1 + c = c + 2 by omega]) (by simp) (by simp))
      (placed_mem _ _ hi wordAct_rungSplit (by simp [splitRight]) (by simp [eRung]))

/-- Lifting a rung and lowering it back is the identity foam. -/
theorem rungLift_mul_rungLower (he : e + 1 ≤ n) (hc : c + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [e, c + 2] ++ R)))
      (splitWord (L ++ [e + 1]) 1 c ++ eRung L e (1 + c) 1)
      (splitWord (L ++ [e + 1]) 1 c ++ eRung L e (1 + c) 1)
      (rungLift k L e c R * rungLower k L e c R) 1 := by
  obtain ⟨hi, hi'⟩ := interchange_merge_split_mem (k := k) (n := n) L e c R (by omega)
  have m := whisk_mem (o := some (eraseZeros (L ++ [e, c + 2] ++ R))) []
    (splitWord (L ++ [e]) 1 (1 + c)) hi wordAct_rungSplit rfl rfl
  have m' := whisk_mem (o := some (eraseZeros (L ++ [e, c + 2] ++ R))) []
    (splitWord (L ++ [e]) 1 (1 + c)) hi' wordAct_rungSplit rfl rfl
  have e₁ := (coassoc_mul_assoc (k := k) (n := n) (L ++ [e]) 1 1 c R (by omega)).whisk
    (mergeWord L e 1) [] (o := some (eraseZeros (L ++ [e, c + 2] ++ R)))
    (by simp [show 1 + 1 + c = c + 2 by omega]) rfl rfl
  have e₂ := ((interchange_merge_split_inverse (k := k) (n := n) L e c R (by omega)).2).whisk []
    (splitWord (L ++ [e]) 1 (1 + c)) (o := some (eraseZeros (L ++ [e, c + 2] ++ R)))
    wordAct_rungSplit rfl rfl
  simp only [rungLift, rungLower, placed, splitRight, eRung, map_mul, map_one, List.append_assoc,
    List.cons_append, List.nil_append, List.append_nil, mul_assoc] at m m' e₁ e₂ ⊢
  have s := (FoamEq.mul_left m' e₁).mul_right m
  simp only [mul_assoc, one_mul] at s
  exact s.trans e₂

/-- The labels above the lowest rung. -/
theorem wordAct_downBase (he : e + 1 ≤ n) :
    wordAct (webAct n) (eRung (L ++ [A]) e (1 + c) 1)
        (some (eraseZeros (L ++ [A, e, c + 2] ++ R))) =
      some (eraseZeros (L ++ [A, e + 1, c + 1] ++ R)) := by
  rw [eRung, wordAct_append,
    wordAct_splitWord' (L ++ [A] ++ [e]) 1 (1 + c) R
      (by simp [show 1 + (1 + c) = c + 2 by omega]),
    wordAct_mergeWord' (L ++ [A]) e 1 ((1 + c) :: R) (by simp) (by omega)]
  simp [add_comm 1 c]

/-- The isomorphism is made of foams. -/
theorem toNormalDown_mem (hA : A + 1 ≤ n) (he : e + 1 ≤ n) :
    toNormalDown k L A e c R ∈ foamCells k n (some (eraseZeros (L ++ [A, e, c + 2] ++ R)))
        (braidWebDown L A e c) (normalWebDown L A e c) ∧
      fromNormalDown k L A e c R ∈ foamCells k n (some (eraseZeros (L ++ [A, e, c + 2] ++ R)))
        (normalWebDown L A e c) (braidWebDown L A e c) := by
  constructor
  · refine mul_mem_cells (y := upSquareWeb L A e c ++ eRung (L ++ [A]) e (1 + c) 1) ?_ ?_
    · exact whisk_mem _ _ (downExchanges_mem hA he) (wordAct_downBase he) (by simp [braidWebDown])
        (by simp)
    · exact whisk_mem _ _ (rungLift_mem he).1 (by simp) (by simp [upSquareWeb])
        (by simp [normalWebDown, splitLeft, squareN])
  · refine mul_mem_cells (y := upSquareWeb L A e c ++ eRung (L ++ [A]) e (1 + c) 1) ?_ ?_
    · exact whisk_mem _ _ (rungLift_mem he).2 (by simp)
        (by simp [normalWebDown, splitLeft, squareN]) (by simp [upSquareWeb])
    · exact whisk_mem _ _ (upExchanges_mem hA he) (wordAct_downBase he) (by simp)
        (by simp [braidWebDown])

/-- Going to the web of the relation and back is the identity foam. -/
theorem toNormalDown_mul_fromNormalDown (hA : A + 1 ≤ n) (he : e + 1 ≤ n) (hc : c + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, e, c + 2] ++ R))) (braidWebDown L A e c)
      (braidWebDown L A e c) (toNormalDown k L A e c R * fromNormalDown k L A e c R) 1 := by
  have md := whisk_mem (o := some (eraseZeros (L ++ [A, e, c + 2] ++ R))) []
    (eRung (L ++ [A]) e (1 + c) 1) (downExchanges_mem (k := k) (n := n) (L := L) (a := A) (b := e)
      (c := c) (R := R) hA he) (wordAct_downBase he) rfl rfl
  have mu := whisk_mem (o := some (eraseZeros (L ++ [A, e, c + 2] ++ R))) []
    (eRung (L ++ [A]) e (1 + c) 1) (upExchanges_mem (k := k) (n := n) (L := L) (a := A) (b := e)
      (c := c) (R := R) hA he) (wordAct_downBase he) rfl rfl
  have e₁ := (rungLift_mul_rungLower (k := k) (n := n) (L := L ++ [A]) (c := c) (R := R) he
    hc).whisk (mergeWord L A 1 ++ squareN (L ++ [A]) 1 1 e) []
    (o := some (eraseZeros (L ++ [A, e, c + 2] ++ R))) (by simp) rfl rfl
  have e₂ := (downExchanges_mul_upExchanges (k := k) (n := n) (L := L) (a := A) (b := e) (c := c)
    (R := R) hA he).whisk [] (eRung (L ++ [A]) e (1 + c) 1)
    (o := some (eraseZeros (L ++ [A, e, c + 2] ++ R))) (wordAct_downBase he) rfl rfl
  simp only [toNormalDown, fromNormalDown, braidWebDown, upSquareWeb, map_mul, map_one,
    List.append_assoc, List.cons_append, List.nil_append, List.append_nil, mul_assoc]
    at md mu e₁ e₂ ⊢
  have s := (FoamEq.mul_left md e₁).mul_right mu
  simp only [mul_assoc, one_mul] at s
  exact s.trans e₂

/-- The foam to the digon: the lift of the lower rung, then a seam crossing of merges. -/
theorem eeToDigon_rungLift (he : e + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [e, c + 2] ++ R))) (eeWeb L e c) (digonWeb L e c)
      (eeToDigon k L e c R)
      (whisk k (mergeWord L (e + 1) 1) [] (rungLift k L e c R) *
        whisk k [] (splitLeft (L ++ [e]) 1 1 c) (mergeCoassoc k L e 1 1 (c :: R))) := by
  have wR : wordAct (webAct n) (splitRight (L ++ [e]) 1 1 c)
      (some (eraseZeros (L ++ [e, c + 2] ++ R))) =
      some (eraseZeros (L ++ [e, 1, 1] ++ c :: R)) := by
    have := wordAct_splitRight (n := n) (L ++ [e]) 1 1 c R
    simpa [show 1 + 1 + c = c + 2 by omega] using this
  have hc := pieceCell_coassoc_mem (k := k) (n := n) (L ++ [e]) 1 1 c R
  simp only [show 1 + 1 + c = c + 2 by omega, List.append_assoc, List.cons_append,
    List.nil_append] at hc
  have ex := FoamEq.exchange hc (o' := some (eraseZeros (L ++ [e, 1, 1] ++ c :: R)))
    (by simpa using wR) (mergeCoassoc_mem (k := k) (n := n) L e 1 1 (c :: R) (by omega))
  have m := whisk_mem (o := some (eraseZeros (L ++ [e, c + 2] ++ R))) (mergeWord L (e + 1) 1)
    (splitWord (L ++ [e]) 1 (1 + c))
    (interchange_merge_split_mem (k := k) (n := n) L e c R (by omega)).2 wordAct_rungSplit rfl rfl
  simp only [eeToDigon, rungLift, eeWeb, digonWeb, eRung, placed, mergeLeft, mergeRight, splitLeft,
    splitRight, map_mul, whisk_whisk, List.append_assoc, List.cons_append, List.nil_append,
    List.append_nil, Nat.reduceAdd, mul_assoc] at ex m ⊢
  exact FoamEq.mul_left m ex

/-- The foam from the digon: a seam crossing of merges, then the lowering of the lower rung. -/
theorem eeFromDigon_rungLower (he : e + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [e, c + 2] ++ R))) (digonWeb L e c) (eeWeb L e c)
      (eeFromDigon k L e c R)
      (whisk k [] (splitLeft (L ++ [e]) 1 1 c) (mergeAssoc k L e 1 1 (c :: R)) *
        whisk k (mergeWord L (e + 1) 1) [] (rungLower k L e c R)) := by
  have wL : wordAct (webAct n) (splitLeft (L ++ [e]) 1 1 c)
      (some (eraseZeros (L ++ [e, c + 2] ++ R))) =
      some (eraseZeros (L ++ [e, 1, 1] ++ c :: R)) := by
    have := wordAct_splitLeft (n := n) (L ++ [e]) 1 1 c R
    simpa [show 1 + 1 + c = c + 2 by omega] using this
  have hc := pieceCell_assoc_mem (k := k) (n := n) (L ++ [e]) 1 1 c R
  simp only [show 1 + 1 + c = c + 2 by omega, List.append_assoc, List.cons_append,
    List.nil_append] at hc
  have ex := (FoamEq.exchange hc (o' := some (eraseZeros (L ++ [e, 1, 1] ++ c :: R)))
    (by simpa using wL) (mergeAssoc_mem (k := k) (n := n) L e 1 1 (c :: R) (by omega))).symm
  have m := whisk_mem (o := some (eraseZeros (L ++ [e, c + 2] ++ R))) (mergeWord L (e + 1) 1)
    (splitWord (L ++ [e]) 1 (1 + c))
    (interchange_merge_split_mem (k := k) (n := n) L e c R (by omega)).1 wordAct_rungSplit rfl rfl
  simp only [eeFromDigon, rungLower, eeWeb, digonWeb, eRung, placed, mergeLeft,
    mergeRight, splitLeft,
    splitRight, map_mul, whisk_whisk, List.append_assoc, List.cons_append, List.nil_append,
    List.append_nil, Nat.reduceAdd, mul_assoc] at ex m ⊢
  have s := ex.mul_right m
  simp only [mul_assoc] at s
  exact s

end FoamCat
