/-
Three rungs `E_i E_{i+1} E_i` as a web of three uprights between a merge and a split.
-/
import Canon.Lemmas.FoamCategories.FoamKLR.Braid.Crossings
import Canon.Lemmas.FoamCategories.FoamKLR.SameColour.Crossing

/-!
# Three rungs `E_i E_{i+1} E_i` and the relation on three uprights

The relation `R3KLR1` of Queffelec and Rose lives on the uprights `0`, `e + 1`, `1`. On any
uprights `A`, `e + 1`, `c + 1` the web `E_i E_{i+1} E_i` is isomorphic to that web with a merge
above and a split below.

* `FoamCat.braidWeb`, `FoamCat.normalWeb`: the two webs.
* `FoamCat.toNormal`, `FoamCat.fromNormal`, `FoamCat.toNormal_mul_fromNormal`: the isomorphism.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The upper part of the isomorphism of two rungs with a digon: an exchange of heights and a
seam crossing of merges. -/
noncomputable def eeLift (k : Type u) [CommRing k] (L : List ℕ) (A f : ℕ) (R : List ℕ) :
    FoamCell k :=
  placed k (mergeWord L (A + 1) 1) L (.interchangeInv (.merge A 1) [] (.split 1 f)) R [] *
    whisk k [] (splitWord (L ++ [A, 1]) 1 f) (mergeCoassoc k L A 1 1 (f :: R))

/-- The inverse of `eeLift`. -/
noncomputable def eeLower (k : Type u) [CommRing k] (L : List ℕ) (A f : ℕ) (R : List ℕ) :
    FoamCell k :=
  whisk k [] (splitWord (L ++ [A, 1]) 1 f) (mergeAssoc k L A 1 1 (f :: R)) *
    placed k (mergeWord L (A + 1) 1) L (.interchange (.merge A 1) [] (.split 1 f)) R []

section Lift

variable {L : List ℕ} {A f : ℕ} {R : List ℕ}

/-- The foam to the digon is `eeLift` followed by a seam crossing of splits. -/
theorem eeToDigon_eq :
    eeToDigon k L A f R = whisk k [] (splitWord (L ++ [A]) 1 (1 + f)) (eeLift k L A f R) *
      whisk k (mergeRight L A 1 1) [] (pieceCell k (L ++ [A]) (.coassoc 1 1 f) R) := by
  simp [eeToDigon, eeLift, placed, map_mul, whisk_whisk, splitRight]

/-- The foam from the digon is a seam crossing of splits followed by `eeLower`. -/
theorem eeFromDigon_eq :
    eeFromDigon k L A f R =
      whisk k (mergeRight L A 1 1) [] (pieceCell k (L ++ [A]) (.assoc 1 1 f) R) *
        whisk k [] (splitWord (L ++ [A]) 1 (1 + f)) (eeLower k L A f R) := by
  simp [eeFromDigon, eeLower, placed, map_mul, whisk_whisk, splitRight, mul_assoc]

/-- The lift goes from the upper webs of two rungs to a rung `2` with the merge on it. -/
theorem eeLift_mem (hA : A + 2 ≤ n) :
    eeLift k L A f R ∈ foamCells k n (some (eraseZeros (L ++ [A, 1, f + 1] ++ R)))
        (eRung L (A + 1) f 1 ++ mergeWord L A 1)
        (mergeRight L A 1 1 ++ splitWord (L ++ [A, 1]) 1 f) ∧
      eeLower k L A f R ∈ foamCells k n (some (eraseZeros (L ++ [A, 1, f + 1] ++ R)))
        (mergeRight L A 1 1 ++ splitWord (L ++ [A, 1]) 1 f)
        (eRung L (A + 1) f 1 ++ mergeWord L A 1) := by
  obtain ⟨hi, hi'⟩ := interchange_merge_split_mem (k := k) (n := n) L A f R (by omega)
  have ho : wordAct (webAct n) (splitWord (L ++ [A, 1]) 1 f)
      (some (eraseZeros (L ++ [A, 1, f + 1] ++ R))) =
      some (eraseZeros (L ++ [A, 1, 1] ++ f :: R)) := by
    rw [wordAct_splitWord' (L ++ [A, 1]) 1 f R (by simp [add_comm 1 f])]
    simp
  constructor
  · refine mul_mem_cells (y := mergeLeft L A 1 1 ++ splitWord (L ++ [A, 1]) 1 f) ?_ ?_
    · exact placed_mem _ _ hi' (by simp [add_comm 1 f]) (by simp [eRung]) (by simp [mergeLeft])
    · exact whisk_mem _ _ (mergeCoassoc_mem L A 1 1 (f :: R) (by omega)) ho (by simp) (by simp)
  · refine mul_mem_cells (y := mergeLeft L A 1 1 ++ splitWord (L ++ [A, 1]) 1 f) ?_ ?_
    · exact whisk_mem _ _ (mergeAssoc_mem L A 1 1 (f :: R) (by omega)) ho (by simp) (by simp)
    · exact placed_mem _ _ hi (by simp [add_comm 1 f]) (by simp [mergeLeft]) (by simp [eRung])

/-- Lifting and lowering back is the identity foam. -/
theorem eeLift_mul_eeLower (hA : A + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, 1, f + 1] ++ R)))
      (eRung L (A + 1) f 1 ++ mergeWord L A 1) (eRung L (A + 1) f 1 ++ mergeWord L A 1)
      (eeLift k L A f R * eeLower k L A f R) 1 := by
  have hi := ((interchange_merge_split_inverse (k := k) (n := n) L A f R (by omega)).2).whisk
    (mergeWord L (A + 1) 1) [] (o := some (eraseZeros (L ++ [A, 1, f + 1] ++ R)))
    (by simp [add_comm 1 f]) (X := eRung L (A + 1) f 1 ++ mergeWord L A 1)
    (Y := eRung L (A + 1) f 1 ++ mergeWord L A 1) (by simp [eRung]) (by simp [eRung])
  have hm := (mergeCoassoc_mul_mergeAssoc (k := k) (n := n) L A 1 1 (f :: R) (by omega)).whisk []
    (splitWord (L ++ [A, 1]) 1 f) (o := some (eraseZeros (L ++ [A, 1, f + 1] ++ R)))
    (by rw [wordAct_splitWord' (L ++ [A, 1]) 1 f R (by simp [add_comm 1 f])]; simp)
    (List.nil_append _) (List.nil_append _)
  have h₁ : placed k (mergeWord L (A + 1) 1) L (.interchangeInv (.merge A 1) [] (.split 1 f)) R []
      ∈ foamCells k n (some (eraseZeros (L ++ [A, 1, f + 1] ++ R)))
        (eRung L (A + 1) f 1 ++ mergeWord L A 1)
        (mergeLeft L A 1 1 ++ splitWord (L ++ [A, 1]) 1 f) :=
    placed_mem _ _ (interchange_merge_split_mem L A f R (by omega)).2 (by simp [add_comm 1 f])
      (by simp [eRung]) (by simp [mergeLeft])
  have h₂ : placed k (mergeWord L (A + 1) 1) L (.interchange (.merge A 1) [] (.split 1 f)) R []
      ∈ foamCells k n (some (eraseZeros (L ++ [A, 1, f + 1] ++ R)))
        (mergeLeft L A 1 1 ++ splitWord (L ++ [A, 1]) 1 f)
        (eRung L (A + 1) f 1 ++ mergeWord L A 1) :=
    placed_mem _ _ (interchange_merge_split_mem L A f R (by omega)).1 (by simp [add_comm 1 f])
      (by simp [mergeLeft]) (by simp [eRung])
  simp only [map_mul, map_one] at hi hm
  have s := (FoamEq.mul_left h₁ hm).mul_right h₂
  simp only [eeLift, eeLower, placed, mul_assoc, one_mul] at s hi ⊢
  exact s.trans hi

end Lift

variable (L : List ℕ) (A e c : ℕ) (R : List ℕ)

/-- The web `E_i E_{i+1} E_i` out of the labels `A`, `e + 1`, `c + 1`. -/
def braidWeb : List WebStep := eRung L (A + 1) e 1 ++ downWeb L A e c

/-- The web of the relation `R3KLR1`, between a merge above and a split below. -/
def normalWeb : List WebStep :=
  mergeWord L A 2 ++ (mergeWord (L ++ [A]) 1 1 ++ splitWord (L ++ [A] ++ [1]) 1 e ++
    mergeWord (L ++ [A] ++ [1]) e 1 ++ splitWord (L ++ [A]) 1 e) ++
    splitWord (L ++ [A, e + 1]) 1 c

/-- From `E_i E_{i+1} E_i` to the web of the relation on three uprights. -/
noncomputable def toNormal (k : Type u) [CommRing k] (L : List ℕ) (A e c : ℕ) (R : List ℕ) :
    FoamCell k :=
  whisk k (eRung L (A + 1) e 1) [] (downExchanges k L A e c R) *
    whisk k [] (squareN (L ++ [A]) 1 1 e ++ splitWord (L ++ [A, e + 1]) 1 c)
      (eeLift k L A e (c :: R))

/-- From the web of the relation on three uprights to `E_i E_{i+1} E_i`. -/
noncomputable def fromNormal (k : Type u) [CommRing k] (L : List ℕ) (A e c : ℕ) (R : List ℕ) :
    FoamCell k :=
  whisk k [] (squareN (L ++ [A]) 1 1 e ++ splitWord (L ++ [A, e + 1]) 1 c)
      (eeLower k L A e (c :: R)) *
    whisk k (eRung L (A + 1) e 1) [] (upExchanges k L A e c R)

variable {L A e c R}

/-- The labels below the merges of two rungs. -/
theorem wordAct_lowerSquare (he : e + 1 ≤ n) :
    wordAct (webAct n) (squareN (L ++ [A]) 1 1 e ++ splitWord (L ++ [A, e + 1]) 1 c)
        (some (eraseZeros (L ++ [A, e + 1, c + 1] ++ R))) =
      some (eraseZeros (L ++ [A, 1, e + 1] ++ c :: R)) := by
  rw [wordAct_append, wordAct_squareBase, squareN, wordAct_append,
    wordAct_splitWord' (L ++ [A]) 1 e (1 :: c :: R) (by simp),
    wordAct_mergeWord' (L ++ [A] ++ [1]) e 1 (c :: R) (by simp) (by omega)]
  simp

/-- The isomorphism is made of foams. -/
theorem toNormal_mem (hA : A + 2 ≤ n) (he : e + 1 ≤ n) :
    toNormal k L A e c R ∈ foamCells k n (some (eraseZeros (L ++ [A, e + 1, c + 1] ++ R)))
        (braidWeb L A e c) (normalWeb L A e c) ∧
      fromNormal k L A e c R ∈ foamCells k n (some (eraseZeros (L ++ [A, e + 1, c + 1] ++ R)))
        (normalWeb L A e c) (braidWeb L A e c) := by
  have hd := downExchanges_mem (k := k) (n := n) (L := L) (a := A) (b := e) (c := c) (R := R)
    (by omega) he
  have hu := upExchanges_mem (k := k) (n := n) (L := L) (a := A) (b := e) (c := c) (R := R)
    (by omega) he
  constructor
  · refine mul_mem_cells (y := eRung L (A + 1) e 1 ++ upSquareWeb L A e c) ?_ ?_
    · exact whisk_mem _ _ hd rfl (by simp [braidWeb]) (by simp)
    · exact whisk_mem _ _ (eeLift_mem hA).1 (wordAct_lowerSquare he) (by simp [upSquareWeb])
        (by simp [normalWeb, mergeRight, squareN])
  · refine mul_mem_cells (y := eRung L (A + 1) e 1 ++ upSquareWeb L A e c) ?_ ?_
    · exact whisk_mem _ _ (eeLift_mem hA).2 (wordAct_lowerSquare he)
        (by simp [normalWeb, mergeRight, squareN]) (by simp [upSquareWeb])
    · exact whisk_mem _ _ hu rfl (by simp) (by simp [braidWeb])

/-- Going to the web of the relation and back is the identity foam. -/
theorem toNormal_mul_fromNormal (hA : A + 2 ≤ n) (he : e + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, e + 1, c + 1] ++ R))) (braidWeb L A e c)
      (braidWeb L A e c) (toNormal k L A e c R * fromNormal k L A e c R) 1 := by
  have hd := whisk_mem (eRung L (A + 1) e 1) [] (downExchanges_mem (k := k) (n := n) (L := L)
      (a := A) (b := e) (c := c) (R := R) (by omega) he) rfl
    (X := braidWeb L A e c) (Y := eRung L (A + 1) e 1 ++ upSquareWeb L A e c)
    (by simp [braidWeb]) (by simp)
  have hu := whisk_mem (eRung L (A + 1) e 1) [] (upExchanges_mem (k := k) (n := n) (L := L)
      (a := A) (b := e) (c := c) (R := R) (by omega) he) rfl
    (X := eRung L (A + 1) e 1 ++ upSquareWeb L A e c) (Y := braidWeb L A e c)
    (by simp) (by simp [braidWeb])
  have hl := (eeLift_mul_eeLower (k := k) (n := n) (L := L) (f := e) (R := c :: R) hA).whisk []
    (squareN (L ++ [A]) 1 1 e ++ splitWord (L ++ [A, e + 1]) 1 c)
    (o := some (eraseZeros (L ++ [A, e + 1, c + 1] ++ R))) (wordAct_lowerSquare he)
    (X := eRung L (A + 1) e 1 ++ upSquareWeb L A e c)
    (Y := eRung L (A + 1) e 1 ++ upSquareWeb L A e c)
    (by simp [upSquareWeb]) (by simp [upSquareWeb])
  have hx := (downExchanges_mul_upExchanges (k := k) (n := n) (L := L) (a := A) (b := e) (c := c)
    (R := R) (by omega) he).whisk (eRung L (A + 1) e 1) []
    (o := some (eraseZeros (L ++ [A, e + 1, c + 1] ++ R))) rfl
    (X := braidWeb L A e c) (Y := braidWeb L A e c) (by simp [braidWeb]) (by simp [braidWeb])
  simp only [map_mul, map_one] at hl hx
  have s := (FoamEq.mul_left hd hl).mul_right hu
  simp only [toNormal, fromNormal, mul_assoc, one_mul] at s hx ⊢
  exact s.trans hx

end FoamCat
