/-
The upper and lower halves of the term of the braid relation through `E_{i+1} E_i E_i`.
-/
import Canon.Lemmas.FoamCategories.FoamKLR.Braid.NormalForm
import Canon.Lemmas.FoamCategories.FoamKLR.Braid.SquarePastMerge

/-!
# The halves of the term through `E_{i+1} E_i E_i`

The square on the middle sheet, the exchange of two merges and the lift of two rungs to a rung
`2` become, piece by piece, the lift, the square beside it and a slide of two merges.

* `FoamCat.squareLift_eq`, `FoamCat.squareLower_eq`: the two halves.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The square, the exchange of two merges and the lift of two rungs to a rung `2`. -/
noncomputable def squareLift (k : Type u) [CommRing k] (L : List ℕ) (A f : ℕ) (R : List ℕ) :
    FoamCell k :=
  whisk k (mergeWord L (A + 1) 1) (mergeWord L A 1) (squareToN k (L ++ [A + 1]) 1 1 f R) *
    placed k [] L (.interchange (.merge (A + 1) 1) [] (.merge f 1)) R
      (splitWord (L ++ [A + 1]) 1 f ++ mergeWord L A 1) *
    whisk k (mergeWord (L ++ [A + 2]) f 1) [] (eeLift k L A f (1 :: R))

/-- The reverse of `squareLift`. -/
noncomputable def squareLower (k : Type u) [CommRing k] (L : List ℕ) (A f : ℕ) (R : List ℕ) :
    FoamCell k :=
  whisk k (mergeWord (L ++ [A + 2]) f 1) [] (eeLower k L A f (1 :: R)) *
    placed k [] L (.interchangeInv (.merge (A + 1) 1) [] (.merge f 1)) R
      (splitWord (L ++ [A + 1]) 1 f ++ mergeWord L A 1) *
    whisk k (mergeWord L (A + 1) 1) (mergeWord L A 1) (squareToI k (L ++ [A + 1]) 1 1 f R)

variable {L : List ℕ} {A f : ℕ} {R : List ℕ}

/-- The square past a merge, followed by the exchange of that merge with the upper split. -/
theorem squareToN_merge_lift (hA : A + 1 ≤ n) (hf : f + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R)))
      (squareI (L ++ [A + 1]) 1 1 f ++ mergeWord L A 1)
      (mergeWord (L ++ [A + 1, 1]) f 1 ++ mergeWord L A 1 ++ splitWord (L ++ [A, 1]) 1 f)
      (whisk k [] (mergeWord L A 1) (squareToN k (L ++ [A + 1]) 1 1 f R) *
        placed k (mergeWord (L ++ [A + 1, 1]) f 1) L
          (.interchangeInv (.merge A 1) [] (.split 1 f)) (1 :: R) [])
      (squareISlideBack k L A f R *
        whisk k (mergeWord L A 1) [] (squareToN k (L ++ [A, 1]) 1 1 f R) *
        placed k [] L (.interchange (.merge A 1) (eraseZeros [1]) (.merge f 1)) R
          (splitWord (L ++ [A, 1]) 1 f)) := by
  have nat := squareToN_past_merge (k := k) (L := L) (R := R) hA hf
  have inv := (squareSlideBack_mul (k := k) (L := L) (R := R) hA hf).1
  have hu : Vertex.WeakFits n (.merge A 1) := hA
  have i₂ := ((pieceCell_interchange_mul (k := k) L (.merge A 1) [] (.split 1 f) (1 :: R) hu
    trivial).1).whisk (mergeWord (L ++ [A + 1, 1]) f 1) []
    (o := some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R))) (by simp [Vertex.input]) rfl rfl
  have mP := whisk_mem (o := some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R)))
    (mergeWord (L ++ [A + 1, 1]) f 1) []
    (pieceCell_interchange_mem (k := k) (n := n) L (.merge A 1) [] (.split 1 f) (1 :: R) hu
      trivial).2 (by simp [Vertex.input]) rfl rfl
  have mσ := whisk_mem (o := some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R))) []
    (mergeWord L A 1) (squareToN_mem (k := k) (n := n) (L ++ [A + 1]) 1 1 f R (by omega))
    ((wordAct_mergeWord' L A 1 ((1 + f) :: 1 :: R) (by simp) hA).trans (by simp)) rfl rfl
  have w₁ : wordAct (webAct n) (mergeWord (L ++ [A, 1]) (1 + f) 1)
      (some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R))) =
      some (eraseZeros (L ++ [A, 1, 1 + (1 + f)] ++ R)) := by
    rw [wordAct_mergeWord' (L ++ [A, 1]) (1 + f) 1 R (by simp) (by omega)]
    simp [add_comm, add_left_comm]
  have hp : Vertex.WeakFits n (.merge (1 + f) 1) := show 1 + f + 1 ≤ n by omega
  have b₁ := whisk_mem (o := some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R)))
    (splitWord (L ++ [A + 1]) 1 (1 + f)) []
    (pieceCell_interchange_mem (k := k) (n := n) L (.merge A 1) [] (.merge (1 + f) 1) R hu hp).2
    (by simp [Vertex.input]) rfl rfl
  have b₂ := whisk_mem (o := some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R))) []
    (mergeWord (L ++ [A, 1]) (1 + f) 1)
    (pieceCell_interchange_mem (k := k) (n := n) L (.merge A 1) [] (.split 1 (1 + f)) R hu
      trivial).2 (w₁.trans (by simp [Vertex.input])) rfl rfl
  have w₂ : wordAct (webAct n) (splitWord (L ++ [A, 1]) 1 f)
      (some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R))) =
      some (eraseZeros (L ++ [A, 1, 1, f, 1] ++ R)) := by
    rw [wordAct_splitWord' (L ++ [A, 1]) 1 f (1 :: R) (by simp)]
    simp
  have mT := whisk_mem (o := some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R))) []
    (splitWord (L ++ [A, 1]) 1 f)
    (pieceCell_interchange_mem (k := k) (n := n) L (.merge A 1) [1] (.merge f 1) R hu
      (show f + 1 ≤ n by omega)).1 (w₂.trans (by simp [Vertex.input])) rfl rfl
  have mN := whisk_mem (o := some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R)))
    (mergeWord L A 1) [] (squareToN_mem (k := k) (n := n) (L ++ [A, 1]) 1 1 f R (by omega))
    (by simp) rfl rfl
  simp only [map_mul, map_one, Vertex.word, Vertex.input, Vertex.output, eraseZeros_nil,
    squareI, squareN, squareISlide, squareISlideBack, squareNSlide, placed, List.append_assoc,
    List.cons_append, List.nil_append, List.append_nil]
    at nat inv i₂ mP mσ b₁ b₂ mT mN ⊢
  have s₁ := (inv.mul_right mσ).symm.mul_right mP
  have s₂ := (FoamEq.mul_left (mul_mem_cells b₁ b₂) nat.symm).mul_right mP
  have s₃ := FoamEq.mul_left (mul_mem_cells (mul_mem_cells (mul_mem_cells b₁ b₂) mN) mT) i₂
  simp only [mul_assoc, one_mul, mul_one] at s₁ s₂ s₃ ⊢
  exact s₁.trans (s₂.trans s₃)

/-- The exchange of a merge with the upper split, followed by the square back. -/
theorem squareToI_merge_lower (hA : A + 1 ≤ n) (hf : f + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R)))
      (mergeWord (L ++ [A + 1, 1]) f 1 ++ mergeWord L A 1 ++ splitWord (L ++ [A, 1]) 1 f)
      (squareI (L ++ [A + 1]) 1 1 f ++ mergeWord L A 1)
      (placed k (mergeWord (L ++ [A + 1, 1]) f 1) L
          (.interchange (.merge A 1) [] (.split 1 f)) (1 :: R) [] *
        whisk k [] (mergeWord L A 1) (squareToI k (L ++ [A + 1]) 1 1 f R))
      (placed k [] L (.interchangeInv (.merge A 1) (eraseZeros [1]) (.merge f 1)) R
          (splitWord (L ++ [A, 1]) 1 f) *
        whisk k (mergeWord L A 1) [] (squareToI k (L ++ [A, 1]) 1 1 f R) *
        squareISlide k L A f R) := by
  have nat := squareToI_past_merge (k := k) (L := L) (R := R) hA hf
  have hu : Vertex.WeakFits n (.merge A 1) := hA
  have w₂ : wordAct (webAct n) (splitWord (L ++ [A, 1]) 1 f)
      (some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R))) =
      some (eraseZeros (L ++ [A, 1, 1, f, 1] ++ R)) := by
    rw [wordAct_splitWord' (L ++ [A, 1]) 1 f (1 :: R) (by simp)]
    simp
  have i₁ := ((pieceCell_interchange_mul (k := k) L (.merge A 1) [1] (.merge f 1) R hu
    (show f + 1 ≤ n by omega)).2).whisk [] (splitWord (L ++ [A, 1]) 1 f)
    (o := some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R)))
    (w₂.trans (by simp [Vertex.input])) rfl rfl
  have mP := whisk_mem (o := some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R)))
    (mergeWord (L ++ [A + 1, 1]) f 1) []
    (pieceCell_interchange_mem (k := k) (n := n) L (.merge A 1) [] (.split 1 f) (1 :: R) hu
      trivial).1 (by simp [Vertex.input]) rfl rfl
  have mσ := whisk_mem (o := some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R))) []
    (mergeWord L A 1) (squareToI_mem (k := k) (n := n) (L ++ [A + 1]) 1 1 f R (by omega))
    ((wordAct_mergeWord' L A 1 ((1 + f) :: 1 :: R) (by simp) hA).trans (by simp)) rfl rfl
  have mT := whisk_mem (o := some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R))) []
    (splitWord (L ++ [A, 1]) 1 f)
    (pieceCell_interchange_mem (k := k) (n := n) L (.merge A 1) [1] (.merge f 1) R hu
      (show f + 1 ≤ n by omega)).2 (w₂.trans (by simp [Vertex.input])) rfl rfl
  simp only [map_mul, map_one, Vertex.word, Vertex.input, Vertex.output, eraseZeros_nil,
    squareI, squareN, squareISlide, squareNSlide, placed, List.append_assoc,
    List.cons_append, List.nil_append, List.append_nil] at nat i₁ mP mσ mT ⊢
  have s₁ := (i₁.mul_right (mul_mem_cells mP mσ)).symm
  have s₂ := FoamEq.mul_left mT nat.symm
  simp only [mul_assoc, one_mul] at s₁ s₂ ⊢
  exact s₁.trans s₂

/-- The labels below the exchanged merges. -/
theorem wordAct_lowerMerges (hA : A + 1 ≤ n) :
    wordAct (webAct n) (splitWord (L ++ [A + 1]) 1 f ++ mergeWord L A 1)
        (some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R))) =
      some (eraseZeros (L ++ [A + 1, 1, f, 1] ++ R)) := by
  rw [wordAct_append, wordAct_mergeWord' L A 1 ((1 + f) :: 1 :: R) (by simp) hA,
    wordAct_splitWord' (L ++ [A + 1]) 1 f (1 :: R) (by simp)]
  simp

/-- The upper half is the normal upper half followed by the slide of two merges. -/
theorem squareLift_eq (hA : A + 2 ≤ n) (hf : f + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R)))
      (mergeWord L (A + 1) 1 ++ squareI (L ++ [A + 1]) 1 1 f ++ mergeWord L A 1)
      (mergeWord (L ++ [A + 2]) f 1 ++ mergeRight L A 1 1 ++ splitWord (L ++ [A, 1]) 1 f)
      (squareLift k L A f R)
      (whisk k (mergeWord L (A + 1) 1) [] (squareISlideBack k L A f R) *
        whisk k [] (squareI (L ++ [A, 1]) 1 1 f) (mergeCoassoc k L A 1 1 ((1 + f) :: R)) *
        whisk k (mergeRight L A 1 1) [] (squareToN k (L ++ [A, 1]) 1 1 f R) *
        whisk k [] (splitWord (L ++ [A, 1]) 1 f) (rightMergesSlide k L A f R)) := by
  have hu : Vertex.WeakFits n (.merge A 1) := show A + 1 ≤ n by omega
  have hu' : Vertex.WeakFits n (.merge (A + 1) 1) := show A + 1 + 1 ≤ n by omega
  have hq : Vertex.WeakFits n (.merge f 1) := show f + 1 ≤ n by omega
  have mI := (pieceCell_interchange_mem (k := k) (n := n) L (.merge A 1) [] (.split 1 f) (1 :: R) hu
    trivial).2
  have mX := (pieceCell_interchange_mem (k := k) (n := n) L (.merge (A + 1) 1) [] (.merge f 1) R hu'
    hq).1
  simp only [Vertex.word, Vertex.input, Vertex.output, eraseZeros_nil, List.append_assoc,
    List.cons_append, List.nil_append, List.append_nil] at mI mX
  have hx := FoamEq.exchange (o := some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R)))
    (p := pieceCell k L (.interchange (.merge (A + 1) 1) [] (.merge f 1)) R)
    (o' := some (eraseZeros (L ++ [A + 1, 1, f, 1] ++ R)))
    (m := pieceCell k L (.interchangeInv (.merge A 1) [] (.split 1 f)) (1 :: R))
    (x := splitWord (L ++ [A + 1]) 1 f ++ mergeWord L A 1)
    (y := mergeWord L A 1 ++ splitWord (L ++ [A, 1]) 1 f)
    (by simpa [List.append_assoc] using mI) (wordAct_lowerMerges (by omega))
    (by simpa [List.append_assoc] using mX)
  have hsq := (squareToN_merge_lift (k := k) (L := L) (R := R) (show A + 1 ≤ n by omega) hf).whisk
    (mergeWord L (A + 1) 1) [] (o := some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R))) rfl rfl rfl
  have w₂ : wordAct (webAct n) (splitWord (L ++ [A, 1]) 1 f)
      (some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R))) =
      some (eraseZeros (L ++ [A, 1, 1, f, 1] ++ R)) := by
    rw [wordAct_splitWord' (L ++ [A, 1]) 1 f (1 :: R) (by simp)]
    simp
  have hseam := ((mergeSeam_past_merge (k := k) (L := L) (R := R) hA
    (show f + 1 ≤ n by omega)).1).whisk [] (splitWord (L ++ [A, 1]) 1 f)
    (o := some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R))) w₂ rfl rfl
  have wI : wordAct (webAct n) (squareI (L ++ [A, 1]) 1 1 f)
      (some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R))) =
      some (eraseZeros (L ++ [A, 1, 1] ++ (1 + f) :: R)) := by
    rw [squareI, wordAct_append,
      wordAct_mergeWord' (L ++ [A, 1]) (1 + f) 1 R (by simp) (by omega),
      wordAct_splitWord' (L ++ [A, 1]) 1 (1 + f) R (by simp [add_comm, add_left_comm])]
    simp
  have hN := squareToN_mem (k := k) (n := n) (L ++ [A, 1]) 1 1 f R (by omega)
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hN
  have hex := FoamEq.exchange (o := some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R)))
    (by simpa [List.append_assoc] using hN) wI
    (mergeCoassoc_mem (k := k) (n := n) L A 1 1 ((1 + f) :: R) (by omega))
  have hB := whisk_mem (o := some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R)))
    (mergeWord L (A + 1) 1) [] (mul_mem_cells (k := k)
      (whisk_mem (o := some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R)))
        (splitWord (L ++ [A + 1]) 1 (1 + f)) []
        (pieceCell_interchange_mem (k := k) (n := n) L (.merge A 1) [] (.merge (1 + f) 1) R hu
          (show 1 + f + 1 ≤ n by omega)).2 (by simp [Vertex.input]) rfl rfl)
      (whisk_mem (o := some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R))) []
        (mergeWord (L ++ [A, 1]) (1 + f) 1)
        (pieceCell_interchange_mem (k := k) (n := n) L (.merge A 1) [] (.split 1 (1 + f)) R hu
          trivial).2
        (by
          rw [wordAct_mergeWord' (L ++ [A, 1]) (1 + f) 1 R (by simp) (by omega)]
          simp [Vertex.input, add_comm, add_left_comm])
        (by simp [Vertex.word, Vertex.input, Vertex.output]) rfl)) rfl rfl rfl
  have hS := whisk_mem (o := some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R))) []
    (splitWord (L ++ [A, 1]) 1 f) (mul_mem_cells (k := k)
      (whisk_mem (o := some (eraseZeros (L ++ [A, 1, 1, f, 1] ++ R))) (mergeWord L A 2) []
        (pieceCell_interchange_mem (k := k) (n := n) (L ++ [A]) (.merge 1 1) [] (.merge f 1) R
          (show 1 + 1 ≤ n by omega) hq).1 (by simp [Vertex.input]) rfl rfl)
      (whisk_mem (o := some (eraseZeros (L ++ [A, 1, 1, f, 1] ++ R))) []
        (mergeWord (L ++ [A]) 1 1)
        (pieceCell_interchange_mem (k := k) (n := n) L (.merge A 2) [] (.merge f 1) R hA hq).1
        (by
          rw [wordAct_mergeWord' (L ++ [A]) 1 1 (f :: 1 :: R) (by simp) (by omega)]
          simp [Vertex.input])
        (by simp [Vertex.word, Vertex.input, Vertex.output]) rfl)) w₂ rfl rfl
  have mL := whisk_mem (o := some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R)))
    (mergeLeft L A 1 1) [] hN (by simp) rfl rfl
  have mTail := whisk_mem (o := some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R)))
    (mergeWord (L ++ [A + 2]) f 1) []
    (whisk_mem (o := some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R)))
      [] (splitWord (L ++ [A, 1]) 1 f) (mergeCoassoc_mem (k := k) (n := n) L A 1 1 (f :: 1 :: R)
        (by omega)) (w₂.trans (by simp)) rfl rfl) rfl rfl rfl
  have mHead := whisk_mem (o := some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R)))
    (mergeWord L (A + 1) 1) (mergeWord L A 1)
    (squareToN_mem (k := k) (n := n) (L ++ [A + 1]) 1 1 f R (by omega))
    ((wordAct_mergeWord' L A 1 ((1 + f) :: 1 :: R) (by simp) (by omega)).trans (by simp)) rfl rfl
  have mBI := whisk_mem (o := some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R))) []
    (mergeWord L A 1 ++ splitWord (L ++ [A, 1]) 1 f) mX
    ((by
      rw [wordAct_append, wordAct_splitWord' (L ++ [A, 1]) 1 f (1 :: R) (by simp),
        wordAct_mergeWord' L A 1 (1 :: f :: 1 :: R) (by simp) (by omega)]
      simp) : wordAct (webAct n) (mergeWord L A 1 ++ splitWord (L ++ [A, 1]) 1 f)
      (some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R))) = _) rfl rfl
  simp only [map_mul, Vertex.word, Vertex.input, Vertex.output, squareI, squareN, squareLift,
    eeLift, squareISlideBack, rightMergesSlide, mergesSlide, placed, mergeLeft, mergeRight,
    whisk_whisk, List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
    eraseZeros_nil, Nat.reduceAdd, add_comm 1 f]
    at hx hsq hseam hex hB hS mL mTail mHead mBI ⊢
  have s₁ := (FoamEq.mul_left mHead hx).mul_right mTail
  have s₂ := hsq.mul_right (mul_mem_cells mBI mTail)
  have s₃ := FoamEq.mul_left (mul_mem_cells hB mL) hseam.symm
  have s₄ := (FoamEq.mul_left hB hex.symm).mul_right hS
  simp only [mul_assoc] at s₁ s₂ s₃ s₄ ⊢
  exact s₁.trans (s₂.trans (s₃.trans s₄))

/-- A seam crossing of merges below the slide back of two merges. -/
theorem mergeAssoc_slideBack (hA : A + 2 ≤ n) (hf : f + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, 1, 1, f, 1] ++ R)))
      (mergeWord (L ++ [A + 2]) f 1 ++ mergeRight L A 1 1)
      (mergeLeft L A 1 1 ++ mergeWord (L ++ [A, 1, 1]) f 1)
      (whisk k (mergeWord (L ++ [A + 2]) f 1) [] (mergeAssoc k L A 1 1 (f :: 1 :: R)) *
        mergesSlideBack k L A f R)
      (rightMergesSlideBack k L A f R *
        whisk k [] (mergeWord (L ++ [A, 1, 1]) f 1) (mergeAssoc k L A 1 1 ((f + 1) :: R))) := by
  have nat := (mergeSeam_past_merge (k := k) (L := L) (R := R) hA hf).2
  obtain ⟨iM, -, iR⟩ := mergesSlide_inverse (k := k) (L := L) (R := R) hA hf
  have hq : Vertex.WeakFits n (.merge f 1) := hf
  have w₁ : wordAct (webAct n) (mergeWord L A 1)
      (some (eraseZeros (L ++ [A, 1, 1, f, 1] ++ R))) =
      some (eraseZeros (L ++ [A + 1, 1, f, 1] ++ R)) := by
    rw [wordAct_mergeWord' L A 1 (1 :: f :: 1 :: R) (by simp) (by omega)]
    simp
  have w₂ : wordAct (webAct n) (mergeWord (L ++ [A]) 1 1)
      (some (eraseZeros (L ++ [A, 1, 1, f, 1] ++ R))) =
      some (eraseZeros (L ++ [A, 2, f, 1] ++ R)) := by
    rw [wordAct_mergeWord' (L ++ [A]) 1 1 (f :: 1 :: R) (by simp) (by omega)]
    simp
  have hR := mul_mem_cells (k := k)
    (whisk_mem (o := some (eraseZeros (L ++ [A, 1, 1, f, 1] ++ R))) [] (mergeWord (L ++ [A]) 1 1)
      (pieceCell_interchange_mem (k := k) (n := n) L (.merge A 2) [] (.merge f 1) R hA hq).2
      (w₂.trans (by simp [Vertex.input])) rfl rfl)
    (whisk_mem (o := some (eraseZeros (L ++ [A, 1, 1, f, 1] ++ R))) (mergeWord L A 2) []
      (pieceCell_interchange_mem (k := k) (n := n) (L ++ [A]) (.merge 1 1) [] (.merge f 1) R
        (show 1 + 1 ≤ n by omega) hq).2 (by simp [Vertex.input])
      (by simp [Vertex.word, Vertex.input, Vertex.output]) rfl)
  have hM := mul_mem_cells (k := k)
    (whisk_mem (o := some (eraseZeros (L ++ [A, 1, 1, f, 1] ++ R))) [] (mergeWord L A 1)
      (pieceCell_interchange_mem (k := k) (n := n) L (.merge (A + 1) 1) [] (.merge f 1) R
        (show A + 1 + 1 ≤ n by omega) hq).2 (w₁.trans (by simp [Vertex.input])) rfl rfl)
    (whisk_mem (o := some (eraseZeros (L ++ [A, 1, 1, f, 1] ++ R))) (mergeWord L (A + 1) 1) []
      (pieceCell_interchange_mem (k := k) (n := n) L (.merge A 1) [1] (.merge f 1) R
        (show A + 1 ≤ n by omega) hq).2 (by simp [Vertex.input])
      (by simp [Vertex.word, Vertex.input, Vertex.output]) rfl)
  have mA := whisk_mem (o := some (eraseZeros (L ++ [A, 1, 1, f, 1] ++ R)))
    (mergeWord (L ++ [A + 2]) f 1) []
    (mergeAssoc_mem (k := k) (n := n) L A 1 1 (f :: 1 :: R) (by omega)) (by simp) rfl rfl
  have mA' := whisk_mem (o := some (eraseZeros (L ++ [A, 1, 1, f, 1] ++ R))) []
    (mergeWord (L ++ [A, 1, 1]) f 1)
    (mergeAssoc_mem (k := k) (n := n) L A 1 1 ((f + 1) :: R) (by omega))
    (by rw [wordAct_mergeWord' (L ++ [A, 1, 1]) f 1 R (by simp) hf]; simp) rfl rfl
  simp only [Vertex.word, Vertex.input, Vertex.output, mergesSlide, mergesSlideBack,
    rightMergesSlide, rightMergesSlideBack, placed, mergeLeft, mergeRight, List.append_assoc,
    List.cons_append, List.nil_append, List.append_nil, eraseZeros_nil, Nat.reduceAdd]
    at nat iM iR hR hM mA mA' ⊢
  have s₁ := (iR.mul_right (mul_mem_cells mA hM)).symm
  have s₂ := (FoamEq.mul_left hR nat.symm).mul_right hM
  have s₃ := FoamEq.mul_left (mul_mem_cells hR mA') iM
  simp only [mul_assoc, one_mul, mul_one] at s₁ s₂ s₃ ⊢
  exact s₁.trans (s₂.trans s₃)

/-- The lower half is the slide back of two merges followed by the normal lower half. -/
theorem squareLower_eq (hA : A + 2 ≤ n) (hf : f + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R)))
      (mergeWord (L ++ [A + 2]) f 1 ++ mergeRight L A 1 1 ++ splitWord (L ++ [A, 1]) 1 f)
      (mergeWord L (A + 1) 1 ++ squareI (L ++ [A + 1]) 1 1 f ++ mergeWord L A 1)
      (squareLower k L A f R)
      (whisk k [] (splitWord (L ++ [A, 1]) 1 f) (rightMergesSlideBack k L A f R) *
        whisk k (mergeRight L A 1 1) [] (squareToI k (L ++ [A, 1]) 1 1 f R) *
        whisk k [] (squareI (L ++ [A, 1]) 1 1 f) (mergeAssoc k L A 1 1 ((1 + f) :: R)) *
        whisk k (mergeWord L (A + 1) 1) [] (squareISlide k L A f R)) := by
  have hu : Vertex.WeakFits n (.merge A 1) := show A + 1 ≤ n by omega
  have hu' : Vertex.WeakFits n (.merge (A + 1) 1) := show A + 1 + 1 ≤ n by omega
  have hq : Vertex.WeakFits n (.merge f 1) := show f + 1 ≤ n by omega
  have mI := (pieceCell_interchange_mem (k := k) (n := n) L (.merge A 1) [] (.split 1 f) (1 :: R) hu
    trivial).1
  have mX := (pieceCell_interchange_mem (k := k) (n := n) L (.merge (A + 1) 1) [] (.merge f 1) R hu'
    hq).2
  simp only [Vertex.word, Vertex.input, Vertex.output, eraseZeros_nil, List.append_assoc,
    List.cons_append, List.nil_append, List.append_nil] at mI mX
  have w₂ : wordAct (webAct n) (splitWord (L ++ [A, 1]) 1 f)
      (some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R))) =
      some (eraseZeros (L ++ [A, 1, 1, f, 1] ++ R)) := by
    rw [wordAct_splitWord' (L ++ [A, 1]) 1 f (1 :: R) (by simp)]
    simp
  have w₃ : wordAct (webAct n) (mergeWord L A 1 ++ splitWord (L ++ [A, 1]) 1 f)
      (some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R))) =
      some (eraseZeros (L ++ [A + 1, 1, f, 1] ++ R)) := by
    rw [wordAct_append, w₂, wordAct_mergeWord' L A 1 (1 :: f :: 1 :: R) (by simp) (by omega)]
    simp
  have hx := FoamEq.exchange (o := some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R)))
    (p := pieceCell k L (.interchangeInv (.merge (A + 1) 1) [] (.merge f 1)) R)
    (o' := some (eraseZeros (L ++ [A + 1, 1, f, 1] ++ R)))
    (m := pieceCell k L (.interchange (.merge A 1) [] (.split 1 f)) (1 :: R))
    (x := mergeWord L A 1 ++ splitWord (L ++ [A, 1]) 1 f)
    (y := splitWord (L ++ [A + 1]) 1 f ++ mergeWord L A 1)
    (by simpa [List.append_assoc] using mI) w₃ (by simpa [List.append_assoc] using mX)
  have hsq := (squareToI_merge_lower (k := k) (L := L) (R := R) (show A + 1 ≤ n by omega) hf).whisk
    (mergeWord L (A + 1) 1) [] (o := some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R))) rfl rfl rfl
  have hseam := (mergeAssoc_slideBack (k := k) (L := L) (R := R) hA
    (show f + 1 ≤ n by omega)).whisk [] (splitWord (L ++ [A, 1]) 1 f)
    (o := some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R))) w₂ rfl rfl
  have wN : wordAct (webAct n) (squareN (L ++ [A, 1]) 1 1 f)
      (some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R))) =
      some (eraseZeros (L ++ [A, 1, 1] ++ (1 + f) :: R)) := by
    rw [squareN, wordAct_append, w₂,
      wordAct_mergeWord' (L ++ [A, 1] ++ [1]) f 1 R (by simp) (by omega)]
    simp [add_comm 1 f]
  have hI := squareToI_mem (k := k) (n := n) (L ++ [A, 1]) 1 1 f R (by omega)
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hI
  have hex := FoamEq.exchange (o := some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R)))
    (by simpa [List.append_assoc] using hI) wN
    (mergeAssoc_mem (k := k) (n := n) L A 1 1 ((1 + f) :: R) (by omega))
  have hS := whisk_mem (o := some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R))) []
    (splitWord (L ++ [A, 1]) 1 f) (mul_mem_cells (k := k)
      (whisk_mem (o := some (eraseZeros (L ++ [A, 1, 1, f, 1] ++ R))) []
        (mergeWord (L ++ [A]) 1 1)
        (pieceCell_interchange_mem (k := k) (n := n) L (.merge A 2) [] (.merge f 1) R hA hq).2
        (by
          rw [wordAct_mergeWord' (L ++ [A]) 1 1 (f :: 1 :: R) (by simp) (by omega)]
          simp [Vertex.input]) rfl rfl)
      (whisk_mem (o := some (eraseZeros (L ++ [A, 1, 1, f, 1] ++ R))) (mergeWord L A 2) []
        (pieceCell_interchange_mem (k := k) (n := n) (L ++ [A]) (.merge 1 1) [] (.merge f 1) R
          (show 1 + 1 ≤ n by omega) hq).2 (by simp [Vertex.input])
        (by simp [Vertex.word, Vertex.input, Vertex.output]) rfl)) w₂ rfl rfl
  have hB := whisk_mem (o := some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R)))
    (mergeWord L (A + 1) 1) [] (mul_mem_cells (k := k)
      (whisk_mem (o := some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R))) []
        (mergeWord (L ++ [A, 1]) (1 + f) 1)
        (pieceCell_interchange_mem (k := k) (n := n) L (.merge A 1) [] (.split 1 (1 + f)) R hu
          trivial).1
        (by
          rw [wordAct_mergeWord' (L ++ [A, 1]) (1 + f) 1 R (by simp) (by omega)]
          simp [Vertex.input, add_comm, add_left_comm]) rfl rfl)
      (whisk_mem (o := some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R)))
        (splitWord (L ++ [A + 1]) 1 (1 + f)) []
        (pieceCell_interchange_mem (k := k) (n := n) L (.merge A 1) [] (.merge (1 + f) 1) R hu
          (show 1 + f + 1 ≤ n by omega)).1 (by simp [Vertex.input])
        (by simp [Vertex.word, Vertex.input, Vertex.output]) rfl)) rfl rfl rfl
  have mL := whisk_mem (o := some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R)))
    (mergeLeft L A 1 1) [] hI (by simp) rfl rfl
  have mTop := whisk_mem (o := some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R)))
    (mergeWord (L ++ [A + 2]) f 1) (splitWord (L ++ [A, 1]) 1 f)
    (mergeAssoc_mem (k := k) (n := n) L A 1 1 (f :: 1 :: R) (by omega))
    (w₂.trans (by simp)) rfl rfl
  have mBI := whisk_mem (o := some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R))) []
    (mergeWord L A 1 ++ splitWord (L ++ [A, 1]) 1 f) mX (w₃.trans (by simp)) rfl rfl
  have mLast := whisk_mem (o := some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R)))
    (mergeWord L (A + 1) 1) (mergeWord L A 1)
    (squareToI_mem (k := k) (n := n) (L ++ [A + 1]) 1 1 f R (by omega))
    ((wordAct_mergeWord' L A 1 ((1 + f) :: 1 :: R) (by simp) (by omega)).trans (by simp)) rfl rfl
  simp only [map_mul, Vertex.word, Vertex.input, Vertex.output, squareI, squareN, squareLower,
    eeLower, squareISlide, rightMergesSlideBack, mergesSlideBack, placed, mergeLeft, mergeRight,
    whisk_whisk, List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
    eraseZeros_nil, Nat.reduceAdd, add_comm 1 f]
    at hx hsq hseam hex hS hB mL mTop mBI mLast ⊢
  have s₁ := (FoamEq.mul_left mTop hx.symm).mul_right mLast
  have s₂ := FoamEq.mul_left (mul_mem_cells mTop mBI) hsq
  have s₃ := hseam.mul_right (mul_mem_cells mL hB)
  have s₄ := (FoamEq.mul_left hS hex).mul_right hB
  simp only [mul_assoc] at s₁ s₂ s₃ s₄ ⊢
  exact s₁.trans (s₂.trans (s₃.trans s₄))

/-- The upper half of the term is a foam. -/
theorem squareLift_mem (hA : A + 2 ≤ n) (hf : f + 2 ≤ n) :
    squareLift k L A f R ∈ foamCells k n (some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R)))
        (mergeWord L (A + 1) 1 ++ squareI (L ++ [A + 1]) 1 1 f ++ mergeWord L A 1)
        (mergeWord (L ++ [A + 2]) f 1 ++ mergeRight L A 1 1 ++ splitWord (L ++ [A, 1]) 1 f) ∧
      squareLower k L A f R ∈ foamCells k n (some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R)))
        (mergeWord (L ++ [A + 2]) f 1 ++ mergeRight L A 1 1 ++ splitWord (L ++ [A, 1]) 1 f)
        (mergeWord L (A + 1) 1 ++ squareI (L ++ [A + 1]) 1 1 f ++ mergeWord L A 1) := by
  have wm : wordAct (webAct n) (mergeWord L A 1)
      (some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R))) =
      some (eraseZeros ((L ++ [A + 1]) ++ [1 + f, 1] ++ R)) := by
    rw [wordAct_mergeWord' L A 1 ((1 + f) :: 1 :: R) (by simp) (by omega)]
    simp
  have hX := pieceCell_interchange_mem (k := k) (n := n) L (.merge (A + 1) 1) [] (.merge f 1) R
    (show A + 1 + 1 ≤ n by omega) (show f + 1 ≤ n by omega)
  have hL := eeLift_mem (k := k) (n := n) (L := L) (f := f) (R := 1 :: R) hA
  have ho : wordAct (webAct n) ([] : List WebStep)
      (some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R))) =
      some (eraseZeros (L ++ [A, 1, f + 1] ++ 1 :: R)) := by simp [add_comm 1 f]
  constructor
  · refine mul_mem_cells (y := mergeWord (L ++ [A + 2]) f 1 ++ eRung L (A + 1) f 1 ++
      mergeWord L A 1) (mul_mem_cells (y := mergeWord L (A + 1) 1 ++
        squareN (L ++ [A + 1]) 1 1 f ++ mergeWord L A 1) ?_ ?_) ?_
    · exact whisk_mem _ _ (squareToN_mem (L ++ [A + 1]) 1 1 f R (by omega)) wm rfl rfl
    · exact placed_mem _ _ hX.1 ((wordAct_lowerMerges (by omega)).trans (by simp [Vertex.input]))
        (by simp [Vertex.word, Vertex.input, squareN])
        (by simp [Vertex.word, Vertex.output, eRung])
    · exact whisk_mem _ _ hL.1 ho (by simp) (by simp)
  · refine mul_mem_cells (y := mergeWord L (A + 1) 1 ++
      squareN (L ++ [A + 1]) 1 1 f ++ mergeWord L A 1) (mul_mem_cells
        (y := mergeWord (L ++ [A + 2]) f 1 ++ eRung L (A + 1) f 1 ++ mergeWord L A 1) ?_ ?_) ?_
    · exact whisk_mem _ _ hL.2 ho (by simp) (by simp)
    · exact placed_mem _ _ hX.2 ((wordAct_lowerMerges (by omega)).trans (by simp [Vertex.input]))
        (by simp [Vertex.word, Vertex.output, eRung])
        (by simp [Vertex.word, Vertex.input, squareN])
    · exact whisk_mem _ _ (squareToI_mem (L ++ [A + 1]) 1 1 f R (by omega)) wm rfl rfl

end FoamCat
