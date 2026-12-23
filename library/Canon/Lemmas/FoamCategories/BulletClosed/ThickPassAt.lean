/-
A merge of strands of label one passes a strand merging to its right.
-/
import Canon.Lemmas.FoamCategories.Bending.ThickCrossingSteps
import Canon.Lemmas.FoamCategories.Bending.ThickRung
import Canon.Lemmas.FoamCategories.BulletClosed.SquarePasses

/-!
# A thick rung past a merge, any label on the left upright

A ladder of thin rungs from `r + f` onto `A` stands next to a strand of label `1` that merges
into the right upright.

* `FoamCat.thickDownAt`, `FoamCat.crossDownPassAt`: the strand passes the thick rung, or the thin
  rungs one by one.
* `FoamCat.thickMerge_mul_thickDownAt`: merging the ladder first or last is the same.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

/-- A strand of label `1` merging to the right of the rung `r` passes below it. -/
noncomputable def thickDownAt (k : Type u) [CommRing k] (L : List ℕ) (A r f : ℕ) (R : List ℕ) :
    FoamCell k :=
  whisk k [] (splitWord (L ++ [A]) r f) (swapUp k L (.merge A r) [] (.merge f 1) R) *
    whisk k (mergeWord L A r) [] (squareToI k (L ++ [A]) 1 r f R)

/-- The thick crossing is a foam. -/
theorem thickDownAt_mem (L : List ℕ) (A r f : ℕ) (R : List ℕ) (hA : A + r ≤ n)
    (hf : r + f + 1 ≤ n) :
    thickDownAt k L A r f R ∈ foamCells k n (some (eraseZeros (L ++ [A, r + f, 1] ++ R)))
      (mergeWord (L ++ [A + r]) f 1 ++ eRung L A f r)
      (eRung L A (1 + f) r ++ mergeWord (L ++ [A]) (r + f) 1) := by
  refine mul_mem_cells (y := mergeWord L A r ++ squareN (L ++ [A]) 1 r f)
    (whisk_mem _ _ (swapUp_mem L (.merge A r) [] (.merge f 1) R (by simpa [Vertex.input] using hA)
      (by simp [Vertex.input]; omega)) ?_ (by simp [eRung, Vertex.output])
      (by simp [squareN, Vertex.input])) ?_
  · rw [wordAct_splitWord' (L ++ [A]) r f (1 :: R) (by simp)]
    simp [Vertex.input]
  · exact whisk_mem _ _ (squareToI_mem (L ++ [A]) 1 r f R (by omega)) (by simp) (by simp)
      (by simp [squareI, eRung])

/-- A crossing with an empty third upright is the thick crossing of one rung. -/
theorem crossDownFoam_right_zero (L : List ℕ) (a b : ℕ) (R : List ℕ) :
    crossDownFoam k L a b 0 R = thickDownAt k L a 1 b R := by
  have u₁ : ∀ A M u C, pieceCell k A (.interchangeInv u M (.split 1 0)) C = 1 := fun A M u C =>
    pieceCell_eq_one A C (by simp [FoamPiece.labels, Vertex.labels])
  have e : ∀ A π, pieceCell k A π (0 :: R) = pieceCell k A π R := fun A π =>
    pieceCell_congr π rfl (by simp [eraseZeros])
  have e' : ∀ A a π, pieceCell k A π (a :: 0 :: R) = pieceCell k A π (a :: R) := fun A a π =>
    pieceCell_congr π rfl (by by_cases ha : a = 0 <;> simp [eraseZeros, ha])
  simp only [crossDownFoam, thickDownAt, placed, swapUp, squareToI, mergeAssoc, mergeLeft,
    mergeRight, squareI, squareN, u₁, e, e', map_one, one_mul, mul_one, eraseZeros_nil,
    splitWord_eq_nil _ _ _ (Or.inr rfl), List.nil_append]

/-- Merging two rungs and passing is passing both and merging. -/
theorem rungsMerge_mul_thickDownAt (L : List ℕ) (A r f : ℕ) (R : List ℕ) (hA : A + r + 1 ≤ n)
    (hf : r + f + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, r + 1 + f, 1] ++ R)))
      (mergeWord (L ++ [A + r + 1]) f 1 ++ (eRung L (A + r) f 1 ++ eRung L A (1 + f) r))
      (eRung L A (1 + f) (r + 1) ++ mergeWord (L ++ [A]) (r + 1 + f) 1)
      (whisk k (mergeWord (L ++ [A + r + 1]) f 1) [] (rungsMerge k L A r 1 f (1 :: R)) *
        thickDownAt k L A (r + 1) f R)
      (whisk k [] (eRung L A (1 + f) r) (crossDownFoam k L (A + r) f 0 R) *
        whisk k (eRung L (A + r) (1 + f) 1) [] (thickDownAt k L A r (1 + f) R) *
        whisk k [] (mergeWord (L ++ [A]) (r + 1 + f) 1) (rungsMerge k L A r 1 (1 + f) R)) := by
  rw [crossDownFoam_right_zero]
  set o := some (eraseZeros (L ++ [A, r + 1 + f, 1] ++ R)) with ho
  set W₀ := mergeWord (L ++ [A + r + 1]) f 1 with hW₀
  set W₁ := mergeWord (L ++ [A + r, 1]) f 1 with hW₁
  set W₂ := mergeWord (L ++ [A, r, 1]) f 1 with hW₂
  set W₃ := mergeWord (L ++ [A, r + 1]) f 1 with hW₃
  set P := mergeWord L (A + r) 1 with hP
  set Q := mergeWord L A r with hQ
  set MA := mergeWord L A (r + 1) with hMA
  set Mr := mergeWord (L ++ [A]) r 1 with hMr
  set S := splitWord (L ++ [A]) r (1 + f) with hS
  set S' := splitWord (L ++ [A]) r (1 + (1 + f)) with hS'
  set B := mergeWord (L ++ [A]) (r + 1 + f) 1 with hB
  have hu : (Vertex.merge A r).input.sum ≤ n := by simp [Vertex.input]; omega
  have hP' : (Vertex.merge (A + r) 1).input.sum ≤ n := by simp [Vertex.input]; omega
  have hMA' : (Vertex.merge A (r + 1)).input.sum ≤ n := by simp [Vertex.input]; omega
  have hw : (Vertex.merge f 1).input.sum ≤ n := by simp [Vertex.input]; omega
  have hV : (Vertex.merge (1 + f) 1).input.sum ≤ n := by simp [Vertex.input]; omega
  have hs : (Vertex.split 1 f).input.sum ≤ n := by simp [Vertex.input]; omega
  have hs' : (Vertex.split 1 (1 + f)).input.sum ≤ n := by simp [Vertex.input]; omega
  have wS : wordAct (webAct n) S o = some (eraseZeros (L ++ [A, r, 1 + f, 1] ++ R)) := by
    rw [hS, ho, wordAct_splitWord' (L ++ [A]) r (1 + f) (1 :: R) (by simp [add_assoc])]
    simp
  have wSR : wordAct (webAct n) (splitRight (L ++ [A]) r 1 f) o =
      some (eraseZeros (L ++ [A, r, 1, f, 1] ++ R)) := by
    simpa [ho] using wordAct_splitRight (n := n) (L ++ [A]) r 1 f (1 :: R)
  have wB : wordAct (webAct n) B o =
      some (eraseZeros (L ++ [A, r + 1 + (1 + f)] ++ R)) := by
    rw [hB, ho, wordAct_mergeWord' (L ++ [A]) (r + 1 + f) 1 R (by simp) (by omega)]
    simp [add_assoc, add_comm f 1]
  have wR : wordAct (webAct n) (splitRight (L ++ [A]) r 1 (1 + f) ++ B) o =
      some (eraseZeros (L ++ [A, r, 1, 1 + f] ++ R)) := by
    rw [wordAct_append, wB]
    simpa using wordAct_splitRight (n := n) (L ++ [A]) r 1 (1 + f) R
  have wW₂ : wordAct (webAct n) (W₂ ++ splitRight (L ++ [A]) r 1 f) o =
      some (eraseZeros (L ++ [A, r, 1, 1 + f] ++ R)) := by
    rw [wordAct_append, wSR, hW₂, wordAct_mergeWord' (L ++ [A, r, 1]) f 1 R (by simp) (by omega)]
    simp [add_comm f 1]
  -- the foams that occur
  have hm := rungsMerge_mem (k := k) (n := n) (L := L) (A := A) (r := r) (s := 1) (f := f)
    (R := 1 :: R) (by omega) (by omega)
  have hd := digonSeam_mem (k := k) (n := n) (L ++ [A]) r 1 f (1 :: R) (by omega)
  have hd' := digonSeam_mem (k := k) (n := n) (L ++ [A]) r 1 (1 + f) R (by omega)
  have hI := swapUp_mem (k := k) (n := n) L (.merge A r) [] (.split 1 f) (1 :: R) hu hs
  have hI' := swapUp_mem (k := k) (n := n) L (.merge A r) [] (.split 1 (1 + f)) R hu hs'
  have hAV := swapUp_mem (k := k) (n := n) L (.merge A r) [] (.merge (1 + f) 1) R hu hV
  have hPW := swapUp_mem (k := k) (n := n) L (.merge (A + r) 1) [] (.merge f 1) R hP' hw
  have hAW := swapUp_mem (k := k) (n := n) L (.merge A r) [1] (.merge f 1) R hu hw
  have hMW := swapUp_mem (k := k) (n := n) L (.merge A (r + 1)) [] (.merge f 1) R hMA' hw
  have hZ := mergeCoassoc_mem (k := k) (n := n) L A r 1 (f :: 1 :: R) (by omega)
  have hZ' := mergeCoassoc_mem (k := k) (n := n) L A r 1 ((f + 1) :: R) (by omega)
  have hq := squareToI_mem (k := k) (n := n) (L ++ [A, r]) 1 1 f R (by omega)
  have hQ' := squareToI_mem (k := k) (n := n) (L ++ [A]) 1 r (1 + f) R (by omega)
  have hq₀ := squareToI_mem (k := k) (n := n) (L ++ [A + r]) 1 1 f R (by omega)
  have hsq := squareToI_mem (k := k) (n := n) (L ++ [A]) 1 (r + 1) f R (by omega)
  -- the inner part passes the exchange of the upper merge
  have x₁ : FoamEq k n o (W₀ ++ MA ++ (Mr ++ splitRight (L ++ [A]) r 1 f))
      (MA ++ W₃ ++ splitWord (L ++ [A]) (r + 1) f)
      (whisk k [] (Mr ++ splitRight (L ++ [A]) r 1 f)
          (swapUp k L (.merge A (r + 1)) [] (.merge f 1) R) *
        whisk k (MA ++ W₃) [] (digonSeam k (L ++ [A]) r 1 f (1 :: R)))
      (whisk k (W₀ ++ MA) [] (digonSeam k (L ++ [A]) r 1 f (1 :: R)) *
        whisk k [] (splitWord (L ++ [A]) (r + 1) f)
          (swapUp k L (.merge A (r + 1)) [] (.merge f 1) R)) :=
    FoamEq.exchange (o' := some (eraseZeros (L ++ [A, r + 1, f, 1] ++ R)))
      (by simpa [ho, hMr] using hd)
      (by
        rw [wordAct_append, wSR, hMr, wordAct_mergeWord' (L ++ [A]) r 1 (f :: 1 :: R) (by simp)
          (by omega)]
        simp)
      (by simpa [hW₀, hW₃, hMA, Vertex.input, Vertex.output, add_assoc] using hMW)
  have pf := (digonSeam_mul_squareToI (k := k) (n := n) (L ++ [A]) r f R (by omega)).whisk
    (o := o) MA [] (by simp [ho])
    (X := MA ++ (W₃ ++ (Mr ++ splitRight (L ++ [A]) r 1 f)))
    (Y := MA ++ squareI (L ++ [A]) 1 (r + 1) f) (by simp [hW₃, hMr]) (by simp)
  -- the seam crossing passes
  have mp := FoamEq.whisk (o := o) [] (splitRight (L ++ [A]) r 1 f)
    (mergeCoassoc_passes_right (k := k) (n := n) L [] A r 1 R (w := .merge f 1) (by omega) hw)
    (wSR.trans (by simp [Vertex.input]))
    (X := W₀ ++ mergeLeft L A r 1 ++ splitRight (L ++ [A]) r 1 f)
    (Y := mergeRight L A r 1 ++ (W₂ ++ splitRight (L ++ [A]) r 1 f))
    (by simp [hW₀]) (by simp [hW₂])
  -- the squares pass the seam crossing
  have mlow : whisk k [] S (squareToI k (L ++ [A, r]) 1 1 f R) *
      whisk k (splitWord (L ++ [A, r]) 1 (1 + f)) [] (squareToI k (L ++ [A]) 1 r (1 + f) R) ∈
      foamCells k n o (W₂ ++ splitRight (L ++ [A]) r 1 f)
        (splitRight (L ++ [A]) r 1 (1 + f) ++ B) := by
    refine mul_mem_cells (y := splitWord (L ++ [A, r]) 1 (1 + f) ++ squareN (L ++ [A]) 1 r (1 + f))
      (whisk_mem _ _ hq (wS.trans (by simp)) (by simp [hW₂, hS, squareN, splitRight])
        (by simp [hS, squareI, squareN]))
      (whisk_mem _ _ hQ' (by simp [ho, add_assoc]) (by simp)
        (by simp [hB, squareI, splitRight, add_assoc]))
  have x₄ : FoamEq k n o (mergeLeft L A r 1 ++ (W₂ ++ splitRight (L ++ [A]) r 1 f))
      (mergeRight L A r 1 ++ (splitRight (L ++ [A]) r 1 (1 + f) ++ B))
      (whisk k [] (W₂ ++ splitRight (L ++ [A]) r 1 f) (mergeCoassoc k L A r 1 ((f + 1) :: R)) *
        whisk k (mergeRight L A r 1) []
          (whisk k [] S (squareToI k (L ++ [A, r]) 1 1 f R) *
            whisk k (splitWord (L ++ [A, r]) 1 (1 + f)) []
              (squareToI k (L ++ [A]) 1 r (1 + f) R)))
      (whisk k (mergeLeft L A r 1) []
          (whisk k [] S (squareToI k (L ++ [A, r]) 1 1 f R) *
            whisk k (splitWord (L ++ [A, r]) 1 (1 + f)) []
              (squareToI k (L ++ [A]) 1 r (1 + f) R)) *
        whisk k [] (splitRight (L ++ [A]) r 1 (1 + f) ++ B)
          (mergeCoassoc k L A r 1 ((f + 1) :: R))) :=
    FoamEq.exchange (o' := some (eraseZeros (L ++ [A, r, 1, 1 + f] ++ R))) mlow wW₂
      (by simpa [add_comm f 1] using hZ')
  -- the lower exchanges
  have x₅ : FoamEq k n o (W₀ ++ P ++ (splitWord (L ++ [A + r]) 1 f ++ (Q ++ S)))
      (P ++ W₁ ++ (Q ++ splitRight (L ++ [A]) r 1 f))
      (whisk k [] (splitWord (L ++ [A + r]) 1 f ++ (Q ++ S))
          (swapUp k L (.merge (A + r) 1) [] (.merge f 1) R) *
        whisk k (P ++ W₁) [] (whisk k [] S (swapUp k L (.merge A r) [] (.split 1 f) (1 :: R))))
      (whisk k (W₀ ++ P) [] (whisk k [] S (swapUp k L (.merge A r) [] (.split 1 f) (1 :: R))) *
        whisk k [] (Q ++ splitRight (L ++ [A]) r 1 f)
          (swapUp k L (.merge (A + r) 1) [] (.merge f 1) R)) :=
    FoamEq.exchange (o' := some (eraseZeros (L ++ [A + r, 1, f, 1] ++ R)))
      (whisk_mem _ _ hI (wS.trans (by simp [Vertex.input])) (by simp [hQ, Vertex.output])
        (by simp [hQ, hS, splitRight, Vertex.input]))
      (by
        rw [wordAct_append, wordAct_append, wS, hQ,
          wordAct_mergeWord' L A r ((1 + f) :: 1 :: R) (by simp) (by omega),
          wordAct_splitWord' (L ++ [A + r]) 1 f (1 :: R) (by simp)]
        simp)
      (by simpa [hW₀, hW₁, hP, Vertex.input, Vertex.output] using hPW)
  have sp := (squareToI_passes_merge (k := k) (n := n) L A r f R (by omega) (by omega)).whisk
    (o := o) P S wS (X := P ++ squareN (L ++ [A + r]) 1 1 f ++ Q ++ S)
    (Y := P ++ Q ++ squareI (L ++ [A, r]) 1 1 f ++ S) (by simp [hQ]) (by simp [hQ])
  have x₆' : FoamEq k n o
      (splitWord (L ++ [A + r]) 1 (1 + f) ++ Q ++ squareN (L ++ [A]) 1 r (1 + f))
      (Q ++ splitWord (L ++ [A, r]) 1 (1 + f) ++ (S' ++ B))
      (whisk k [] (squareN (L ++ [A]) 1 r (1 + f))
          (swapUp k L (.merge A r) [] (.split 1 (1 + f)) R) *
        whisk k (Q ++ splitWord (L ++ [A, r]) 1 (1 + f)) []
          (squareToI k (L ++ [A]) 1 r (1 + f) R))
      (whisk k (splitWord (L ++ [A + r]) 1 (1 + f) ++ Q) []
          (squareToI k (L ++ [A]) 1 r (1 + f) R) *
        whisk k [] (S' ++ B) (swapUp k L (.merge A r) [] (.split 1 (1 + f)) R)) :=
    FoamEq.exchange (o' := some (eraseZeros (L ++ [A, r, 1 + (1 + f)] ++ R)))
      (by simpa [ho, hS', hB, squareI, add_assoc] using hQ')
      (by
        rw [squareN, wordAct_append, ← hS, wS,
          wordAct_mergeWord' (L ++ [A] ++ [r]) (1 + f) 1 R (by simp) (by omega)]
        simp [add_comm, add_left_comm])
      (by simpa [hQ, Vertex.input, Vertex.output] using hI')
  have x₆ := x₆'.whisk (o := o) P [] (by simp)
    (X := P ++ (splitWord (L ++ [A + r]) 1 (1 + f) ++ Q ++ squareN (L ++ [A]) 1 r (1 + f)))
    (Y := P ++ (Q ++ splitWord (L ++ [A, r]) 1 (1 + f) ++ (S' ++ B))) (by simp) (by simp)
  -- membership of the parts
  have mI : whisk k (W₀ ++ P) S (swapUp k L (.merge A r) [] (.split 1 f) (1 :: R)) ∈
      foamCells k n o (W₀ ++ P ++ (splitWord (L ++ [A + r]) 1 f ++ (Q ++ S)))
        (W₀ ++ mergeLeft L A r 1 ++ splitRight (L ++ [A]) r 1 f) :=
    whisk_mem _ _ hI (wS.trans (by simp [Vertex.input])) (by simp [hQ, Vertex.output])
      (by simp [hP, hS, mergeLeft, splitRight, Vertex.input])
  have mc : whisk k W₀ (splitRight (L ++ [A]) r 1 f) (mergeCoassoc k L A r 1 (f :: 1 :: R)) ∈
      foamCells k n o (W₀ ++ mergeLeft L A r 1 ++ splitRight (L ++ [A]) r 1 f)
        (W₀ ++ MA ++ (Mr ++ splitRight (L ++ [A]) r 1 f)) :=
    whisk_mem _ _ hZ (wSR.trans (by simp)) (by simp) (by simp [hMA, hMr, mergeRight])
  have msq : whisk k MA [] (squareToI k (L ++ [A]) 1 (r + 1) f R) ∈ foamCells k n o
      (MA ++ W₃ ++ splitWord (L ++ [A]) (r + 1) f) (MA ++ squareI (L ++ [A]) 1 (r + 1) f) :=
    whisk_mem _ _ hsq (by simp [ho]) (by simp [hW₃, squareN]) (by simp)
  have mswap : whisk k [] (Mr ++ splitRight (L ++ [A]) r 1 f)
      (swapUp k L (.merge A (r + 1)) [] (.merge f 1) R) ∈ foamCells k n o
        (W₀ ++ MA ++ (Mr ++ splitRight (L ++ [A]) r 1 f))
        (MA ++ (W₃ ++ (Mr ++ splitRight (L ++ [A]) r 1 f))) := by
    refine whisk_mem _ _ hMW ?_ (by simp [hW₀, hMA, Vertex.output, add_assoc])
      (by simp [hW₃, hMA, Vertex.input])
    rw [wordAct_append, wSR, hMr,
      wordAct_mergeWord' (L ++ [A]) r 1 (f :: 1 :: R) (by simp) (by omega)]
    simp [Vertex.input]
  have md : whisk k MA B (digonSeam k (L ++ [A]) r 1 (1 + f) R) ∈ foamCells k n o
      (mergeRight L A r 1 ++ (splitRight (L ++ [A]) r 1 (1 + f) ++ B))
      (MA ++ squareI (L ++ [A]) 1 (r + 1) f) :=
    whisk_mem _ _ hd' (wB.trans (by simp)) (by simp [hMA, mergeRight])
      (by simp [hB, squareI])
  have mlow' : whisk k (mergeRight L A r 1) []
      (whisk k [] S (squareToI k (L ++ [A, r]) 1 1 f R) *
        whisk k (splitWord (L ++ [A, r]) 1 (1 + f)) [] (squareToI k (L ++ [A]) 1 r (1 + f) R)) ∈
      foamCells k n o (mergeRight L A r 1 ++ (W₂ ++ splitRight (L ++ [A]) r 1 f))
        (mergeRight L A r 1 ++ (splitRight (L ++ [A]) r 1 (1 + f) ++ B)) :=
    whisk_mem _ _ mlow rfl (by simp) (by simp)
  have mcx : whisk k [] (Q ++ splitRight (L ++ [A]) r 1 f)
      (swapUp k L (.merge (A + r) 1) [] (.merge f 1) R) *
      whisk k P (splitRight (L ++ [A]) r 1 f) (swapUp k L (.merge A r) [1] (.merge f 1) R) ∈
      foamCells k n o (W₀ ++ mergeLeft L A r 1 ++ splitRight (L ++ [A]) r 1 f)
        (mergeLeft L A r 1 ++ (W₂ ++ splitRight (L ++ [A]) r 1 f)) := by
    refine mul_mem_cells (y := P ++ W₁ ++ (Q ++ splitRight (L ++ [A]) r 1 f))
      (whisk_mem _ _ hPW ?_ (by simp [hW₀, hQ, mergeLeft, Vertex.output])
        (by simp [hW₁, hP, Vertex.input])) ?_
    · rw [wordAct_append, wSR, hQ, wordAct_mergeWord' L A r (1 :: f :: 1 :: R) (by simp) (by omega)]
      simp [Vertex.input]
    · exact whisk_mem _ _ hAW (wSR.trans (by simp [Vertex.input]))
        (by simp [hW₁, hQ, Vertex.output]) (by simp [hW₂, hP, mergeLeft, Vertex.input])
  have mA₁ : whisk k P (splitRight (L ++ [A]) r 1 f)
      (swapUp k L (.merge A r) [1] (.merge f 1) R) ∈ foamCells k n o
        (P ++ W₁ ++ (Q ++ splitRight (L ++ [A]) r 1 f))
        (mergeLeft L A r 1 ++ (W₂ ++ splitRight (L ++ [A]) r 1 f)) :=
    whisk_mem _ _ hAW (wSR.trans (by simp [Vertex.input]))
      (by simp [hW₁, hQ, Vertex.output]) (by simp [hW₂, hP, mergeLeft, Vertex.input])
  have msq' : whisk k (mergeLeft L A r 1) []
      (whisk k [] S (squareToI k (L ++ [A, r]) 1 1 f R) *
        whisk k (splitWord (L ++ [A, r]) 1 (1 + f)) [] (squareToI k (L ++ [A]) 1 r (1 + f) R)) *
      whisk k [] (splitRight (L ++ [A]) r 1 (1 + f) ++ B)
        (mergeCoassoc k L A r 1 ((f + 1) :: R)) ∈ foamCells k n o
      (mergeLeft L A r 1 ++ (W₂ ++ splitRight (L ++ [A]) r 1 f))
      (mergeRight L A r 1 ++ (splitRight (L ++ [A]) r 1 (1 + f) ++ B)) :=
    mul_mem_cells (y := mergeLeft L A r 1 ++ (splitRight (L ++ [A]) r 1 (1 + f) ++ B))
      (whisk_mem _ _ mlow rfl (by simp) (by simp))
      (whisk_mem _ _ hZ' (wR.trans (by simp [add_comm f 1])) (by simp) (by simp))
  have mP : whisk k [] (splitWord (L ++ [A + r]) 1 f ++ (Q ++ S))
      (swapUp k L (.merge (A + r) 1) [] (.merge f 1) R) ∈ foamCells k n o
      (W₀ ++ P ++ (splitWord (L ++ [A + r]) 1 f ++ (Q ++ S)))
      (P ++ squareN (L ++ [A + r]) 1 1 f ++ Q ++ S) := by
    refine whisk_mem _ _ hPW ?_ (by simp [hW₀, hP, Vertex.output])
      (by simp [hP, squareN, Vertex.input])
    rw [wordAct_append, wordAct_append, wS, hQ,
      wordAct_mergeWord' L A r ((1 + f) :: 1 :: R) (by simp) (by omega),
      wordAct_splitWord' (L ++ [A + r]) 1 f (1 :: R) (by simp)]
    simp [Vertex.input]
  have mtail : whisk k (P ++ Q ++ splitWord (L ++ [A, r]) 1 (1 + f)) []
      (squareToI k (L ++ [A]) 1 r (1 + f) R) *
      whisk k [] (splitRight (L ++ [A]) r 1 (1 + f) ++ B)
        (mergeCoassoc k L A r 1 ((f + 1) :: R)) *
      whisk k MA B (digonSeam k (L ++ [A]) r 1 (1 + f) R) ∈ foamCells k n o
      (P ++ Q ++ squareI (L ++ [A, r]) 1 1 f ++ S) (MA ++ squareI (L ++ [A]) 1 (r + 1) f) :=
    mul_mem_cells (y := mergeRight L A r 1 ++ (splitRight (L ++ [A]) r 1 (1 + f) ++ B))
      (mul_mem_cells (y := mergeLeft L A r 1 ++ (splitRight (L ++ [A]) r 1 (1 + f) ++ B))
        (whisk_mem _ _ hQ' (by simp [ho, add_assoc]) (by simp [hS, squareI, squareN])
          (by simp [hP, hQ, hB, mergeLeft, splitRight, squareI, add_assoc]))
        (whisk_mem _ _ hZ' (wR.trans (by simp [add_comm f 1])) (by simp) (by simp))) md
  have mhead : whisk k [] (splitWord (L ++ [A + r]) 1 f ++ (Q ++ S))
      (swapUp k L (.merge (A + r) 1) [] (.merge f 1) R) *
      (whisk k P (Q ++ S) (squareToI k (L ++ [A + r]) 1 1 f R) *
        whisk k (P ++ splitWord (L ++ [A + r]) 1 (1 + f)) S
          (swapUp k L (.merge A r) [] (.merge (1 + f) 1) R)) ∈ foamCells k n o
      (W₀ ++ P ++ (splitWord (L ++ [A + r]) 1 f ++ (Q ++ S)))
      (P ++ (splitWord (L ++ [A + r]) 1 (1 + f) ++ Q ++ squareN (L ++ [A]) 1 r (1 + f))) := by
    refine mul_mem_cells mP (mul_mem_cells (y := P ++ squareI (L ++ [A + r]) 1 1 f ++ Q ++ S)
      (whisk_mem _ _ hq₀ ?_ (by simp) (by simp)) (whisk_mem _ _ hAV (wS.trans
        (by simp [Vertex.input])) (by simp [hQ, squareI, Vertex.output])
        (by simp [hQ, hS, squareN, Vertex.input])))
    rw [wordAct_append, wS, hQ,
      wordAct_mergeWord' L A r ((1 + f) :: 1 :: R) (by simp) (by omega)]
    simp
  have mc₂ : whisk k [] (splitRight (L ++ [A]) r 1 (1 + f) ++ B)
        (mergeCoassoc k L A r 1 ((f + 1) :: R)) *
      whisk k MA B (digonSeam k (L ++ [A]) r 1 (1 + f) R) ∈ foamCells k n o
      (P ++ (Q ++ splitWord (L ++ [A, r]) 1 (1 + f) ++ (S' ++ B)))
      (MA ++ squareI (L ++ [A]) 1 (r + 1) f) :=
    mul_mem_cells (y := mergeRight L A r 1 ++ (splitRight (L ++ [A]) r 1 (1 + f) ++ B))
      (whisk_mem _ _ hZ' (wR.trans (by simp [add_comm f 1]))
        (by simp [hP, hQ, hS', mergeLeft, splitRight]) (by simp)) md
  have a := (FoamEq.mul_left (mul_mem_cells mI mc) x₁.symm).mul_right msq
  have b := FoamEq.mul_left (mul_mem_cells (mul_mem_cells mI mc) mswap) pf
  have c := (FoamEq.mul_left mI mp).mul_right (mul_mem_cells mlow' md)
  have d := (FoamEq.mul_left (mul_mem_cells mI mcx) x₄).mul_right md
  have e := x₅.symm.mul_right (mul_mem_cells mA₁ (mul_mem_cells msq' md))
  have g := (FoamEq.mul_left mP sp.symm).mul_right mtail
  have j := (FoamEq.mul_left mhead x₆).mul_right mc₂
  simp only [rungsMerge, thickDownAt, digonSeam, mergeLeftSwapUp, mergeRightSwapUp, mergeLeft,
    mergeRight, splitRight, squareI, squareN, swapUp, eraseZeros_nil, Vertex.word, Vertex.input,
    Vertex.output, eRung, hW₀, hW₁, hW₂, hW₃, hP, hQ, hMA, hMr, hS, hS', hB, ho, map_mul,
    whisk_whisk, List.append_nil, List.nil_append, List.append_assoc, List.cons_append,
    show f + 1 = 1 + f by omega, mul_assoc] at a b c d e g j ⊢
  exact a.trans (b.trans (c.trans (d.trans (e.trans (g.trans j)))))

/-- A strand of label `1` merging to the right of a ladder passes its rungs one by one. -/
noncomputable def crossDownPassAt (k : Type u) [CommRing k] (L : List ℕ) (A : ℕ) (R : List ℕ) :
    ℕ → ℕ → FoamCell k
  | 0, _ => 1
  | r + 1, f => whisk k [] (ladder L A r (1 + f)) (crossDownFoam k L (A + r) f 0 R) *
      whisk k (eRung L (A + r) (1 + f) 1) [] (crossDownPassAt k L A R r (1 + f))

/-- **Merging a ladder, then the strand passes**: the same as passing it rung by rung and
merging, at any label of the left upright. -/
theorem thickMerge_mul_thickDownAt (L : List ℕ) (A : ℕ) (R : List ℕ) : ∀ {r f : ℕ},
    A + r + 1 ≤ n → r + f + 2 ≤ n →
    FoamEq k n (some (eraseZeros (L ++ [A, r + 1 + f, 1] ++ R)))
      (mergeWord (L ++ [A + r + 1]) f 1 ++ ladder L A (r + 1) f)
      (eRung L A (1 + f) (r + 1) ++ mergeWord (L ++ [A]) (r + 1 + f) 1)
      (whisk k (mergeWord (L ++ [A + r + 1]) f 1) [] (thickMerge k L A (1 :: R) (r + 1) f) *
        thickDownAt k L A (r + 1) f R)
      (crossDownPassAt k L A R (r + 1) f *
        whisk k [] (mergeWord (L ++ [A]) (r + 1 + f) 1) (thickMerge k L A R (r + 1) (1 + f)))
  | 0, f, _, _ => by
    simp [crossDownPassAt, thickMerge, ladder, crossDownFoam_right_zero, FoamEq.refl]
  | r + 1, f, hA, hf => by
    set o := some (eraseZeros (L ++ [A, r + 1 + 1 + f, 1] ++ R)) with ho
    have ho' : o = some (eraseZeros (L ++ [A, r + 1 + (1 + f), 1] ++ R)) := by
      rw [ho, show r + 1 + 1 + f = r + 1 + (1 + f) by omega]
    set M := mergeWord (L ++ [A + (r + 1) + 1]) f 1 with hM
    set M₁ := mergeWord (L ++ [A + (r + 1)]) (1 + f) 1 with hM₁
    set tI := eRung L (A + (r + 1)) f 1 with htI
    set top := eRung L (A + (r + 1)) (1 + f) 1 with htop
    set D := ladder L A (r + 1) (1 + f) with hD
    set K := eRung L A (1 + f) (r + 1) with hK
    set K' := eRung L A (1 + (1 + f)) (r + 1) with hK'
    set B := mergeWord (L ++ [A]) (r + 1 + 1 + f) 1 with hB
    have g := thickDownAt_mem (k := k) (n := n) L (A + (r + 1)) 1 f R (by omega) (by omega)
    have g' : thickDownAt k L (A + (r + 1)) 1 f R ∈
        foamCells k n (some (eraseZeros (L ++ [A + (r + 1), 1 + f, 1] ++ R))) (M ++ tI)
          (top ++ M₁) := by
      simpa [hM, htI, htop, hM₁] using g
    have hD₁ : wordAct (webAct n) D o =
        some (eraseZeros (L ++ [A + (r + 1), 1 + f, 1] ++ R)) := by
      have h := wordAct_ladder (n := n) (L := L) (A := A) (R := 1 :: R) (r := r + 1) (f := 1 + f)
        (by omega)
      rw [ho']
      simpa [ladderLabels, hD] using h
    have mM := thickMerge_mem (k := k) (n := n) (L := L) (A := A) (R := 1 :: R) (r := r + 1)
      (f := 1 + f) (by omega) (by omega)
    have mM' : thickMerge k L A (1 :: R) (r + 1) (1 + f) ∈ foamCells k n o D K := by
      rw [ho']
      simpa [ladderLabels, hD, hK] using mM
    have mG : whisk k [] D (thickDownAt k L (A + (r + 1)) 1 f R) ∈
        foamCells k n o (M ++ (tI ++ D)) (top ++ (M₁ ++ D)) :=
      whisk_mem _ _ g' hD₁ (by simp) (by simp)
    have mt := thickDownAt_mem (k := k) (n := n) L A (r + 1) (1 + f) R (by omega) (by omega)
    have mT : whisk k top [] (thickDownAt k L A (r + 1) (1 + f) R) ∈
        foamCells k n o (top ++ (M₁ ++ K)) (top ++ (K' ++ B)) :=
      whisk_mem _ _ mt (by simp [ho', Nat.add_assoc]) (by simp [hM₁, hK])
        (by rw [hK', hB, show r + 1 + 1 + f = r + 1 + (1 + f) by omega]; simp)
    have hB₁ : wordAct (webAct n) B o =
        some (eraseZeros (L ++ [A, r + 1 + 1 + (1 + f)] ++ R)) := by
      rw [hB, ho, wordAct_mergeWord' (L ++ [A]) (r + 1 + 1 + f) 1 R (by simp) (by omega)]
      simp [Nat.add_assoc, Nat.add_comm f 1]
    have mR : whisk k [] B (rungsMerge k L A (r + 1) 1 (1 + f) R) ∈
        foamCells k n o (top ++ (K' ++ B)) (eRung L A (1 + f) (r + 1 + 1) ++ B) :=
      whisk_mem _ _ (rungsMerge_mem (L := L) (A := A) (r := r + 1) (s := 1) (f := 1 + f)
        (R := R) (by omega) (by omega)) hB₁ (by simp [htop, hK']) (by simp)
    -- the induction hypothesis above the lower rungs
    have ih := (thickMerge_mul_thickDownAt L A R (r := r) (f := 1 + f) (by omega) (by omega)).whisk
      (o := o) top [] ho' (X := top ++ (M₁ ++ D)) (Y := top ++ (K' ++ B))
      (by simp [hM₁, hD, Nat.add_assoc])
      (by rw [hK', hB, show r + 1 + 1 + f = r + 1 + (1 + f) by omega]; simp)
    have e₁ := (FoamEq.mul_left mG ih.symm).mul_right mR
    -- the crossing passes the merging of the lower rungs
    have ex : FoamEq k n o (M ++ tI ++ D) (top ++ M₁ ++ K)
        (whisk k [] D (thickDownAt k L (A + (r + 1)) 1 f R) *
          whisk k (top ++ M₁) [] (thickMerge k L A (1 :: R) (r + 1) (1 + f)))
        (whisk k (M ++ tI) [] (thickMerge k L A (1 :: R) (r + 1) (1 + f)) *
          whisk k [] K (thickDownAt k L (A + (r + 1)) 1 f R)) :=
      FoamEq.exchange mM' hD₁ g'
    have e₂ := ex.mul_right (mul_mem_cells (by simpa using mT) mR)
    -- the step
    have st := rungsMerge_mul_thickDownAt (k := k) (n := n) L A (r + 1) f R (by omega) (by omega)
    rw [crossDownFoam_right_zero] at st
    have mI : whisk k (M ++ tI) [] (thickMerge k L A (1 :: R) (r + 1) (1 + f)) ∈
        foamCells k n o (M ++ tI ++ D) (M ++ (tI ++ K)) :=
      whisk_mem _ _ mM' rfl (by simp) (by simp)
    have e₃ := FoamEq.mul_left mI (by simpa [ho, hM, htI, hK, hB] using st.symm)
    simp only [crossDownPassAt, crossDownFoam_right_zero, thickMerge, ladder, hM, hM₁, htop, htI,
      hK, hD, hB, ho, map_mul, whisk_whisk, List.append_assoc, List.nil_append, List.append_nil,
      show r + 1 + (1 + f) = r + 1 + 1 + f by omega,
      show A + (r + 1) = A + r + 1 by omega, mul_assoc] at e₁ e₂ e₃ ⊢
    exact ((e₁.trans e₂).trans e₃).symm

end FoamCat
