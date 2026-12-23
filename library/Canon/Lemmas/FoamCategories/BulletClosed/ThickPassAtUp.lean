/-
A split of strands of label one passes back a strand merging to its right.
-/
import Canon.Lemmas.FoamCategories.BulletClosed.SquarePasses
import Canon.Lemmas.FoamCategories.BulletClosed.ThickPassAt

/-!
# A thick rung back past a merge, any label on the left upright

The passages inverse in direction to those of `BulletClosed/ThickPassAt`: the strand of label `1`
comes from below the rungs to above them.

* `FoamCat.thickUpAt`, `FoamCat.crossUpPassAt`: the strand passes the thick rung, or the thin
  rungs one by one.
* `FoamCat.thickMerge_mul_thickUpAt`: merging the ladder first or last is the same.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

/-- A strand of label `1` merging to the right of the rung `r` passes above it. -/
noncomputable def thickUpAt (k : Type u) [CommRing k] (L : List ℕ) (A r f : ℕ) (R : List ℕ) :
    FoamCell k :=
  whisk k (mergeWord L A r) [] (squareToN k (L ++ [A]) 1 r f R) *
    whisk k [] (splitWord (L ++ [A]) r f) (swapDown k L (.merge A r) [] (.merge f 1) R)

/-- The thick crossing is a foam. -/
theorem thickUpAt_mem (L : List ℕ) (A r f : ℕ) (R : List ℕ) (hA : A + r ≤ n)
    (hf : r + f + 1 ≤ n) :
    thickUpAt k L A r f R ∈ foamCells k n (some (eraseZeros (L ++ [A, r + f, 1] ++ R)))
      (eRung L A (1 + f) r ++ mergeWord (L ++ [A]) (r + f) 1)
      (mergeWord (L ++ [A + r]) f 1 ++ eRung L A f r) := by
  refine mul_mem_cells (y := mergeWord L A r ++ squareN (L ++ [A]) 1 r f)
    (whisk_mem _ _ (squareToN_mem (L ++ [A]) 1 r f R (by omega)) (by simp)
      (by simp [squareI, eRung]) (by simp)) ?_
  refine whisk_mem _ _ (swapDown_mem L (.merge A r) [] (.merge f 1) R
    (by simpa [Vertex.input] using hA) (by simp [Vertex.input]; omega)) ?_
    (by simp [squareN, Vertex.input]) (by simp [eRung, Vertex.output])
  rw [wordAct_splitWord' (L ++ [A]) r f (1 :: R) (by simp)]
  simp [Vertex.input]

/-- A crossing back with an empty third upright is the thick crossing of one rung. -/
theorem crossUpFoam_right_zero (L : List ℕ) (a b : ℕ) (R : List ℕ) :
    crossUpFoam k L a b 0 R = thickUpAt k L a 1 b R := by
  have u₁ : ∀ A M u C, pieceCell k A (.interchange u M (.split 1 0)) C = 1 := fun A M u C =>
    pieceCell_eq_one A C (by simp [FoamPiece.labels, Vertex.labels])
  have e : ∀ A π, pieceCell k A π (0 :: R) = pieceCell k A π R := fun A π =>
    pieceCell_congr π rfl (by simp [eraseZeros])
  have e' : ∀ A a π, pieceCell k A π (a :: 0 :: R) = pieceCell k A π (a :: R) := fun A a π =>
    pieceCell_congr π rfl (by by_cases ha : a = 0 <;> simp [eraseZeros, ha])
  simp only [crossUpFoam, thickUpAt, placed, swapDown, squareToN, mergeCoassoc, mergeLeft,
    mergeRight, squareI, squareN, u₁, e, e', map_one, mul_one, eraseZeros_nil,
    splitWord_eq_nil _ _ _ (Or.inr rfl), List.nil_append]

/-- Merging two rungs and passing back is passing both back and merging. -/
theorem rungsMerge_mul_thickUpAt (L : List ℕ) (A r f : ℕ) (R : List ℕ) (hA : A + r + 1 ≤ n)
    (hf : r + f + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, r + 1 + f, 1] ++ R)))
      (eRung L (A + r) (1 + f) 1 ++
        (eRung L A (1 + (1 + f)) r ++ mergeWord (L ++ [A]) (r + 1 + f) 1))
      (mergeWord (L ++ [A + r + 1]) f 1 ++ eRung L A f (r + 1))
      (whisk k [] (mergeWord (L ++ [A]) (r + 1 + f) 1) (rungsMerge k L A r 1 (1 + f) R) *
        thickUpAt k L A (r + 1) f R)
      (whisk k (eRung L (A + r) (1 + f) 1) [] (thickUpAt k L A r (1 + f) R) *
        whisk k [] (eRung L A (1 + f) r) (crossUpFoam k L (A + r) f 0 R) *
        whisk k (mergeWord (L ++ [A + r + 1]) f 1) [] (rungsMerge k L A r 1 f (1 :: R))) := by
  rw [crossUpFoam_right_zero]
  set o := some (eraseZeros (L ++ [A, r + 1 + f, 1] ++ R)) with ho
  set W₀ := mergeWord (L ++ [A + r + 1]) f 1 with hW₀
  set W₁ := mergeWord (L ++ [A + r, 1]) f 1 with hW₁
  set W₂ := mergeWord (L ++ [A, r, 1]) f 1 with hW₂
  set W₃ := mergeWord (L ++ [A, r + 1]) f 1 with hW₃
  set V₂ := mergeWord (L ++ [A, r]) (1 + f) 1 with hV₂
  set P := mergeWord L (A + r) 1 with hP
  set Q := mergeWord L A r with hQ
  set MA := mergeWord L A (r + 1) with hMA
  set Mr := mergeWord (L ++ [A]) r 1 with hMr
  set S := splitWord (L ++ [A]) r (1 + f) with hS
  set S' := splitWord (L ++ [A]) r (1 + (1 + f)) with hS'
  set B := mergeWord (L ++ [A]) (r + 1 + f) 1 with hB
  set T := splitWord (L ++ [A]) (r + 1) f with hT
  set ML := mergeLeft L A r 1 with hML
  set MR := mergeRight L A r 1 with hMR
  set SR := splitRight (L ++ [A]) r 1 f with hSR
  set SR' := splitRight (L ++ [A]) r 1 (1 + f) with hSR'
  set s := splitWord (L ++ [A + r]) 1 f with hs₀
  set si := splitWord (L ++ [A + r]) 1 (1 + f) with hsi
  set si' := splitWord (L ++ [A, r]) 1 (1 + f) with hsi'
  have hu : (Vertex.merge A r).input.sum ≤ n := by simp [Vertex.input]; omega
  have hP' : (Vertex.merge (A + r) 1).input.sum ≤ n := by simp [Vertex.input]; omega
  have hMA' : (Vertex.merge A (r + 1)).input.sum ≤ n := by simp [Vertex.input]; omega
  have hMr' : (Vertex.merge r 1).input.sum ≤ n := by simp [Vertex.input]; omega
  have hw : (Vertex.merge f 1).input.sum ≤ n := by simp [Vertex.input]; omega
  have hV : (Vertex.merge (1 + f) 1).input.sum ≤ n := by simp [Vertex.input]; omega
  have hs : (Vertex.split 1 f).input.sum ≤ n := by simp [Vertex.input]; omega
  have hs' : (Vertex.split 1 (1 + f)).input.sum ≤ n := by simp [Vertex.input]; omega
  have wS : wordAct (webAct n) S o = some (eraseZeros (L ++ [A, r, 1 + f, 1] ++ R)) := by
    rw [hS, ho, wordAct_splitWord' (L ++ [A]) r (1 + f) (1 :: R) (by simp [add_assoc])]
    simp
  have wSR : wordAct (webAct n) SR o = some (eraseZeros (L ++ [A, r, 1, f, 1] ++ R)) := by
    simpa [ho, hSR] using wordAct_splitRight (n := n) (L ++ [A]) r 1 f (1 :: R)
  have wT : wordAct (webAct n) T o = some (eraseZeros (L ++ [A, r + 1, f, 1] ++ R)) := by
    rw [hT, ho, wordAct_splitWord' (L ++ [A]) (r + 1) f (1 :: R) (by simp)]
    simp
  have wB : wordAct (webAct n) B o =
      some (eraseZeros (L ++ [A, r + 1 + (1 + f)] ++ R)) := by
    rw [hB, ho, wordAct_mergeWord' (L ++ [A]) (r + 1 + f) 1 R (by simp) (by omega)]
    simp [add_assoc, add_comm f 1]
  have wS' : wordAct (webAct n) (S' ++ B) o =
      some (eraseZeros (L ++ [A, r, 1 + (1 + f)] ++ R)) := by
    rw [wordAct_append, wB, hS',
      wordAct_splitWord' (L ++ [A]) r (1 + (1 + f)) R (by simp [add_assoc])]
    simp
  have wR : wordAct (webAct n) (SR' ++ B) o =
      some (eraseZeros (L ++ [A, r, 1, 1 + f] ++ R)) := by
    rw [wordAct_append, wB, hSR']
    simpa using wordAct_splitRight (n := n) (L ++ [A]) r 1 (1 + f) R
  have wW₂ : wordAct (webAct n) (W₂ ++ SR) o =
      some (eraseZeros (L ++ [A, r, 1, 1 + f] ++ R)) := by
    rw [wordAct_append, wSR, hW₂, wordAct_mergeWord' (L ++ [A, r, 1]) f 1 R (by simp) (by omega)]
    simp [add_comm f 1]
  have wMr : wordAct (webAct n) (Mr ++ SR) o =
      some (eraseZeros (L ++ [A, r + 1, f, 1] ++ R)) := by
    rw [wordAct_append, wSR, hMr,
      wordAct_mergeWord' (L ++ [A]) r 1 (f :: 1 :: R) (by simp) (by omega)]
    simp
  have wQ : wordAct (webAct n) (Q ++ SR) o =
      some (eraseZeros (L ++ [A + r, 1, f, 1] ++ R)) := by
    rw [wordAct_append, wSR, hQ,
      wordAct_mergeWord' L A r (1 :: f :: 1 :: R) (by simp) (by omega)]
    simp
  have ws : wordAct (webAct n) (s ++ (Q ++ S)) o =
      some (eraseZeros (L ++ [A + r, 1, f, 1] ++ R)) := by
    rw [wordAct_append, wordAct_append, wS, hQ,
      wordAct_mergeWord' L A r ((1 + f) :: 1 :: R) (by simp) (by omega), hs₀,
      wordAct_splitWord' (L ++ [A + r]) 1 f (1 :: R) (by simp)]
    simp
  -- the foams that occur
  have hd := digonSeam_mem (k := k) (n := n) (L ++ [A]) r 1 f (1 :: R) (by omega)
  have hI := swapUp_mem (k := k) (n := n) L (.merge A r) [] (.split 1 f) (1 :: R) hu hs
  have hI' := swapUp_mem (k := k) (n := n) L (.merge A r) [] (.split 1 (1 + f)) R hu hs'
  have hAV := swapDown_mem (k := k) (n := n) L (.merge A r) [] (.merge (1 + f) 1) R hu hV
  have hPW := swapDown_mem (k := k) (n := n) L (.merge (A + r) 1) [] (.merge f 1) R hP' hw
  have hAW := swapDown_mem (k := k) (n := n) L (.merge A r) [1] (.merge f 1) R hu hw
  have hMW := swapDown_mem (k := k) (n := n) L (.merge A (r + 1)) [] (.merge f 1) R hMA' hw
  have hRW := swapDown_mem (k := k) (n := n) (L ++ [A]) (.merge r 1) [] (.merge f 1) R hMr' hw
  have hZ := mergeCoassoc_mem (k := k) (n := n) L A r 1 (f :: 1 :: R) (by omega)
  have hZ' := mergeCoassoc_mem (k := k) (n := n) L A r 1 ((f + 1) :: R) (by omega)
  have hq := squareToN_mem (k := k) (n := n) (L ++ [A, r]) 1 1 f R (by omega)
  have hQ' := squareToN_mem (k := k) (n := n) (L ++ [A]) 1 r (1 + f) R (by omega)
  have hq₀ := squareToN_mem (k := k) (n := n) (L ++ [A + r]) 1 1 f R (by omega)
  -- the pitchfork
  have pf := (digonSeam_mul_squareToN (k := k) (n := n) (L ++ [A]) r f R (by omega)).whisk
    (o := o) MA [] (by simp [ho]) (X := MR ++ (SR' ++ B)) (Y := MA ++ W₃ ++ T)
    (by simp [hMR, hMA, hSR', hB, mergeRight]) (by simp [hW₃, hT, squareN])
  -- the inner part passes the exchange of the upper merge
  have x₁ : FoamEq k n o (MA ++ W₃ ++ (Mr ++ SR)) (W₀ ++ MA ++ T)
      (whisk k [] (Mr ++ SR) (swapDown k L (.merge A (r + 1)) [] (.merge f 1) R) *
        whisk k (W₀ ++ MA) [] (digonSeam k (L ++ [A]) r 1 f (1 :: R)))
      (whisk k (MA ++ W₃) [] (digonSeam k (L ++ [A]) r 1 f (1 :: R)) *
        whisk k [] T (swapDown k L (.merge A (r + 1)) [] (.merge f 1) R)) :=
    FoamEq.exchange (o' := some (eraseZeros (L ++ [A, r + 1, f, 1] ++ R)))
      (by simpa [ho, hMr, hSR, hT] using hd) wMr
      (by simpa [hW₀, hW₃, hMA, Vertex.input, Vertex.output, add_assoc] using hMW)
  -- the squares pass the seam crossing
  have mlow : whisk k si' [] (squareToN k (L ++ [A]) 1 r (1 + f) R) *
      whisk k [] S (squareToN k (L ++ [A, r]) 1 1 f R) ∈ foamCells k n o (SR' ++ B) (W₂ ++ SR) :=
    mul_mem_cells (y := si' ++ squareN (L ++ [A]) 1 r (1 + f))
      (whisk_mem _ _ hQ' (by simp [ho, add_assoc])
        (by simp [hsi', hSR', hB, squareI, splitRight, add_assoc]) (by simp))
      (whisk_mem _ _ hq (wS.trans (by simp)) (by simp [hsi', hS, squareI, squareN])
        (by simp [hW₂, hS, hSR, squareN, splitRight]))
  have x₄ : FoamEq k n o (ML ++ (SR' ++ B)) (MR ++ (W₂ ++ SR))
      (whisk k [] (SR' ++ B) (mergeCoassoc k L A r 1 ((f + 1) :: R)) *
        whisk k MR [] (whisk k si' [] (squareToN k (L ++ [A]) 1 r (1 + f) R) *
          whisk k [] S (squareToN k (L ++ [A, r]) 1 1 f R)))
      (whisk k ML [] (whisk k si' [] (squareToN k (L ++ [A]) 1 r (1 + f) R) *
          whisk k [] S (squareToN k (L ++ [A, r]) 1 1 f R)) *
        whisk k [] (W₂ ++ SR) (mergeCoassoc k L A r 1 ((f + 1) :: R))) :=
    FoamEq.exchange (o' := some (eraseZeros (L ++ [A, r, 1, 1 + f] ++ R))) mlow wR
      (by simpa [hML, hMR, add_comm f 1] using hZ')
  -- the seam crossing passes downwards
  have mp := FoamEq.whisk (o := o) [] SR
    (mergeCoassoc_passes_right (k := k) (n := n) L [] A r 1 R (w := .merge f 1) (by omega) hw)
    (wSR.trans (by simp [Vertex.input]))
    (X := W₀ ++ ML ++ SR) (Y := MR ++ (W₂ ++ SR))
    (by simp [hW₀, hML]) (by simp [hW₂, hMR])
  -- the lower exchanges
  have x₅ : FoamEq k n o (P ++ W₁ ++ (s ++ (Q ++ S))) (W₀ ++ P ++ (Q ++ SR))
      (whisk k [] (s ++ (Q ++ S)) (swapDown k L (.merge (A + r) 1) [] (.merge f 1) R) *
        whisk k (W₀ ++ P) [] (whisk k [] S (swapUp k L (.merge A r) [] (.split 1 f) (1 :: R))))
      (whisk k (P ++ W₁) [] (whisk k [] S (swapUp k L (.merge A r) [] (.split 1 f) (1 :: R))) *
        whisk k [] (Q ++ SR) (swapDown k L (.merge (A + r) 1) [] (.merge f 1) R)) :=
    FoamEq.exchange (o' := some (eraseZeros (L ++ [A + r, 1, f, 1] ++ R)))
      (whisk_mem _ _ hI (wS.trans (by simp [Vertex.input]))
        (by simp [hs₀, hQ, Vertex.output]) (by simp [hQ, hS, hSR, splitRight, Vertex.input]))
      ws (by simpa [hW₀, hW₁, hP, Vertex.input, Vertex.output] using hPW)
  have sp := (squareToN_passes_merge (k := k) (n := n) L A r f R (by omega) (by omega)).whisk
    (o := o) P S wS (X := P ++ (si ++ Q ++ (V₂ ++ S))) (Y := P ++ W₁ ++ (Q ++ SR))
    (by simp [hsi, hQ, hV₂]) (by simp [hW₁, hQ, hS, hSR, splitRight])
  have x₆' : FoamEq k n o (si ++ Q ++ (S' ++ B)) (Q ++ si' ++ (V₂ ++ S))
      (whisk k [] (S' ++ B) (swapUp k L (.merge A r) [] (.split 1 (1 + f)) R) *
        whisk k (Q ++ si') [] (squareToN k (L ++ [A]) 1 r (1 + f) R))
      (whisk k (si ++ Q) [] (squareToN k (L ++ [A]) 1 r (1 + f) R) *
        whisk k [] (V₂ ++ S) (swapUp k L (.merge A r) [] (.split 1 (1 + f)) R)) :=
    FoamEq.exchange (o' := some (eraseZeros (L ++ [A, r, 1 + (1 + f)] ++ R)))
      (by simpa [ho, hS, hS', hV₂, hB, squareI, squareN, add_assoc] using hQ') wS'
      (by simpa [hQ, hsi, hsi', Vertex.input, Vertex.output] using hI')
  have x₆ := x₆'.whisk (o := o) P [] (by simp)
    (X := P ++ (si ++ Q ++ (S' ++ B))) (Y := P ++ (Q ++ si' ++ (V₂ ++ S))) (by simp) (by simp)
  -- membership of the parts
  have mI : whisk k P (S' ++ B) (swapUp k L (.merge A r) [] (.split 1 (1 + f)) R) ∈
      foamCells k n o (P ++ (si ++ Q ++ (S' ++ B))) (ML ++ (SR' ++ B)) :=
    whisk_mem _ _ hI' (wS'.trans (by simp [Vertex.input]))
      (by simp [hsi, hQ, Vertex.output])
      (by simp [hML, hP, hSR', hS', mergeLeft, splitRight, Vertex.input])
  have mc' : whisk k [] (SR' ++ B) (mergeCoassoc k L A r 1 ((f + 1) :: R)) ∈
      foamCells k n o (ML ++ (SR' ++ B)) (MR ++ (SR' ++ B)) :=
    whisk_mem _ _ hZ' (wR.trans (by simp [add_comm f 1])) (by simp [hML]) (by simp [hMR])
  have mc'' : whisk k [] (W₂ ++ SR) (mergeCoassoc k L A r 1 ((f + 1) :: R)) ∈
      foamCells k n o (ML ++ (W₂ ++ SR)) (MR ++ (W₂ ++ SR)) :=
    whisk_mem _ _ hZ' (wW₂.trans (by simp [add_comm f 1])) (by simp [hML]) (by simp [hMR])
  have mc : whisk k W₀ SR (mergeCoassoc k L A r 1 (f :: 1 :: R)) ∈
      foamCells k n o (W₀ ++ ML ++ SR) (W₀ ++ MA ++ (Mr ++ SR)) :=
    whisk_mem _ _ hZ (wSR.trans (by simp)) (by simp [hML]) (by simp [hMA, hMr, mergeRight])
  have mT : whisk k [] T (swapDown k L (.merge A (r + 1)) [] (.merge f 1) R) ∈
      foamCells k n o (MA ++ W₃ ++ T) (W₀ ++ MA ++ T) :=
    whisk_mem _ _ hMW (wT.trans (by simp [Vertex.input]))
      (by simp [hMA, hW₃, Vertex.input]) (by simp [hMA, hW₀, Vertex.output, add_assoc])
  have md : whisk k (W₀ ++ MA) [] (digonSeam k (L ++ [A]) r 1 f (1 :: R)) ∈
      foamCells k n o (W₀ ++ MA ++ (Mr ++ SR)) (W₀ ++ MA ++ T) :=
    whisk_mem _ _ hd (by simp [ho]) (by simp [hMr, hSR]) (by simp [hT])
  have mR₁ : whisk k MA SR (swapDown k (L ++ [A]) (.merge r 1) [] (.merge f 1) R) ∈
      foamCells k n o (MR ++ (W₂ ++ SR)) (MA ++ W₃ ++ (Mr ++ SR)) :=
    whisk_mem _ _ hRW (wSR.trans (by simp [Vertex.input]))
      (by simp [hMR, hMA, hW₂, mergeRight, Vertex.input])
      (by simp [hMr, hW₃, Vertex.output])
  have mR₂ : whisk k [] (Mr ++ SR) (swapDown k L (.merge A (r + 1)) [] (.merge f 1) R) ∈
      foamCells k n o (MA ++ W₃ ++ (Mr ++ SR)) (W₀ ++ MA ++ (Mr ++ SR)) :=
    whisk_mem _ _ hMW (wMr.trans (by simp [Vertex.input]))
      (by simp [hMA, hW₃, Vertex.input]) (by simp [hMA, hW₀, Vertex.output, add_assoc])
  have mL₁ : whisk k P SR (swapDown k L (.merge A r) [1] (.merge f 1) R) ∈
      foamCells k n o (ML ++ (W₂ ++ SR)) (P ++ W₁ ++ (Q ++ SR)) :=
    whisk_mem _ _ hAW (wSR.trans (by simp [Vertex.input]))
      (by simp [hML, hP, hW₂, mergeLeft, Vertex.input]) (by simp [hW₁, hQ, Vertex.output])
  have mL₂ : whisk k [] (Q ++ SR) (swapDown k L (.merge (A + r) 1) [] (.merge f 1) R) ∈
      foamCells k n o (P ++ W₁ ++ (Q ++ SR)) (W₀ ++ ML ++ SR) :=
    whisk_mem _ _ hPW (wQ.trans (by simp [Vertex.input]))
      (by simp [hP, hW₁, Vertex.input]) (by simp [hML, hW₀, hQ, mergeLeft, Vertex.output])
  have mlow' : whisk k MR [] (whisk k si' [] (squareToN k (L ++ [A]) 1 r (1 + f) R) *
      whisk k [] S (squareToN k (L ++ [A, r]) 1 1 f R)) ∈
      foamCells k n o (MR ++ (SR' ++ B)) (MR ++ (W₂ ++ SR)) :=
    whisk_mem _ _ mlow rfl (by simp) (by simp)
  have mlowL : whisk k ML [] (whisk k si' [] (squareToN k (L ++ [A]) 1 r (1 + f) R) *
      whisk k [] S (squareToN k (L ++ [A, r]) 1 1 f R)) ∈
      foamCells k n o (ML ++ (SR' ++ B)) (ML ++ (W₂ ++ SR)) :=
    whisk_mem _ _ mlow rfl (by simp) (by simp)
  have mbig : whisk k (P ++ si ++ Q) [] (squareToN k (L ++ [A]) 1 r (1 + f) R) ∈
      foamCells k n o (P ++ (si ++ Q ++ (S' ++ B))) (P ++ (si ++ Q ++ (V₂ ++ S))) :=
    whisk_mem _ _ hQ' (by simp [ho, add_assoc]) (by simp [hS', hB, squareI, add_assoc])
      (by simp [hV₂, hS, squareN])
  have msmall : whisk k ML S (squareToN k (L ++ [A, r]) 1 1 f R) ∈
      foamCells k n o (P ++ (Q ++ si' ++ (V₂ ++ S))) (ML ++ (W₂ ++ SR)) :=
    whisk_mem _ _ hq (wS.trans (by simp)) (by simp [hML, hP, hQ, hsi', hV₂, mergeLeft, squareI])
      (by simp [hW₂, hS, hSR, squareN, splitRight])
  have mhead : whisk k (P ++ si) S (swapDown k L (.merge A r) [] (.merge (1 + f) 1) R) *
      whisk k P (Q ++ S) (squareToN k (L ++ [A + r]) 1 1 f R) ∈
      foamCells k n o (P ++ (si ++ Q ++ (V₂ ++ S))) (P ++ W₁ ++ (s ++ (Q ++ S))) := by
    refine mul_mem_cells (y := P ++ squareI (L ++ [A + r]) 1 1 f ++ Q ++ S)
      (whisk_mem _ _ hAV (wS.trans (by simp [Vertex.input]))
        (by simp [hQ, hV₂, Vertex.input]) (by simp [hsi, hQ, squareI, Vertex.output]))
      (whisk_mem _ _ hq₀ ?_ (by simp) (by simp [hW₁, hs₀, squareN]))
    rw [wordAct_append, wS, hQ,
      wordAct_mergeWord' L A r ((1 + f) :: 1 :: R) (by simp) (by omega)]
    simp
  have i₂ := (swapDown_mul_swapUp (k := k) L (.merge A r) [1] (.merge f 1) R hu hw).whisk
    (o := o) P SR (wSR.trans (by simp [Vertex.input]))
    (X := ML ++ (W₂ ++ SR)) (Y := ML ++ (W₂ ++ SR))
    (by simp [hML, hP, hW₂, mergeLeft, Vertex.input])
    (by simp [hML, hP, hW₂, mergeLeft, Vertex.input])
  have i₂' := (swapDown_mul_swapUp (k := k) L (.merge (A + r) 1) [] (.merge f 1) R hP' hw).whisk
    (o := o) [] (Q ++ SR) (wQ.trans (by simp [Vertex.input]))
    (X := P ++ W₁ ++ (Q ++ SR)) (Y := P ++ W₁ ++ (Q ++ SR))
    (by simp [hP, hW₁, Vertex.input]) (by simp [hP, hW₁, Vertex.input])
  have j₁ := (swapUp_mul_swapDown (k := k) L (.merge A (r + 1)) [] (.merge f 1) R hMA' hw).whisk
    (o := o) [] (Mr ++ SR) (wMr.trans (by simp [Vertex.input]))
    (X := W₀ ++ MA ++ (Mr ++ SR)) (Y := W₀ ++ MA ++ (Mr ++ SR))
    (by simp [hW₀, hMA, Vertex.output, add_assoc]) (by simp [hW₀, hMA, Vertex.output, add_assoc])
  have j₁' := (swapUp_mul_swapDown (k := k) (L ++ [A]) (.merge r 1) [] (.merge f 1) R hMr'
      hw).whisk
    (o := o) MA SR (wSR.trans (by simp [Vertex.input]))
    (X := MA ++ W₃ ++ (Mr ++ SR)) (Y := MA ++ W₃ ++ (Mr ++ SR))
    (by simp [hW₃, hMr, Vertex.output]) (by simp [hW₃, hMr, Vertex.output])
  have mU₁ : whisk k [] (Mr ++ SR) (swapUp k L (.merge A (r + 1)) [] (.merge f 1) R) ∈
      foamCells k n o (W₀ ++ MA ++ (Mr ++ SR)) (MA ++ W₃ ++ (Mr ++ SR)) :=
    whisk_mem _ _ (swapUp_mem L (.merge A (r + 1)) [] (.merge f 1) R hMA' hw)
      (wMr.trans (by simp [Vertex.input]))
      (by simp [hMA, hW₀, Vertex.output, add_assoc]) (by simp [hMA, hW₃, Vertex.input])
  have mU₂ : whisk k [] (Q ++ SR) (swapUp k L (.merge (A + r) 1) [] (.merge f 1) R) ∈
      foamCells k n o (W₀ ++ ML ++ SR) (P ++ W₁ ++ (Q ++ SR)) :=
    whisk_mem _ _ (swapUp_mem L (.merge (A + r) 1) [] (.merge f 1) R hP' hw)
      (wQ.trans (by simp [Vertex.input]))
      (by simp [hML, hW₀, hQ, mergeLeft, Vertex.output]) (by simp [hP, hW₁, Vertex.input])
  have mU₃ : whisk k P SR (swapUp k L (.merge A r) [1] (.merge f 1) R) ∈
      foamCells k n o (P ++ W₁ ++ (Q ++ SR)) (ML ++ (W₂ ++ SR)) :=
    whisk_mem _ _ (swapUp_mem L (.merge A r) [1] (.merge f 1) R hu hw)
      (wSR.trans (by simp [Vertex.input])) (by simp [hW₁, hQ, Vertex.output])
      (by simp [hML, hP, hW₂, mergeLeft, Vertex.input])
  have mU₄ : whisk k MA SR (swapUp k (L ++ [A]) (.merge r 1) [] (.merge f 1) R) ∈
      foamCells k n o (MA ++ W₃ ++ (Mr ++ SR)) (MR ++ (W₂ ++ SR)) :=
    whisk_mem _ _ (swapUp_mem (L ++ [A]) (.merge r 1) [] (.merge f 1) R hMr' hw)
      (wSR.trans (by simp [Vertex.input])) (by simp [hW₃, hMr, Vertex.output])
      (by simp [hMR, hMA, hW₂, mergeRight, Vertex.input])
  have a := (FoamEq.mul_left (mul_mem_cells mI mc') pf).mul_right mT
  have b := FoamEq.mul_left (mul_mem_cells (mul_mem_cells mI mc') (mul_mem_cells mlow' mR₁))
    x₁.symm
  have c := (FoamEq.mul_left mI x₄).mul_right (mul_mem_cells (mul_mem_cells mR₁ mR₂) md)
  have e := x₆.mul_right (mul_mem_cells msmall (mul_mem_cells (mul_mem_cells mL₁ mL₂)
    (mul_mem_cells mc md)))
  have g := (FoamEq.mul_left mbig sp).mul_right (mul_mem_cells mL₂ (mul_mem_cells mc md))
  have x₅' := x₅.whisk (o := o) [] [] rfl (X := P ++ W₁ ++ (s ++ (Q ++ S))) (Y := W₀ ++ ML ++ SR)
    (by simp) (by simp [hML, hP, hQ, mergeLeft])
  have j := (FoamEq.mul_left (mul_mem_cells mbig mhead) x₅'.symm).mul_right (mul_mem_cells mc md)
  simp only [rungsMerge, thickUpAt, digonSeam, mergeLeftSwapUp, mergeRightSwapUp, mergeLeft,
    mergeRight, splitRight, swapUp, swapDown, eraseZeros_nil, Vertex.word,
    Vertex.input, Vertex.output, eRung, hW₀, hW₁, hW₂, hW₃, hV₂, hP, hQ, hMA, hMr, hS, hS', hB,
    hT, hML, hMR, hSR, hSR', hs₀, hsi, hsi', ho, map_mul, map_one, whisk_whisk, List.append_nil,
    List.nil_append, List.append_assoc, List.cons_append, show f + 1 = 1 + f by omega, mul_assoc]
    at mp i₂ i₂' j₁ j₁' mI mlowL mc'' mc md mR₁ mR₂ mL₁ mL₂ mU₁ mU₂ mU₃ mU₄ a b c e g j ⊢
  have hcx := FoamEq.mul_nested mL₁ mU₃ i₂ i₂'
  have hcy := FoamEq.mul_nested mU₁ mR₂ j₁ j₁'
  have t := FoamEq.turn_square (mul_mem_cells mL₁ mL₂) mc'' mc (mul_mem_cells mR₁ mR₂) hcx hcy
    (by simpa only [mul_assoc] using mp)
  have d := (FoamEq.mul_left (mul_mem_cells mI mlowL) t).mul_right md
  simp only [mul_assoc] at d
  exact a.trans (b.trans (c.trans (d.trans (e.trans (g.trans j)))))

/-- The strand of label `1` passes the `r` thin rungs one by one, from below to above. -/
noncomputable def crossUpPassAt (k : Type u) [CommRing k] (L : List ℕ) (A : ℕ) (R : List ℕ) :
    ℕ → ℕ → FoamCell k
  | 0, _ => 1
  | r + 1, f => whisk k (eRung L (A + r) (1 + f) 1) [] (crossUpPassAt k L A R r (1 + f)) *
      whisk k [] (ladder L A r (1 + f)) (crossUpFoam k L (A + r) f 0 R)

/-- Passing the rungs back one by one is a foam. -/
theorem crossUpPassAt_mem (L : List ℕ) (A : ℕ) (R : List ℕ) : ∀ {r f : ℕ}, A + r ≤ n →
    r + f + 1 ≤ n → crossUpPassAt k L A R r f ∈ foamCells k n
      (some (eraseZeros (L ++ [A, r + f, 1] ++ R)))
      (ladder L A r (1 + f) ++ mergeWord (L ++ [A]) (r + f) 1)
      (mergeWord (L ++ [A + r]) f 1 ++ ladder L A r f)
  | 0, f, _, _ => one_mem_cells_of_eq _ (by simp [ladder])
  | r + 1, f, hA, hf => by
    have hlab : wordAct (webAct n) (ladder L A r (1 + f))
        (some (eraseZeros (L ++ [A, r + 1 + f, 1] ++ R))) =
        some (eraseZeros (L ++ [A + r, 1 + f, 1] ++ R)) := by
      have h := wordAct_ladder (n := n) (L := L) (A := A) (R := 1 :: R) (r := r) (f := 1 + f)
        (by omega)
      simpa [ladderLabels, Nat.add_assoc] using h
    rw [crossUpPassAt, crossUpFoam_right_zero]
    refine mul_mem_cells (y := eRung L (A + r) (1 + f) 1 ++
        (mergeWord (L ++ [A + r]) (1 + f) 1 ++ ladder L A r (1 + f)))
      (whisk_mem _ _ (crossUpPassAt_mem L A R (by omega) (by omega))
        (by simp [Nat.add_assoc]) (by simp [ladder, Nat.add_assoc]) (by simp))
      (whisk_mem _ _ (thickUpAt_mem L (A + r) 1 f R (by omega) (by omega)) hlab
        (by simp) (by simp [ladder, Nat.add_assoc]))

/-- **Merging a ladder, then the strand passes back**: the same as passing it rung by rung and
merging, at any label of the left upright. -/
theorem thickMerge_mul_thickUpAt (L : List ℕ) (A : ℕ) (R : List ℕ) : ∀ {r f : ℕ},
    A + r + 1 ≤ n → r + f + 2 ≤ n →
    FoamEq k n (some (eraseZeros (L ++ [A, r + 1 + f, 1] ++ R)))
      (ladder L A (r + 1) (1 + f) ++ mergeWord (L ++ [A]) (r + 1 + f) 1)
      (mergeWord (L ++ [A + r + 1]) f 1 ++ eRung L A f (r + 1))
      (whisk k [] (mergeWord (L ++ [A]) (r + 1 + f) 1) (thickMerge k L A R (r + 1) (1 + f)) *
        thickUpAt k L A (r + 1) f R)
      (crossUpPassAt k L A R (r + 1) f *
        whisk k (mergeWord (L ++ [A + r + 1]) f 1) [] (thickMerge k L A (1 :: R) (r + 1) f))
  | 0, f, _, _ => by
    simp [crossUpPassAt, thickMerge, ladder, crossUpFoam_right_zero, FoamEq.refl]
  | r + 1, f, hA, hf => by
    set o := some (eraseZeros (L ++ [A, r + 1 + 1 + f, 1] ++ R)) with ho
    have ho' : o = some (eraseZeros (L ++ [A, r + 1 + (1 + f), 1] ++ R)) := by
      rw [ho, show r + 1 + 1 + f = r + 1 + (1 + f) by omega]
    set M := mergeWord (L ++ [A + (r + 1) + 1]) f 1 with hM
    set M₁ := mergeWord (L ++ [A + (r + 1)]) (1 + f) 1 with hM₁
    set tI := eRung L (A + (r + 1)) f 1 with htI
    set top := eRung L (A + (r + 1)) (1 + f) 1 with htop
    set D := ladder L A (r + 1) (1 + f) with hD
    set D' := ladder L A (r + 1) (1 + (1 + f)) with hD'
    set K := eRung L A (1 + f) (r + 1) with hK
    set K' := eRung L A (1 + (1 + f)) (r + 1) with hK'
    set B := mergeWord (L ++ [A]) (r + 1 + 1 + f) 1 with hB
    have g' : thickUpAt k L (A + (r + 1)) 1 f R ∈
        foamCells k n (some (eraseZeros (L ++ [A + (r + 1), 1 + f, 1] ++ R))) (top ++ M₁)
          (M ++ tI) := by
      simpa [hM, htI, htop, hM₁] using
        thickUpAt_mem (k := k) (n := n) L (A + (r + 1)) 1 f R (by omega) (by omega)
    have hD₁ : wordAct (webAct n) D o =
        some (eraseZeros (L ++ [A + (r + 1), 1 + f, 1] ++ R)) := by
      have h := wordAct_ladder (n := n) (L := L) (A := A) (R := 1 :: R) (r := r + 1) (f := 1 + f)
        (by omega)
      rw [ho']
      simpa [ladderLabels, hD] using h
    have hK₁ : wordAct (webAct n) K o =
        some (eraseZeros (L ++ [A + (r + 1), 1 + f, 1] ++ R)) := by
      rw [ho', hK]
      simpa using wordAct_eRung (n := n) L A (1 + f) (r + 1) (1 :: R) (by omega)
    have hB₁ : wordAct (webAct n) B o =
        some (eraseZeros (L ++ [A, r + 1 + (1 + (1 + f))] ++ R)) := by
      rw [hB, ho, wordAct_mergeWord' (L ++ [A]) (r + 1 + 1 + f) 1 R (by simp) (by omega),
        show r + 1 + 1 + f + 1 = r + 1 + (1 + (1 + f)) by omega]
      simp
    have mM' : thickMerge k L A (1 :: R) (r + 1) (1 + f) ∈ foamCells k n o D K := by
      rw [ho']
      simpa [ladderLabels, hD, hK] using thickMerge_mem (k := k) (n := n) (L := L) (A := A)
        (R := 1 :: R) (r := r + 1) (f := 1 + f) (by omega) (by omega)
    have mL : whisk k top B (thickMerge k L A R (r + 1) (1 + (1 + f))) ∈
        foamCells k n o (top ++ (D' ++ B)) (top ++ (K' ++ B)) :=
      whisk_mem _ _ (thickMerge_mem (k := k) (n := n) (L := L) (A := A) (R := R) (r := r + 1)
        (f := 1 + (1 + f)) (by omega) (by omega))
        (hB₁.trans (by simp [ladderLabels])) (by simp [hD']) (by simp [hK'])
    have mG : whisk k [] K (thickUpAt k L (A + (r + 1)) 1 f R) ∈
        foamCells k n o (top ++ (M₁ ++ K)) (M ++ (tI ++ K)) :=
      whisk_mem _ _ g' hK₁ (by simp) (by simp)
    have mR : whisk k M [] (rungsMerge k L A (r + 1) 1 f (1 :: R)) ∈
        foamCells k n o (M ++ (tI ++ K)) (M ++ eRung L A f (r + 1 + 1)) :=
      whisk_mem _ _ (rungsMerge_mem (L := L) (A := A) (r := r + 1) (s := 1) (f := f)
        (R := 1 :: R) (by omega) (by omega)) (by simp [ho]) (by simp [htI, hK]) (by simp)
    have mP : whisk k top [] (crossUpPassAt k L A R (r + 1) (1 + f)) ∈
        foamCells k n o (top ++ (D' ++ B)) (top ++ (M₁ ++ D)) :=
      whisk_mem _ _ (crossUpPassAt_mem L A R (by omega) (by omega))
        (by simp [ho', Nat.add_assoc])
        (by rw [hD', hB, show r + 1 + 1 + f = r + 1 + (1 + f) by omega]; simp)
        (by simp [hM₁, hD])
    -- the step
    have st := rungsMerge_mul_thickUpAt (k := k) (n := n) L A (r + 1) f R (by omega) (by omega)
    rw [crossUpFoam_right_zero] at st
    have e₁ := FoamEq.mul_left mL (by simpa [ho, hM, htop, hK', hB] using st)
    -- the induction hypothesis above the lower rungs
    have ih := (thickMerge_mul_thickUpAt L A R (r := r) (f := 1 + f) (by omega) (by omega)).whisk
      (o := o) top [] ho' (X := top ++ (D' ++ B)) (Y := top ++ (M₁ ++ K))
      (by rw [hD', hB, show r + 1 + 1 + f = r + 1 + (1 + f) by omega]; simp)
      (by simp [hM₁, hK, Nat.add_assoc])
    have e₂ := ih.mul_right (mul_mem_cells mG mR)
    -- the crossing passes the merging of the lower rungs
    have ex : FoamEq k n o (top ++ M₁ ++ D) (M ++ tI ++ K)
        (whisk k [] D (thickUpAt k L (A + (r + 1)) 1 f R) *
          whisk k (M ++ tI) [] (thickMerge k L A (1 :: R) (r + 1) (1 + f)))
        (whisk k (top ++ M₁) [] (thickMerge k L A (1 :: R) (r + 1) (1 + f)) *
          whisk k [] K (thickUpAt k L (A + (r + 1)) 1 f R)) :=
      FoamEq.exchange mM' hD₁ g'
    have e₃ := (FoamEq.mul_left (by simpa using mP) ex.symm).mul_right (by simpa using mR)
    simp only [crossUpPassAt, crossUpFoam_right_zero, thickMerge, ladder, hM, hM₁, htop, htI,
      hK, hD, hD', hB, ho, map_mul, whisk_whisk, List.append_assoc, List.nil_append,
      List.append_nil, show r + 1 + (1 + f) = r + 1 + 1 + f by omega,
      show A + (r + 1) = A + r + 1 by omega, mul_assoc] at e₁ e₂ e₃ ⊢
    exact (e₁.trans e₂).trans e₃

end FoamCat
