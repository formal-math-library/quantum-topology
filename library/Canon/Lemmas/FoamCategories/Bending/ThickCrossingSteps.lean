/-
A merge of two rungs passes a thin rung of the neighbouring colour.
-/
import Canon.Lemmas.FoamCategories.Bending.DigonSeam
import Canon.Lemmas.FoamCategories.Bending.ThickCrossings
import Canon.Lemmas.FoamCategories.Foamation.GeneratorFoams

/-!
# Merged rungs past a thin rung of the neighbouring colour

The crossing of a thin rung with a thick one is built up one thin rung at a time.

* `FoamCat.digonSeam_mul_squareToI`: the pitchfork relation in the form used here.
* `FoamCat.rungsMerge_mul_thickUp`, `FoamCat.rungsMerge_mul_thickDown`: merging two rungs and
  crossing is crossing each of them and merging.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

/-- A seam crossing and a cap below a square slide below a larger square: a pitchfork. -/
theorem digonSeam_mul_squareToI (L : List ℕ) (r q : ℕ) (R : List ℕ) (h : r + q + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [r + 1 + q, 1] ++ R)))
      (mergeWord (L ++ [r + 1]) q 1 ++ (mergeWord L r 1 ++ splitRight L r 1 q))
      (squareI L 1 (r + 1) q)
      (whisk k (mergeWord (L ++ [r + 1]) q 1) [] (digonSeam k L r 1 q (1 :: R)) *
        squareToI k L 1 (r + 1) q R)
      (whisk k [] (splitRight L r 1 q) (swapUp k L (.merge r 1) [] (.merge q 1) R) *
        whisk k (mergeWord L r 1) (splitWord L r (1 + q)) (squareToI k (L ++ [r]) 1 1 q R) *
        whisk k (mergeWord L r 1 ++ splitWord (L ++ [r]) 1 (1 + q)) []
          (squareToI k L 1 r (1 + q) R) *
        whisk k [] (mergeWord L (r + 1 + q) 1) (digonSeam k L r 1 (1 + q) R)) := by
  set o := some (eraseZeros (L ++ [r + 1 + q, 1] ++ R)) with ho
  set Mr := mergeWord L r 1 with hMr
  set Mq := mergeWord (L ++ [r + 1]) q 1 with hMq
  set Mqi := mergeWord (L ++ [r, 1]) q 1 with hMqi
  set Sr := splitWord L r 1 with hSr
  set T := splitWord L (r + 1) q with hT
  have hb : wordAct (webAct n) (mergeWord L (r + 1 + q) 1) o =
      some (eraseZeros (L ++ [r + (1 + q) + 1] ++ R)) := by
    simpa [ho, add_assoc] using wordAct_mergeWord (n := n) L (r + 1 + q) 1 R (by omega)
  have hT' : wordAct (webAct n) T o = some (eraseZeros (L ++ [r + 1, q, 1] ++ R)) := by
    simpa [ho, hT] using wordAct_splitWord (n := n) L (r + 1) q (1 :: R)
  have hSL : wordAct (webAct n) (splitLeft L r 1 q) o =
      some (eraseZeros (L ++ [r, 1, q, 1] ++ R)) := by
    simpa [ho] using wordAct_splitLeft (n := n) L r 1 q (1 :: R)
  have hSR : wordAct (webAct n) (splitRight L r 1 q) o =
      some (eraseZeros (L ++ [r, 1, q, 1] ++ R)) := by
    simpa [ho] using wordAct_splitRight (n := n) L r 1 q (1 :: R)
  have hN : wordAct (webAct n) (squareN L 1 (r + 1) q) o =
      some (eraseZeros (L ++ [r + 1, 1 + q] ++ R)) := by
    rw [squareN, wordAct_append, ← hT, hT',
      wordAct_mergeWord' (L ++ [r + 1]) q 1 R (by simp) (by omega)]
    simp [add_comm q 1]
  have hS' : wordAct (webAct n) (splitWord L r (1 + q)) o =
      some (eraseZeros (L ++ [r, 1 + q, 1] ++ R)) := by
    simpa [ho, add_assoc] using wordAct_splitWord (n := n) L r (1 + q) (1 :: R)
  -- the pitchfork relation
  have a₁ : placed k Mqi L (.assoc r 1 q) (1 :: R) [] ∈ foamCells k n o (Mqi ++ Sr ++ T)
      (Mqi ++ splitRight L r 1 q) :=
    placed_mem _ _ (pieceCell_assoc_mem L r 1 q (1 :: R)) (by simp [ho])
      (by simp [hSr, hT, splitLeft]) (by simp)
  have a₂ : whisk k [] (splitWord L r (1 + q)) (squareToI k (L ++ [r]) 1 1 q R) ∈
      foamCells k n o (Mqi ++ splitRight L r 1 q)
        (squareI (L ++ [r]) 1 1 q ++ splitWord L r (1 + q)) :=
    whisk_mem _ _ (squareToI_mem (L ++ [r]) 1 1 q R (by omega)) (hS'.trans (by simp))
      (by simp [hMqi, squareN, splitRight]) (by simp)
  have a₃ : whisk k (splitWord (L ++ [r]) 1 (q + 1)) [] (squareToI k L 1 r (1 + q) R) ∈
      foamCells k n o (squareI (L ++ [r]) 1 1 q ++ splitWord L r (1 + q))
        (splitWord (L ++ [r]) 1 (q + 1) ++ splitWord L r (1 + q + 1) ++
          mergeWord L (r + 1 + q) 1) :=
    whisk_mem _ _ (squareToI_mem L 1 r (1 + q) R (by omega)) (by simp [ho, add_assoc])
      (by simp [squareI, squareN, add_comm q 1])
      (by simp [squareI, add_assoc, add_comm q 1])
  have b₁ : placed k [] L (.interchangeInv (.split r 1) [] (.merge q 1)) R T ∈
      foamCells k n o (Mqi ++ Sr ++ T) (Sr ++ squareN L 1 (r + 1) q) := by
    have m := swapUp_mem (k := k) (n := n) L (.split r 1) [] (.merge q 1) R
      (by simp [Vertex.input]; omega) (by simp [Vertex.input]; omega)
    exact whisk_mem _ _ m (hT'.trans (by simp [Vertex.input]))
      (by simp [hMqi, hSr, Vertex.output]) (by simp [hSr, hT, squareN, Vertex.input])
  have b₂ : whisk k Sr [] (squareToI k L 1 (r + 1) q R) ∈
      foamCells k n o (Sr ++ squareN L 1 (r + 1) q) (Sr ++ squareI L 1 (r + 1) q) :=
    whisk_mem _ _ (squareToI_mem L 1 (r + 1) q R (by omega)) (by simp [ho]) (by simp) (by simp)
  have b₃ : placed k [] L (.assoc r 1 (q + 1)) R (mergeWord L (r + 1 + q) 1) ∈
      foamCells k n o (Sr ++ squareI L 1 (r + 1) q)
        (splitWord (L ++ [r]) 1 (q + 1) ++ splitWord L r (1 + q + 1) ++
          mergeWord L (r + 1 + q) 1) :=
    placed_mem _ _ (pieceCell_assoc_mem L r 1 (q + 1) R)
      (hb.trans (by simp [add_assoc, add_comm q 1]))
      (by simp [hSr, splitLeft, squareI, add_comm q 1]) (by simp [splitRight, add_assoc])
  have P : FoamEq k n o (Mqi ++ Sr ++ T)
      (splitWord (L ++ [r]) 1 (q + 1) ++ splitWord L r (1 + q + 1) ++ mergeWord L (r + 1 + q) 1)
      (placed k Mqi L (.assoc r 1 q) (1 :: R) [] *
        whisk k [] (splitWord L r (1 + q)) (squareToI k (L ++ [r]) 1 1 q R) *
        whisk k (splitWord (L ++ [r]) 1 (q + 1)) [] (squareToI k L 1 r (1 + q) R))
      (placed k [] L (.interchangeInv (.split r 1) [] (.merge q 1)) R T *
        whisk k Sr [] (squareToI k L 1 (r + 1) q R) *
        placed k [] L (.assoc r 1 (q + 1)) R (mergeWord L (r + 1 + q) 1)) :=
    FoamEq.of_rel_sub (.inr (.inr ⟨L, r, 1, q, 1, R, rfl, .inl ⟨rfl, rfl, rfl⟩⟩))
      (mul_mem_cells (mul_mem_cells a₁ a₂) a₃) (mul_mem_cells (mul_mem_cells b₁ b₂) b₃)
  have c₁ : whisk k Mqi [] (pieceCell k L (.coassoc r 1 q) (1 :: R)) ∈ foamCells k n o
      (Mqi ++ splitRight L r 1 q) (Mqi ++ Sr ++ T) :=
    whisk_mem _ _ (pieceCell_coassoc_mem L r 1 q (1 :: R)) (by simp [ho]) (by simp)
      (by simp [hSr, hT, splitLeft])
  have c₂ : whisk k [] (mergeWord L (r + 1 + q) 1) (pieceCell k L (.coassoc r 1 (q + 1)) R) ∈
      foamCells k n o
        (splitWord (L ++ [r]) 1 (q + 1) ++ splitWord L r (1 + q + 1) ++ mergeWord L (r + 1 + q) 1)
        (Sr ++ squareI L 1 (r + 1) q) :=
    whisk_mem _ _ (pieceCell_coassoc_mem L r 1 (q + 1) R)
      (hb.trans (by simp [add_assoc, add_comm q 1])) (by simp [splitRight, add_assoc])
      (by simp [hSr, splitLeft, squareI, add_comm q 1])
  have i₁ := (coassoc_mul_assoc (k := k) (n := n) L r 1 q (1 :: R) (by omega)).whisk
    (o := o) Mqi [] (by simp [ho]) (X := Mqi ++ splitRight L r 1 q) (Y := Mqi ++ splitRight L r 1 q)
    (by simp) (by simp)
  have i₂ := (assoc_mul_coassoc (k := k) (n := n) L r 1 (q + 1) R (by omega)).whisk
    (o := o) [] (mergeWord L (r + 1 + q) 1) (hb.trans (by simp [add_assoc, add_comm q 1]))
    (X := Sr ++ squareI L 1 (r + 1) q) (Y := Sr ++ squareI L 1 (r + 1) q)
    (by simp [hSr, splitLeft, squareI, add_comm q 1])
    (by simp [hSr, splitLeft, squareI, add_comm q 1])
  have t₁ := (i₁.mul_right (mul_mem_cells (mul_mem_cells a₂ a₃) c₂)).symm
  have t₂ := FoamEq.mul_left c₁ (P.mul_right c₂)
  have t₃ := FoamEq.mul_left c₁ (FoamEq.mul_left (mul_mem_cells b₁ b₂) i₂)
  -- the core, placed below the merge
  have core : FoamEq k n o (Mqi ++ splitRight L r 1 q) (Sr ++ squareI L 1 (r + 1) q)
      (whisk k [] (splitWord L r (1 + q)) (squareToI k (L ++ [r]) 1 1 q R) *
        whisk k (splitWord (L ++ [r]) 1 (q + 1)) [] (squareToI k L 1 r (1 + q) R) *
        whisk k [] (mergeWord L (r + 1 + q) 1) (pieceCell k L (.coassoc r 1 (q + 1)) R))
      (whisk k Mqi [] (pieceCell k L (.coassoc r 1 q) (1 :: R)) *
        placed k [] L (.interchangeInv (.split r 1) [] (.merge q 1)) R T *
        whisk k Sr [] (squareToI k L 1 (r + 1) q R)) := by
    simp only [placed, map_mul, map_one, mul_assoc, one_mul, mul_one] at t₁ t₂ t₃ ⊢
    exact t₁.trans (t₂.trans t₃)
  have hMM : (Vertex.merge r 1).input.sum ≤ n := by simp [Vertex.input]; omega
  have hMq1 : (Vertex.merge q 1).input.sum ≤ n := by simp [Vertex.input]; omega
  have mMM : swapUp k L (.merge r 1) [] (.merge q 1) R ∈
      foamCells k n (some (eraseZeros (L ++ [r, 1, q, 1] ++ R))) (Mq ++ Mr) (Mr ++ Mqi) := by
    simpa [hMq, hMr, hMqi, Vertex.input, Vertex.output] using
      swapUp_mem (k := k) (n := n) L (.merge r 1) [] (.merge q 1) R hMM hMq1
  have mcap : pieceCell k L (.cap r 1) ((1 + q) :: R) ∈
      foamCells k n (some (eraseZeros (L ++ [r + 1, 1 + q] ++ R))) (Mr ++ Sr) [] := by
    simpa [hMr, hSr] using pieceCell_cap_mem (k := k) (n := n) L r 1 ((1 + q) :: R) (by omega)
  have mco : pieceCell k L (.coassoc r 1 q) (1 :: R) ∈
      foamCells k n o (splitRight L r 1 q) (splitLeft L r 1 q) := by
    simpa [ho] using pieceCell_coassoc_mem (k := k) (n := n) L r 1 q (1 :: R)
  have mBB : squareToI k L 1 (r + 1) q R ∈
      foamCells k n o (squareN L 1 (r + 1) q) (squareI L 1 (r + 1) q) :=
    squareToI_mem L 1 (r + 1) q R (by omega)
  have x₁ : FoamEq k n o (Mq ++ Mr ++ splitRight L r 1 q) (Mr ++ Mqi ++ splitLeft L r 1 q)
      (whisk k [] (splitRight L r 1 q) (swapUp k L (.merge r 1) [] (.merge q 1) R) *
        whisk k (Mr ++ Mqi) [] (pieceCell k L (.coassoc r 1 q) (1 :: R)))
      (whisk k (Mq ++ Mr) [] (pieceCell k L (.coassoc r 1 q) (1 :: R)) *
        whisk k [] (splitLeft L r 1 q) (swapUp k L (.merge r 1) [] (.merge q 1) R)) :=
    FoamEq.exchange mco hSR mMM
  have x₂ : FoamEq k n o (Mr ++ Sr ++ squareN L 1 (r + 1) q) ([] ++ squareI L 1 (r + 1) q)
      (whisk k [] (squareN L 1 (r + 1) q) (pieceCell k L (.cap r 1) ((1 + q) :: R)) *
        whisk k [] [] (squareToI k L 1 (r + 1) q R))
      (whisk k (Mr ++ Sr) [] (squareToI k L 1 (r + 1) q R) *
        whisk k [] (squareI L 1 (r + 1) q) (pieceCell k L (.cap r 1) ((1 + q) :: R))) :=
    FoamEq.exchange mBB hN mcap
  have x₃ := FoamEq.whisk (o := o) [] T
    (cap_passes_right (k := k) (n := n) L [] r 1 R (w := .merge q 1) (by omega) hMq1)
    (hT'.trans (by simp [Vertex.input]))
    (X := Mq ++ Mr ++ splitLeft L r 1 q) (Y := squareN L 1 (r + 1) q)
    (by simp [hMq, hMr, hT, splitLeft]) (by simp [hT, squareN])
  have m₁ : whisk k [] (splitRight L r 1 q) (swapUp k L (.merge r 1) [] (.merge q 1) R) ∈
      foamCells k n o (Mq ++ Mr ++ splitRight L r 1 q) (Mr ++ (Mqi ++ splitRight L r 1 q)) :=
    whisk_mem _ _ mMM hSR (by simp) (by simp)
  have m₂ : whisk k [] (squareI L 1 (r + 1) q) (pieceCell k L (.cap r 1) ((1 + q) :: R)) ∈
      foamCells k n o (Mr ++ (Sr ++ squareI L 1 (r + 1) q)) (squareI L 1 (r + 1) q) := by
    refine whisk_mem _ _ mcap ?_ (by simp) (by simp)
    rw [squareI, wordAct_append, hb,
      wordAct_splitWord' L (r + 1) (1 + q) R (by simp [add_assoc, add_comm q 1])]
  have m₃ : whisk k (Mr ++ Mqi) [] (pieceCell k L (.coassoc r 1 q) (1 :: R)) ∈
      foamCells k n o (Mr ++ Mqi ++ splitRight L r 1 q) (Mr ++ Mqi ++ splitLeft L r 1 q) :=
    whisk_mem _ _ mco (by simp) (by simp) (by simp)
  have m₄ : whisk k Mr T (swapUp k L (.split r 1) [] (.merge q 1) R) ∈
      foamCells k n o (Mr ++ Mqi ++ splitLeft L r 1 q) (Mr ++ Sr ++ squareN L 1 (r + 1) q) :=
    whisk_mem _ _ (swapUp_mem (k := k) (n := n) L (.split r 1) [] (.merge q 1) R
        (by simp [Vertex.input]; omega) hMq1) (hT'.trans (by simp [Vertex.input]))
      (by simp [hMqi, hT, splitLeft, Vertex.output]) (by simp [hSr, hT, squareN, Vertex.input])
  have m₅ : whisk k (Mr ++ Sr) [] (squareToI k L 1 (r + 1) q R) ∈
      foamCells k n o (Mr ++ Sr ++ squareN L 1 (r + 1) q)
        (Mr ++ (Sr ++ squareI L 1 (r + 1) q)) :=
    whisk_mem _ _ mBB (by simp) (by simp) (by simp)
  have m₆ : whisk k (Mq ++ Mr) [] (pieceCell k L (.coassoc r 1 q) (1 :: R)) ∈
      foamCells k n o (Mq ++ Mr ++ splitRight L r 1 q) (Mq ++ Mr ++ splitLeft L r 1 q) :=
    whisk_mem _ _ mco (by simp) (by simp) (by simp)
  have m₇ : whisk k [] (splitLeft L r 1 q) (swapUp k L (.merge r 1) [] (.merge q 1) R) ∈
      foamCells k n o (Mq ++ Mr ++ splitLeft L r 1 q) (Mr ++ Mqi ++ splitLeft L r 1 q) :=
    whisk_mem _ _ mMM hSL (by simp) (by simp)
  have coreM := core.whisk Mr [] rfl (X := Mr ++ (Mqi ++ splitRight L r 1 q))
    (Y := Mr ++ (Sr ++ squareI L 1 (r + 1) q)) (by simp) (by simp)
  have s₁ := (FoamEq.mul_left m₁ coreM).mul_right m₂
  have s₂ := (x₁.mul_right (mul_mem_cells m₄ m₅)).mul_right m₂
  have s₃ := FoamEq.mul_left (mul_mem_cells (mul_mem_cells m₆ m₇) m₄) x₂.symm
  have s₄ := (FoamEq.mul_left m₆ x₃.symm).mul_right mBB
  simp only [digonSeam, digonSwapUp, placed, swapUp, eraseZeros_nil, Vertex.word_merge,
    Vertex.input, Vertex.output, splitLeft, splitRight, squareI, squareN, hMr, hMq, hMqi, hSr, hT,
    ho, map_mul, whisk_whisk, whisk_nil, List.append_nil, List.nil_append,
    List.append_assoc, List.cons_append, add_comm q 1, mul_assoc, mul_one]
    at s₁ s₂ s₃ s₄ ⊢
  exact (s₁.trans (s₂.trans (s₃.trans s₄))).symm

/-- Merging two rungs of the left colour, then the rung of the right colour passes: the same as
passing it by each of them and merging. -/
theorem rungsMerge_mul_thickDown (L : List ℕ) (r q c : ℕ) (R : List ℕ) (hc : c + 1 ≤ n)
    (hq : r + q + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [r + 1 + q, c + 1] ++ R)))
      (eRung (L ++ [r + 1]) q c 1 ++ (eRung L r q 1 ++ eRung L 0 (1 + q) r))
      (eRung L 0 (1 + q) (r + 1) ++ eRung L (r + 1 + q) c 1)
      (whisk k (eRung (L ++ [r + 1]) q c 1) [] (rungsMerge k L 0 r 1 q ((c + 1) :: R)) *
        thickDown k L (r + 1) q c R)
      (whisk k [] (eRung L 0 (1 + q) r) (crossDownFoam k L r q c R) *
        whisk k (eRung L r (1 + q) 1) [] (thickDown k L r (1 + q) c R) *
        whisk k [] (eRung L (r + 1 + q) c 1) (rungsMerge k L 0 r 1 (1 + q) (c :: R))) := by
  set o := some (eraseZeros (L ++ [r + 1 + q, c + 1] ++ R)) with ho
  set Mq := mergeWord (L ++ [r + 1]) q 1 with hMq
  set Mqi := mergeWord (L ++ [r, 1]) q 1 with hMqi
  set Mr := mergeWord L r 1 with hMr
  set S₁ := splitWord (L ++ [r + 1, q]) 1 c with hS₁
  set S₂ := splitWord (L ++ [r + 1 + q]) 1 c with hS₂
  set S₃ := splitWord L r (1 + q) with hS₃
  set B := mergeWord L (r + 1 + q) 1 with hB
  simp only [eRung_empty]
  have hw : (Vertex.split 1 c).input.sum ≤ n := by simp [Vertex.input]; omega
  have hS₂' : wordAct (webAct n) S₂ o = some (eraseZeros (L ++ [r + 1 + q, 1] ++ c :: R)) := by
    rw [hS₂, ho, wordAct_splitWord' (L ++ [r + 1 + q]) 1 c R (by simp [add_comm 1 c])]
    simp
  have hB' : wordAct (webAct n) (B ++ S₂) o =
      some (eraseZeros (L ++ [r + 1 + (1 + q)] ++ c :: R)) := by
    rw [wordAct_append, hS₂', hB, wordAct_mergeWord L (r + 1 + q) 1 (c :: R) (by omega)]
    simp [add_assoc, add_comm q 1]
  have hS₃' : wordAct (webAct n) S₃ o =
      some (eraseZeros (L ++ [r, 1 + q, c + 1] ++ R)) := by
    simpa [ho, hS₃, add_assoc] using wordAct_splitWord (n := n) L r (1 + q) ((c + 1) :: R)
  have hS₃₁ : wordAct (webAct n) (splitWord (L ++ [r, 1 + q]) 1 c ++ S₃) o =
      some (eraseZeros (L ++ [r, 1 + q, 1, c] ++ R)) := by
    rw [wordAct_append, hS₃', wordAct_splitWord' (L ++ [r, 1 + q]) 1 c R (by simp [add_comm 1 c])]
    simp
  -- the merge of the two rungs
  have z₁ := (rungsMerge_zero (k := k) (n := n) L r 1 q ((c + 1) :: R) (by omega)).whisk
    (o := o) (eRung (L ++ [r + 1]) q c 1) [] (by simp [ho])
    (X := eRung (L ++ [r + 1]) q c 1 ++ (Mr ++ splitRight L r 1 q))
    (Y := Mq ++ S₁ ++ splitWord L (r + 1) q)
    (by simp [eRung, hMr, splitRight]) (by simp [eRung, hMq, hS₁])
  have z₂ := (rungsMerge_zero (k := k) (n := n) L r 1 (1 + q) (c :: R) (by omega)).whisk
    (o := o) [] (B ++ S₂) hB'
    (X := Mr ++ splitRight L r 1 (1 + q) ++ (B ++ S₂)) (Y := squareI L 1 (r + 1) q ++ S₂)
    (by simp [eRung, hMr, splitRight]) (by simp [squareI, hB])
  have t₁ := thickDown_mem (k := k) (n := n) L q (r + 1) c R hc (by omega)
  have t₂ := thickDown_mem (k := k) (n := n) L (1 + q) r c R hc (by omega)
  have g₁ := crossDownFoam_mem (k := k) (n := n) L r q c R (by omega) (by omega)
  have mT₁ : thickDown k L (r + 1) q c R ∈ foamCells k n o
      (Mq ++ S₁ ++ splitWord L (r + 1) q) (squareI L 1 (r + 1) q ++ S₂) := by
    simpa [ho, eRung, hMq, hS₁, squareI, hB, hS₂] using t₁
  have mC : whisk k [] S₃ (crossDownFoam k L r q c R) ∈ foamCells k n o
      (Mq ++ S₁ ++ (Mr ++ splitRight L r 1 q))
      (eRung L r (1 + q) 1 ++ (eRung (L ++ [r]) (1 + q) c 1 ++ S₃)) := by
    refine whisk_mem _ _ g₁ ?_ (by simp [downWeb, eRung, hMq, hS₁, hMr, hS₃, splitRight])
      (by simp [upWeb, eRung, add_comm q 1])
    rw [hS₃']
    simp [add_comm q 1]
  have mT₂ : whisk k (eRung L r (1 + q) 1) [] (thickDown k L r (1 + q) c R) ∈ foamCells k n o
      (eRung L r (1 + q) 1 ++ (eRung (L ++ [r]) (1 + q) c 1 ++ S₃))
      (Mr ++ splitRight L r 1 (1 + q) ++ (B ++ S₂)) :=
    whisk_mem _ _ t₂ (by simp [ho, add_assoc]) (by simp [hS₃])
      (by simp [eRung, hMr, hB, hS₂, splitRight, add_assoc])
  have l₁ := z₁.mul_right mT₁
  have r₁ := FoamEq.mul_left (mul_mem_cells mC mT₂) z₂
  -- the seam crossing and the cap pass the split of the right colour
  have dp := FoamEq.whisk (o := o) Mq []
    (digonSeam_passes_right (k := k) (n := n) L r 1 q [] (.split 1 c) R (by omega) hw)
    (by simp [ho, Vertex.input, add_comm 1 c])
    (X := Mq ++ S₁ ++ (Mr ++ splitRight L r 1 q)) (Y := squareN L 1 (r + 1) q ++ S₂)
    (by simp [hS₁, hMr]) (by simp [squareN, hMq, hS₂])
  have mBB : whisk k [] S₂ (squareToI k L 1 (r + 1) q (c :: R)) ∈ foamCells k n o
      (squareN L 1 (r + 1) q ++ S₂) (squareI L 1 (r + 1) q ++ S₂) :=
    whisk_mem _ _ (squareToI_mem L 1 (r + 1) q (c :: R) (by omega)) hS₂' (by simp) (by simp)
  have l₂ := dp.mul_right mBB
  -- the squares
  have pf := (digonSeam_mul_squareToI (k := k) (n := n) L r q (c :: R) hq).whisk
    (o := o) [] S₂ hS₂'
    (X := Mq ++ (Mr ++ splitRight L r 1 q) ++ S₂) (Y := squareI L 1 (r + 1) q ++ S₂)
    (by simp [hMq, hMr]) (by simp)
  have u₁ := swapUp_mem (k := k) (n := n) L (.merge r 1) [q] (.split 1 c) R
    (by simp [Vertex.input]; omega) hw
  have u₂ := swapUp_mem (k := k) (n := n) L (.merge r 1) [] (.merge q 1) (c :: R)
    (by simp [Vertex.input]; omega) (by simp [Vertex.input]; omega)
  have u₃ := swapUp_mem (k := k) (n := n) (L ++ [r]) (.split 1 q) [] (.split 1 c) R
    (by simp [Vertex.input]; omega) hw
  have u₄ := swapUp_mem (k := k) (n := n) L (.split r (1 + q)) [] (.split 1 c) R
    (by simp [Vertex.input]; omega) hw
  have hSR : wordAct (webAct n) (splitRight L r 1 q) o =
      some (eraseZeros (L ++ [r, 1, q, c + 1] ++ R)) := by
    simpa [ho] using wordAct_splitRight (n := n) L r 1 q ((c + 1) :: R)
  have mU₁ : whisk k Mq (splitRight L r 1 q) (swapUp k L (.merge r 1) [q] (.split 1 c) R) ∈
      foamCells k n o (Mq ++ S₁ ++ (Mr ++ splitRight L r 1 q))
        (Mq ++ Mr ++ (splitWord (L ++ [r, 1, q]) 1 c ++ splitRight L r 1 q)) :=
    whisk_mem _ _ u₁ (hSR.trans (by simp [Vertex.input, add_comm 1 c]))
      (by simp [hS₁, hMr, Vertex.output]) (by simp [hMr, Vertex.input])
  have mU₃ : whisk k (Mq ++ Mr) S₃ (swapUp k (L ++ [r]) (.split 1 q) [] (.split 1 c) R) ∈
      foamCells k n o (Mq ++ Mr ++ (splitWord (L ++ [r, 1, q]) 1 c ++ splitRight L r 1 q))
        (Mq ++ (Mr ++ splitWord (L ++ [r]) 1 q) ++
          (splitWord (L ++ [r, 1 + q]) 1 c ++ S₃)) :=
    whisk_mem _ _ u₃ (hS₃'.trans (by simp [Vertex.input, add_comm 1 c]))
      (by simp [hS₃, splitRight, Vertex.output]) (by simp [Vertex.input])
  -- the exchange of the two merges commutes with that of the two splits
  have hmid : wordAct (webAct n) (splitWord (L ++ [r, 1, q]) 1 c ++ splitRight L r 1 q) o =
      some (eraseZeros (L ++ [r, 1, q, 1, c] ++ R)) := by
    rw [wordAct_append, hSR, wordAct_splitWord' (L ++ [r, 1, q]) 1 c R (by simp [add_comm 1 c])]
    simp
  have low₃ : whisk k [] S₃ (swapUp k (L ++ [r]) (.split 1 q) [] (.split 1 c) R) ∈
      foamCells k n o (splitWord (L ++ [r, 1, q]) 1 c ++ splitRight L r 1 q)
        (splitWord (L ++ [r]) 1 q ++ (splitWord (L ++ [r, 1 + q]) 1 c ++ S₃)) :=
    whisk_mem _ _ u₃ (hS₃'.trans (by simp [Vertex.input, add_comm 1 c]))
      (by simp [hS₃, splitRight, Vertex.output]) (by simp [Vertex.input])
  have top₂ : swapUp k L (.merge r 1) [] (.merge q 1) (c :: R) ∈
      foamCells k n (some (eraseZeros (L ++ [r, 1, q, 1, c] ++ R))) (Mq ++ Mr) (Mr ++ Mqi) := by
    simpa [hMq, hMr, hMqi, Vertex.input, Vertex.output] using u₂
  have x₁ : FoamEq k n o
      (Mq ++ Mr ++ (splitWord (L ++ [r, 1, q]) 1 c ++ splitRight L r 1 q))
      (Mr ++ Mqi ++ (splitWord (L ++ [r]) 1 q ++ (splitWord (L ++ [r, 1 + q]) 1 c ++ S₃)))
      (whisk k [] (splitWord (L ++ [r, 1, q]) 1 c ++ splitRight L r 1 q)
          (swapUp k L (.merge r 1) [] (.merge q 1) (c :: R)) *
        whisk k (Mr ++ Mqi) [] (whisk k [] S₃
          (swapUp k (L ++ [r]) (.split 1 q) [] (.split 1 c) R)))
      (whisk k (Mq ++ Mr) [] (whisk k [] S₃
          (swapUp k (L ++ [r]) (.split 1 q) [] (.split 1 c) R)) *
        whisk k [] (splitWord (L ++ [r]) 1 q ++ (splitWord (L ++ [r, 1 + q]) 1 c ++ S₃))
          (swapUp k L (.merge r 1) [] (.merge q 1) (c :: R))) :=
    FoamEq.exchange low₃ hmid top₂
  -- the lowest exchange commutes with both
  have low₄ : swapUp k L (.split r (1 + q)) [] (.split 1 c) R ∈ foamCells k n o
      (splitWord (L ++ [r, 1 + q]) 1 c ++ S₃) (S₃ ++ S₂) := by
    simpa [ho, hS₃, hS₂, Vertex.input, Vertex.output, add_comm 1 c, add_assoc] using u₄
  have top₄ : whisk k [] (splitWord (L ++ [r]) 1 q)
        (swapUp k L (.merge r 1) [] (.merge q 1) (c :: R)) *
      whisk k Mr [] (squareToI k (L ++ [r]) 1 1 q (c :: R)) ∈
      foamCells k n (some (eraseZeros (L ++ [r, 1 + q, 1, c] ++ R)))
        (Mq ++ (Mr ++ splitWord (L ++ [r]) 1 q)) (Mr ++ squareI (L ++ [r]) 1 1 q) := by
    refine mul_mem_cells (y := Mr ++ squareN (L ++ [r]) 1 1 q)
      (whisk_mem _ _ top₂ ((wordAct_splitWord' (L ++ [r]) 1 q (1 :: c :: R) (by simp)).trans
        (by simp)) (by simp) (by simp [hMqi, squareN])) ?_
    exact whisk_mem _ _ (squareToI_mem (L ++ [r]) 1 1 q (c :: R) (by omega)) (by simp) (by simp)
      (by simp)
  have x₂ : FoamEq k n o
      (Mq ++ (Mr ++ splitWord (L ++ [r]) 1 q) ++ (splitWord (L ++ [r, 1 + q]) 1 c ++ S₃))
      (Mr ++ squareI (L ++ [r]) 1 1 q ++ (S₃ ++ S₂))
      (whisk k [] (splitWord (L ++ [r, 1 + q]) 1 c ++ S₃)
          (whisk k [] (splitWord (L ++ [r]) 1 q)
              (swapUp k L (.merge r 1) [] (.merge q 1) (c :: R)) *
            whisk k Mr [] (squareToI k (L ++ [r]) 1 1 q (c :: R))) *
        whisk k (Mr ++ squareI (L ++ [r]) 1 1 q) []
          (swapUp k L (.split r (1 + q)) [] (.split 1 c) R))
      (whisk k (Mq ++ (Mr ++ splitWord (L ++ [r]) 1 q)) []
          (swapUp k L (.split r (1 + q)) [] (.split 1 c) R) *
        whisk k [] (S₃ ++ S₂)
          (whisk k [] (splitWord (L ++ [r]) 1 q)
              (swapUp k L (.merge r 1) [] (.merge q 1) (c :: R)) *
            whisk k Mr [] (squareToI k (L ++ [r]) 1 1 q (c :: R)))) :=
    FoamEq.exchange low₄ hS₃₁ top₄
  have mU₄ : whisk k (Mq ++ (Mr ++ splitWord (L ++ [r]) 1 q)) []
      (swapUp k L (.split r (1 + q)) [] (.split 1 c) R) ∈ foamCells k n o
        (Mq ++ (Mr ++ splitWord (L ++ [r]) 1 q) ++ (splitWord (L ++ [r, 1 + q]) 1 c ++ S₃))
        (Mq ++ (Mr ++ splitRight L r 1 q) ++ S₂) :=
    whisk_mem _ _ low₄ rfl (by simp) (by simp [hS₃, splitRight])
  have mSq : whisk k [] (splitWord (L ++ [r, 1 + q]) 1 c ++ S₃)
      (whisk k Mr [] (squareToI k (L ++ [r]) 1 1 q (c :: R))) ∈ foamCells k n o
      (Mr ++ Mqi ++ (splitWord (L ++ [r]) 1 q ++ (splitWord (L ++ [r, 1 + q]) 1 c ++ S₃)))
      (Mr ++ squareI (L ++ [r]) 1 1 q ++ (splitWord (L ++ [r, 1 + q]) 1 c ++ S₃)) := by
    have m : whisk k Mr [] (squareToI k (L ++ [r]) 1 1 q (c :: R)) ∈
        foamCells k n (some (eraseZeros (L ++ [r, 1 + q, 1, c] ++ R)))
          (Mr ++ squareN (L ++ [r]) 1 1 q) (Mr ++ squareI (L ++ [r]) 1 1 q) :=
      whisk_mem _ _ (squareToI_mem (L ++ [r]) 1 1 q (c :: R) (by omega)) (by simp) (by simp)
        (by simp)
    exact whisk_mem _ _ m hS₃₁ (by simp [hMqi, squareN]) (by simp)
  have mU₄' : whisk k (Mr ++ squareI (L ++ [r]) 1 1 q) []
      (swapUp k L (.split r (1 + q)) [] (.split 1 c) R) ∈ foamCells k n o
        (Mr ++ squareI (L ++ [r]) 1 1 q ++ (splitWord (L ++ [r, 1 + q]) 1 c ++ S₃))
        (Mr ++ squareI (L ++ [r]) 1 1 q ++ (S₃ ++ S₂)) :=
    whisk_mem _ _ low₄ rfl (by simp) (by simp)
  have mBig : whisk k (Mr ++ splitWord (L ++ [r]) 1 (1 + q)) S₂
      (squareToI k L 1 r (1 + q) (c :: R)) ∈ foamCells k n o
      (Mr ++ squareI (L ++ [r]) 1 1 q ++ (S₃ ++ S₂))
      (Mr ++ splitRight L r 1 (1 + q) ++ (B ++ S₂)) :=
    whisk_mem _ _ (squareToI_mem L 1 r (1 + q) (c :: R) (by omega))
      (hS₂'.trans (by simp [add_assoc]))
      (by simp [hS₃, squareI, squareN])
      (by simp [hB, squareI, splitRight, add_assoc])
  have mD : whisk k [] (B ++ S₂) (digonSeam k L r 1 (1 + q) (c :: R)) ∈ foamCells k n o
      (Mr ++ splitRight L r 1 (1 + q) ++ (B ++ S₂)) (squareI L 1 (r + 1) q ++ S₂) :=
    whisk_mem _ _ (digonSeam_mem L r 1 (1 + q) (c :: R) (by omega)) hB' (by simp [hMr])
      (by simp [squareI, hB])
  have r₂ := FoamEq.mul_left mU₁
    (x₁.mul_right (mul_mem_cells (mul_mem_cells (mul_mem_cells mSq mU₄') mBig) mD))
  have r₃ := FoamEq.mul_left (mul_mem_cells mU₁ mU₃) (x₂.mul_right (mul_mem_cells mBig mD))
  have r₄ := FoamEq.mul_left (mul_mem_cells (mul_mem_cells mU₁ mU₃) mU₄) pf
  simp only [crossDownFoam, thickDown, eRung, placed, swapUp, splitRightSwapUp, splitRight,
    squareI, digonSeam, eraseZeros_nil, Vertex.word_split,
    Vertex.input, Vertex.output, hMq, hMqi, hMr, hS₁, hS₂, hS₃, hB, ho, map_mul, whisk_whisk,
    List.append_nil, List.nil_append, List.append_assoc, List.cons_append, add_comm q 1,
    add_comm 1 c, add_assoc, mul_assoc] at l₁ l₂ r₁ r₂ r₃ r₄ ⊢
  exact l₁.trans (l₂.trans ((r₁.trans (r₂.trans (r₃.trans r₄.symm))).symm))

/-- Merging two rungs of the right colour, then the rung of the left colour passes: the same as
passing it by each of them and merging. -/
theorem rungsMerge_mul_thickUp (L : List ℕ) (p r e : ℕ) (R : List ℕ) (hp : p + 1 ≤ n)
    (hr : r + 2 ≤ n) (he : r + 1 + e ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [p, 1, r + 1 + e] ++ R)))
      (eRung L p (r + 1) 1 ++ (eRung (L ++ [p]) (1 + r) e 1 ++ eRung (L ++ [p]) 1 (1 + e) r))
      (eRung (L ++ [p + 1]) 0 e (r + 1) ++ eRung L p 0 1)
      (whisk k (eRung L p (r + 1) 1) [] (rungsMerge k (L ++ [p]) 1 r 1 e R) *
        thickUp k L p (r + 1) e R)
      (whisk k [] (eRung (L ++ [p]) 1 (1 + e) r) (crossUpFoam k L p r e R) *
        whisk k (eRung (L ++ [p + 1]) r e 1) [] (thickUp k L p r (1 + e) R) *
        whisk k [] (eRung L p 0 1) (rungsMerge k (L ++ [p + 1]) 0 r 1 e R)) := by
  set o := some (eraseZeros (L ++ [p, 1, r + 1 + e] ++ R)) with ho
  set o₁ := some (eraseZeros (L ++ [p, 1, r, 1, e] ++ R)) with ho₁
  set Mp := mergeWord L p 1 with hMp
  set S₁ := splitWord (L ++ [p]) 1 (r + 1) with hS₁
  set M₁ := mergeWord (L ++ [p]) (1 + r) 1 with hM₁
  set M₂ := mergeWord (L ++ [p]) 1 r with hM₂
  set Sr := splitWord (L ++ [p]) 1 r with hSr
  set Te := splitWord (L ++ [p, 1 + r]) 1 e with hTe
  set Si := splitWord (L ++ [p, 1, r]) 1 e with hSi
  set So := splitWord (L ++ [p + 1, r]) 1 e with hSo
  set Ri := splitWord (L ++ [p, 1]) r (1 + e) with hRi
  set Ro := splitWord (L ++ [p + 1]) r (1 + e) with hRo
  set Mi := mergeWord (L ++ [p, 1]) r 1 with hMi
  set Mo := mergeWord (L ++ [p + 1]) r 1 with hMo
  set T := splitWord (L ++ [p, 1]) (r + 1) e with hT
  set To := splitWord (L ++ [p + 1]) (r + 1) e with hTo
  have eMp : eRung L p 0 1 = Mp := by simp [eRung, hMp, splitWord_eq_nil]
  simp only [eRung_empty, eMp]
  have w₁ : (Vertex.merge p 1).input.sum ≤ n := by simpa [Vertex.input] using hp
  have w₂ : (Vertex.merge r 1).input.sum ≤ n := by simp [Vertex.input]; omega
  have w₃ : (Vertex.split 1 e).input.sum ≤ n := by simp [Vertex.input]; omega
  -- labels
  have hRi' : wordAct (webAct n) Ri o = some (eraseZeros (L ++ [p, 1, r, 1 + e] ++ R)) := by
    rw [hRi, ho, wordAct_splitWord' (L ++ [p, 1]) r (1 + e) R (by simp [add_assoc])]
    simp
  have hM₂' : wordAct (webAct n) (M₂ ++ Ri) o =
      some (eraseZeros (L ++ [p, 1 + r, 1 + e] ++ R)) := by
    rw [wordAct_append, hRi', hM₂,
      wordAct_mergeWord' (L ++ [p]) 1 r ((1 + e) :: R) (by simp) (by omega)]
    simp
  have hSi' : wordAct (webAct n) (Si ++ Ri) o = o₁ := by
    rw [wordAct_append, hRi', hSi, wordAct_splitWord' (L ++ [p, 1, r]) 1 e R (by simp)]
    simp [ho₁]
  have hLow : wordAct (webAct n) (Sr ++ (Te ++ (M₂ ++ Ri))) o = o₁ := by
    rw [wordAct_append, wordAct_append, hM₂', hTe,
      wordAct_splitWord' (L ++ [p, 1 + r]) 1 e R (by simp), hSr,
      wordAct_splitWord' (L ++ [p]) 1 r (1 :: e :: R) (by simp)]
    simp [ho₁]
  -- single foams
  have mU := swapUp_mem (k := k) (n := n) (L ++ [p]) (.merge 1 r) [] (.split 1 e) R
    (by simp [Vertex.input]; omega) w₃
  have mC := mergeCoassoc_mem (k := k) (n := n) (L ++ [p]) 1 r 1 (e :: R) (by omega)
  have mZ := pieceCell_unzip_mem (k := k) (n := n) (L ++ [p]) 1 (r + 1) (e :: R) (by omega)
  have mz := pieceCell_unzip_mem (k := k) (n := n) (L ++ [p]) 1 r ((1 + e) :: R) (by omega)
  have mX := swapDown_mem (k := k) (n := n) (L ++ [p]) (.split 1 r) [] (.split 1 e) R
    (by simp [Vertex.input]; omega) w₃
  -- the seam crossing with the unzip
  set Q := whisk k S₁ [] (mergeCoassoc k (L ++ [p]) 1 r 1 (e :: R)) *
    whisk k [] Mi (pieceCell k (L ++ [p]) (.unzip 1 (r + 1)) (e :: R)) with hQ
  have mQ : Q ∈ foamCells k n o₁ (S₁ ++ (M₁ ++ M₂)) Mi := by
    refine mul_mem_cells (y := S₁ ++ mergeRight (L ++ [p]) 1 r 1)
      (whisk_mem _ _ mC (by simp [ho₁]) (by simp [hM₁, hM₂, mergeLeft]) (by simp)) ?_
    refine whisk_mem _ _ mZ ?_ (by simp [hS₁, hMi, mergeRight]) (by simp)
    rw [hMi, wordAct_mergeWord' (L ++ [p, 1]) r 1 (e :: R) (by simp [ho₁]) (by omega)]
    simp
  -- the left side
  have mD := digonSeam_mem (k := k) (n := n) (L ++ [p, 1]) r 1 e R he
  have mD' : digonSeam k (L ++ [p, 1]) r 1 e R ∈ foamCells k n o (Mi ++ (Si ++ Ri)) T := by
    simpa [ho, hMi, hSi, hRi, hT, splitRight] using mD
  have hMD : wordAct (webAct n) (Mi ++ (Si ++ Ri)) o =
      some (eraseZeros ((L ++ [p]) ++ [1, r + 1] ++ e :: R)) := by
    rw [wordAct_append, hSi', hMi,
      wordAct_mergeWord' (L ++ [p, 1]) r 1 (e :: R) (by simp [ho₁]) (by omega)]
    simp
  have mZ' : pieceCell k (L ++ [p]) (.unzip 1 (r + 1)) (e :: R) ∈
      foamCells k n (some (eraseZeros ((L ++ [p]) ++ [1, r + 1] ++ e :: R)))
        (S₁ ++ mergeWord (L ++ [p]) 1 (r + 1)) [] := by simpa [hS₁] using mZ
  have y₁ : FoamEq k n o (S₁ ++ mergeWord (L ++ [p]) 1 (r + 1) ++ (Mi ++ (Si ++ Ri))) ([] ++ T)
      (whisk k [] (Mi ++ (Si ++ Ri)) (pieceCell k (L ++ [p]) (.unzip 1 (r + 1)) (e :: R)) *
        whisk k [] [] (digonSeam k (L ++ [p, 1]) r 1 e R))
      (whisk k (S₁ ++ mergeWord (L ++ [p]) 1 (r + 1)) [] (digonSeam k (L ++ [p, 1]) r 1 e R) *
        whisk k [] T (pieceCell k (L ++ [p]) (.unzip 1 (r + 1)) (e :: R))) :=
    FoamEq.exchange mD' hMD mZ'
  have y₁' := y₁.symm.whisk Mp [] rfl
    (X := Mp ++ (S₁ ++ mergeRight (L ++ [p]) 1 r 1 ++ (Si ++ Ri))) (Y := Mp ++ T)
    (by simp [hMi, mergeRight]) (by simp)
  have mUp : whisk k (Mp ++ (S₁ ++ M₁)) Ri
      (swapUp k (L ++ [p]) (.merge 1 r) [] (.split 1 e) R) ∈ foamCells k n o
      (Mp ++ (S₁ ++ M₁) ++ (Te ++ (M₂ ++ Ri))) (Mp ++ (S₁ ++ (M₁ ++ M₂) ++ (Si ++ Ri))) :=
    whisk_mem _ _ mU (hRi'.trans (by simp [Vertex.input]))
      (by simp [hTe, hM₂, Vertex.output]) (by simp [hSi, hM₂, Vertex.input])
  have mMC : whisk k (Mp ++ S₁) (Si ++ Ri) (mergeCoassoc k (L ++ [p]) 1 r 1 (e :: R)) ∈
      foamCells k n o (Mp ++ (S₁ ++ (M₁ ++ M₂) ++ (Si ++ Ri)))
        (Mp ++ (S₁ ++ mergeRight (L ++ [p]) 1 r 1 ++ (Si ++ Ri))) :=
    whisk_mem _ _ mC (hSi'.trans (by simp [ho₁])) (by simp [hM₁, hM₂, mergeLeft]) (by simp)
  have mT : swapDown k L (.merge p 1) [] (.split (r + 1) e) R ∈
      foamCells k n o (Mp ++ T) (To ++ Mp) := by
    simpa [ho, hMp, hT, hTo, Vertex.input, Vertex.output] using
      swapDown_mem (k := k) (n := n) L (.merge p 1) [] (.split (r + 1) e) R w₁
        (by simpa [Vertex.input] using he)
  have mQp : whisk k Mp (Si ++ Ri) Q ∈ foamCells k n o
      (Mp ++ (S₁ ++ (M₁ ++ M₂) ++ (Si ++ Ri))) (Mp ++ (Mi ++ (Si ++ Ri))) :=
    whisk_mem _ _ mQ hSi' (by simp) (by simp)
  have l₁ := FoamEq.mul_left (mul_mem_cells mUp mMC) (y₁'.mul_right mT)
  have y₂ : FoamEq k n o (Mp ++ (Mi ++ (Si ++ Ri))) (To ++ Mp)
      (whisk k Mp [] (digonSeam k (L ++ [p, 1]) r 1 e R) *
        swapDown k L (.merge p 1) [] (.split (r + 1) e) R)
      (whisk k [] (Si ++ Ri) (swapDown k L (.merge p 1) [] (.merge r 1) (e :: R)) *
        whisk k Mo Ri (swapDown k L (.merge p 1) [r] (.split 1 e) R) *
        whisk k (Mo ++ So) [] (swapDown k L (.merge p 1) [] (.split r (1 + e)) R) *
        whisk k [] Mp (digonSeam k (L ++ [p + 1]) r 1 e R)) := by
    simpa only [hMp, hMi, hMo, hSi, hSo, hRi, hTo, ho, splitRight, List.append_assoc,
      List.cons_append, List.nil_append] using
      digonSeam_passes_left_down (k := k) (n := n) L p r e R hp he
  have l₂ := FoamEq.mul_left (mul_mem_cells mUp mQp) y₂
  -- the right side
  have hMp' : wordAct (webAct n) Mp o = some (eraseZeros (L ++ [p + 1] ++ (r + 1 + e) :: R)) :=
    wordAct_mergeWord' L p 1 ((r + 1 + e) :: R) (by simp [ho]) hp
  have z := (rungsMerge_zero (k := k) (n := n) (L ++ [p + 1]) r 1 e R he).whisk
    (o := o) [] Mp (hMp'.trans (by simp)) (X := Mo ++ So ++ (Ro ++ Mp)) (Y := To ++ Mp)
    (by simp [eRung, hMo, hSo, hRo]) (by simp [hTo])
  have g := crossUpFoam_mem (k := k) (n := n) L p r e R hp hr
  have mG : whisk k [] (M₂ ++ Ri) (crossUpFoam k L p r e R) ∈ foamCells k n o
      (Mp ++ (S₁ ++ M₁) ++ (Te ++ (M₂ ++ Ri))) (Mo ++ So ++ (Mp ++ Sr ++ (M₂ ++ Ri))) := by
    refine whisk_mem _ _ g ?_
      (by simp [upWeb, eRung, hMp, hS₁, hM₁, hTe, add_comm r 1])
      (by simp [downWeb, eRung, hMp, hSr, hMo, hSo])
    rw [hM₂']
    simp [add_comm r 1, add_comm 1 e]
  have mK : whisk k (Mo ++ So) [] (thickUp k L p r (1 + e) R) ∈ foamCells k n o
      (Mo ++ So ++ (Mp ++ Sr ++ (M₂ ++ Ri))) (Mo ++ So ++ (Ro ++ Mp)) :=
    whisk_mem _ _ (thickUp_mem (k := k) (n := n) L p r (1 + e) R hp (by omega) (by omega))
      (by simp [ho, add_assoc]) (by simp [eRung, hMp, hSr, hM₂, hRi])
      (by simp [eRung, hRo, mergeWord_eq_nil, hMp, splitWord, eraseZeros])
  have r₁ := FoamEq.mul_left (mul_mem_cells mG mK) z
  -- the unzip passes the upper exchanges
  set E := whisk k [] Si (swapDown k L (.merge p 1) [] (.merge r 1) (e :: R)) *
    whisk k Mo [] (swapDown k L (.merge p 1) [r] (.split 1 e) R) with hE
  have mE : E ∈ foamCells k n (some (eraseZeros (L ++ [p, 1, r, 1 + e] ++ R)))
      (Mp ++ (Mi ++ Si)) (Mo ++ (So ++ Mp)) := by
    refine mul_mem_cells (y := Mo ++ (Mp ++ Si))
      (whisk_mem _ _ (swapDown_mem L (.merge p 1) [] (.merge r 1) (e :: R) w₁ w₂) ?_
        (by simp [hMp, hMi, Vertex.input]) (by simp [hMp, hMo, Vertex.output]))
      (whisk_mem _ _ (swapDown_mem L (.merge p 1) [r] (.split 1 e) R w₁ w₃)
        (by simp [Vertex.input]) (by simp [hMp, hSi, Vertex.input])
        (by simp [hMp, hSo, Vertex.output]))
    rw [hSi, wordAct_splitWord' (L ++ [p, 1, r]) 1 e R (by simp)]
    simp [Vertex.input]
  have hz' : wordAct (webAct n) (Sr ++ (M₂ ++ Ri)) o =
      some (eraseZeros (L ++ [p, 1, r, 1 + e] ++ R)) := by
    rw [wordAct_append, hM₂', hSr, wordAct_splitWord' (L ++ [p]) 1 r ((1 + e) :: R) (by simp)]
    simp
  have mz' : whisk k [] Ri (pieceCell k (L ++ [p]) (.unzip 1 r) ((1 + e) :: R)) ∈
      foamCells k n o (Sr ++ (M₂ ++ Ri)) Ri :=
    whisk_mem _ _ mz (hRi'.trans (by simp)) (by simp [hSr, hM₂]) (by simp)
  have x₁ : FoamEq k n o (Mp ++ (Mi ++ Si) ++ (Sr ++ (M₂ ++ Ri))) (Mo ++ (So ++ Mp) ++ Ri)
      (whisk k [] (Sr ++ (M₂ ++ Ri)) E *
        whisk k (Mo ++ (So ++ Mp)) [] (whisk k [] Ri
          (pieceCell k (L ++ [p]) (.unzip 1 r) ((1 + e) :: R))))
      (whisk k (Mp ++ (Mi ++ Si)) [] (whisk k [] Ri
          (pieceCell k (L ++ [p]) (.unzip 1 r) ((1 + e) :: R))) *
        whisk k [] Ri E) :=
    FoamEq.exchange mz' hz' mE
  -- the seam crossing passes the exchange and the unzip below it
  have low : whisk k [] (M₂ ++ Ri) (swapDown k (L ++ [p]) (.split 1 r) [] (.split 1 e) R) *
      whisk k Si [] (whisk k [] Ri (pieceCell k (L ++ [p]) (.unzip 1 r) ((1 + e) :: R))) ∈
      foamCells k n o (Sr ++ (Te ++ (M₂ ++ Ri))) (Si ++ Ri) :=
    mul_mem_cells (y := Si ++ (Sr ++ (M₂ ++ Ri)))
      (whisk_mem _ _ mX (hM₂'.trans (by simp [Vertex.input]))
        (by simp [hSr, hTe, Vertex.input]) (by simp [hSr, hSi, Vertex.output]))
      (whisk_mem _ _ mz' rfl (by simp) (by simp))
  have x₂ : FoamEq k n o (S₁ ++ (M₁ ++ M₂) ++ (Sr ++ (Te ++ (M₂ ++ Ri)))) (Mi ++ (Si ++ Ri))
      (whisk k [] (Sr ++ (Te ++ (M₂ ++ Ri))) Q * whisk k Mi []
        (whisk k [] (M₂ ++ Ri) (swapDown k (L ++ [p]) (.split 1 r) [] (.split 1 e) R) *
          whisk k Si [] (whisk k [] Ri
            (pieceCell k (L ++ [p]) (.unzip 1 r) ((1 + e) :: R)))))
      (whisk k (S₁ ++ (M₁ ++ M₂)) []
        (whisk k [] (M₂ ++ Ri) (swapDown k (L ++ [p]) (.split 1 r) [] (.split 1 e) R) *
          whisk k Si [] (whisk k [] Ri
            (pieceCell k (L ++ [p]) (.unzip 1 r) ((1 + e) :: R)))) *
        whisk k [] (Si ++ Ri) Q) :=
    FoamEq.exchange low hLow mQ
  have x₂' := x₂.whisk Mp [] rfl
    (X := Mp ++ (S₁ ++ (M₁ ++ M₂) ++ (Sr ++ (Te ++ (M₂ ++ Ri)))))
    (Y := Mp ++ (Mi ++ (Si ++ Ri))) (by simp) (by simp)
  have x₃ := FoamEq.whisk (o := o) (Mp ++ (S₁ ++ M₁)) Ri
    (cup_swap_unzip (k := k) (n := n) (L ++ [p]) 1 r [] (.split 1 e) R (by omega) w₃)
    (hRi'.trans (by simp [Vertex.input]))
    (X := Mp ++ (S₁ ++ M₁) ++ (Te ++ (M₂ ++ Ri)))
    (Y := Mp ++ (S₁ ++ (M₁ ++ M₂) ++ (Si ++ Ri)))
    (by simp [hTe, hM₂]) (by simp [hSi, hM₂])
  have mcup : whisk k (Mp ++ (S₁ ++ M₁)) (Te ++ (M₂ ++ Ri))
      (pieceCell k (L ++ [p]) (.cup 1 r) (1 :: e :: R)) ∈ foamCells k n o
      (Mp ++ (S₁ ++ M₁) ++ (Te ++ (M₂ ++ Ri)))
      (Mp ++ (S₁ ++ (M₁ ++ M₂) ++ (Sr ++ (Te ++ (M₂ ++ Ri))))) := by
    refine whisk_mem _ _ (pieceCell_cup_mem (L ++ [p]) 1 r (1 :: e :: R) (by omega)) ?_
      (by simp) (by simp [hM₂, hSr])
    rw [wordAct_append, hM₂', hTe, wordAct_splitWord' (L ++ [p, 1 + r]) 1 e R (by simp)]
    simp
  have mQlow : whisk k Mp (Sr ++ (Te ++ (M₂ ++ Ri))) Q ∈ foamCells k n o
      (Mp ++ (S₁ ++ (M₁ ++ M₂) ++ (Sr ++ (Te ++ (M₂ ++ Ri)))))
      (Mp ++ (Mi ++ (Sr ++ (Te ++ (M₂ ++ Ri))))) :=
    whisk_mem _ _ mQ hLow (by simp) (by simp)
  have mex₁ : whisk k (Mp ++ Mi) (M₂ ++ Ri)
      (swapDown k (L ++ [p]) (.split 1 r) [] (.split 1 e) R) ∈ foamCells k n o
      (Mp ++ (Mi ++ (Sr ++ (Te ++ (M₂ ++ Ri))))) (Mp ++ (Mi ++ Si) ++ (Sr ++ (M₂ ++ Ri))) :=
    whisk_mem _ _ mX (hM₂'.trans (by simp [Vertex.input]))
      (by simp [hSr, hTe, Vertex.input]) (by simp [hSr, hSi, Vertex.output])
  have mlast : whisk k (Mo ++ So) [] (swapDown k L (.merge p 1) [] (.split r (1 + e)) R) *
      whisk k [] Mp (digonSeam k (L ++ [p + 1]) r 1 e R) ∈
      foamCells k n o (Mo ++ (So ++ Mp) ++ Ri) (To ++ Mp) := by
    refine mul_mem_cells (y := Mo ++ So ++ (Ro ++ Mp))
      (whisk_mem _ _ (swapDown_mem L (.merge p 1) [] (.split r (1 + e)) R w₁
        (by simp [Vertex.input]; omega)) (by simp [ho, Vertex.input, add_assoc])
        (by simp [hMp, hRi, Vertex.input]) (by simp [hMp, hRo, Vertex.output])) ?_
    exact whisk_mem _ _ (digonSeam_mem (L ++ [p + 1]) r 1 e R he) (hMp'.trans (by simp))
      (by simp [hMo, hSo, hRo, splitRight]) (by simp [hTo])
  have mE' : whisk k [] Ri E ∈ foamCells k n o (Mp ++ (Mi ++ (Si ++ Ri)))
      (Mo ++ (So ++ Mp) ++ Ri) :=
    whisk_mem _ _ mE hRi' (by simp) (by simp)
  have r₂ := FoamEq.mul_left (mul_mem_cells (mul_mem_cells mcup mQlow) mex₁) (x₁.mul_right mlast)
  have r₃ := FoamEq.mul_left mcup (x₂'.mul_right (mul_mem_cells mE' mlast))
  have r₄ := x₃.mul_right (mul_mem_cells (mul_mem_cells mQp mE') mlast)
  simp only [rungsMerge, crossUpFoam, thickUp, digonSeam, squareToN, squareI, squareN, placed,
    swapUp, swapDown, mergeRight, splitRight, eRung, eraseZeros_nil, Vertex.word_split,
    Vertex.input, Vertex.output, hQ, hE, hMp, hS₁, hM₁, hM₂, hSr, hTe, hSi, hSo, hRi, hMi,
    hMo, hT, hTo, ho, map_mul, whisk_whisk, List.append_nil, List.nil_append, List.append_assoc,
    List.cons_append, add_comm r 1, mul_assoc] at l₁ l₂ r₁ r₂ r₃ r₄ ⊢
  exact l₁.trans (l₂.trans ((r₁.trans (r₂.trans (r₃.trans r₄))).symm))

end FoamCat
