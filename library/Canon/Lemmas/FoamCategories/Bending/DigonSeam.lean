/-
The inner part of a merge of two rungs.
-/
import Canon.Lemmas.FoamCategories.FoamKLR.SameColour.RungMerge
import Canon.Lemmas.FoamCategories.FoamCalculus.SlideWords

/-!
# The inner part of a merge of two rungs

* `FoamCat.digonSeam`: a seam crossing and a cap; `FoamCat.rungsMerge_zero`: on an empty left
  upright it is the whole merge of two rungs.
* `FoamCat.cup_passes_right`, `FoamCat.cup_swap_unzip`: a cup passes a vertex to its right.
* `FoamCat.digonSeam_passes_right`, `FoamCat.digonSeam_passes_left_down`: how the inner part
  passes a vertex on either side.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

/-- A rung into an empty upright is a split. -/
theorem eRung_empty (L : List ℕ) (f r : ℕ) : eRung L 0 f r = splitWord L r f := by
  simp [eRung, mergeWord_eq_nil, splitWord, eraseZeros]

/-- From two splits below a merge to one split: a seam crossing and a cap. -/
noncomputable def digonSeam (k : Type u) [CommRing k] (L : List ℕ) (a b f : ℕ) (R : List ℕ) :
    FoamCell k :=
  whisk k (mergeWord L a b) [] (pieceCell k L (.coassoc a b f) R) *
    whisk k [] (splitWord L (a + b) f) (pieceCell k L (.cap a b) (f :: R))

/-- The seam crossing and the cap make a foam. -/
theorem digonSeam_mem (L : List ℕ) (a b f : ℕ) (R : List ℕ) (h : a + b + f ≤ n) :
    digonSeam k L a b f R ∈ foamCells k n (some (eraseZeros (L ++ [a + b + f] ++ R)))
      (mergeWord L a b ++ splitRight L a b f) (splitWord L (a + b) f) :=
  mul_mem_cells (y := mergeWord L a b ++ splitLeft L a b f)
    (whisk_mem _ _ (pieceCell_coassoc_mem L a b f R) rfl (by simp) (by simp))
    (whisk_mem _ _ (pieceCell_cap_mem L a b (f :: R) (by omega))
      ((wordAct_splitWord' L (a + b) f R (by simp)).trans (by simp)) (by simp [splitLeft])
      (by simp))

/-- On an empty left upright a merge of two rungs is a seam crossing and a cap. -/
theorem rungsMerge_zero (L : List ℕ) (r s f : ℕ) (R : List ℕ) (h : r + s + f ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [r + s + f] ++ R)))
      (eRung L r f s ++ splitWord L r (s + f)) (splitWord L (r + s) f)
      (rungsMerge k L 0 r s f R) (digonSeam k L r s f R) := by
  have e₀ : ∀ a b, mergeWord (L ++ [0]) a b = mergeWord L a b := fun a b => by
    simp [mergeWord, eraseZeros]
  have e₁ : ∀ A a b, splitWord (L ++ 0 :: A) a b = splitWord (L ++ A) a b := fun A a b => by
    simp [splitWord, eraseZeros]
  have u₁ : ∀ A B C, pieceCell k A (.cup 0 B) C = 1 := fun A B C =>
    pieceCell_eq_one A C (by simp [FoamPiece.labels])
  have u₂ : ∀ A B C, pieceCell k A (.unzip 0 B) C = 1 := fun A B C =>
    pieceCell_eq_one A C (by simp [FoamPiece.labels])
  have u₃ : ∀ A B B' C, pieceCell k A (.coassoc 0 B B') C = 1 := fun A B B' C =>
    pieceCell_eq_one A C (by simp [FoamPiece.labels])
  have u₄ : ∀ A B v C, pieceCell k A (.interchangeInv (.merge 0 B) [] v) C = 1 := fun A B v C =>
    pieceCell_eq_one A C (by simp [FoamPiece.labels, Vertex.labels])
  have p₀ : ∀ π N, pieceCell k (L ++ [0]) π N = pieceCell k L π N := fun π N =>
    pieceCell_congr π (by simp [eraseZeros]) rfl
  have z := (isWebAdjoint_split (k := k) (n := n) L r s (f :: R) (by omega)).zigzag_right.whisk
    (o := some (eraseZeros (L ++ [r + s + f] ++ R))) [] (splitRight L r s f)
    (by simpa using wordAct_splitRight (n := n) L r s f R)
    (X := mergeWord L r s ++ splitRight L r s f) (Y := mergeWord L r s ++ splitRight L r s f)
    (by simp) (by simp)
  have e := z.mul_right (digonSeam_mem (k := k) (n := n) L r s f R h)
  simp only [rungsMerge, digonSeam, mergeCoassoc, placed, eRung, splitRight, mergeRight,
    mergeLeft, swapUp, Nat.zero_add, e₀, e₁, p₀, mergeWord_eq_nil _ _ _ (Or.inl rfl),
    map_mul, map_one, whisk_whisk, List.append_nil, List.nil_append, List.append_assoc,
    one_mul, mul_assoc] at e ⊢
  simpa [u₁, u₂, u₃, u₄, e₁, splitWord_eq_nil] using e

/-- The seam crossing and the cap pass a vertex to their right. -/
theorem digonSeam_passes_right (L : List ℕ) (a b f : ℕ) (M : List ℕ) (w : Vertex) (R : List ℕ)
    (h : a + b + f ≤ n) (hw : w.input.sum ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [a + b + f] ++ M ++ w.input ++ R)))
      (w.word (L ++ [a + b, f] ++ M) ++ (mergeWord L a b ++ splitRight L a b f))
      (splitWord L (a + b) f ++ w.word (L ++ [a + b + f] ++ M))
      (whisk k (w.word (L ++ [a + b, f] ++ M)) [] (digonSeam k L a b f (M ++ w.input ++ R)) *
        swapUp k L (.split (a + b) f) M w R)
      (whisk k [] (splitRight L a b f) (swapUp k L (.merge a b) (f :: M) w R) *
        whisk k (mergeWord L a b) [] (splitRightSwapUp L M a b f w R k) *
        whisk k [] (w.word (L ++ [a + b + f] ++ M)) (digonSeam k L a b f (M ++ w.output ++ R))) :=
      by
  set o := some (eraseZeros (L ++ [a + b + f] ++ M ++ w.input ++ R)) with ho
  set W := w.word (L ++ [a + b, f] ++ M) with hW
  set W₀ := w.word (L ++ [a + b + f] ++ M) with hW₀
  set Mab := mergeWord L a b with hMab
  set S := splitWord L (a + b) f with hS
  have hab : (Vertex.merge a b).input.sum ≤ n := by simp [Vertex.input]; omega
  have hSf : (Vertex.split (a + b) f).input.sum ≤ n := by simpa [Vertex.input] using h
  have hSR : wordAct (webAct n) (splitRight L a b f) o =
      some (eraseZeros (L ++ [a, b] ++ (f :: M) ++ w.input ++ R)) := by
    simpa [ho] using wordAct_splitRight (n := n) L a b f (M ++ w.input ++ R)
  have hSL : wordAct (webAct n) (splitLeft L a b f) o =
      some (eraseZeros (L ++ [a, b] ++ (f :: M) ++ w.input ++ R)) := by
    simpa [ho] using wordAct_splitLeft (n := n) L a b f (M ++ w.input ++ R)
  have hS₀ : wordAct (webAct n) S o =
      some (eraseZeros (L ++ [a + b] ++ (f :: M) ++ w.input ++ R)) := by
    simpa [ho, hS] using wordAct_splitWord (n := n) L (a + b) f (M ++ w.input ++ R)
  have hW₀' : wordAct (webAct n) W₀ o =
      some (eraseZeros (L ++ [a + b + f] ++ (M ++ w.output ++ R))) := by
    simpa [ho, hW₀, List.append_assoc] using
      Vertex.wordAct_word (n := n) w (L ++ [a + b + f] ++ M) R hw
  have mc := pieceCell_coassoc_mem (k := k) (n := n) L a b f (M ++ w.input ++ R)
  have mc' := pieceCell_coassoc_mem (k := k) (n := n) L a b f (M ++ w.output ++ R)
  have mk' := pieceCell_cap_mem (k := k) (n := n) L a b (f :: (M ++ w.output ++ R)) (by omega)
  have mT := swapUp_mem (k := k) (n := n) L (.split (a + b) f) M w R hSf hw
  have mM := swapUp_mem (k := k) (n := n) L (.merge a b) (f :: M) w R hab hw
  have mS := swapUp_mem (k := k) (n := n) L (.split a b) (f :: M) w R
    (by simp [Vertex.input]; omega) hw
  have mR := splitRightSwapUp_mem (k := k) (n := n) L M a b f R (w := w) h hw
  -- the cap passes
  have k₁ := FoamEq.whisk (o := o) [] S
    (cap_passes_right (k := k) (n := n) L (f :: M) a b R (w := w) (by omega) hw)
    (hS₀.trans (by simp)) (X := W ++ Mab ++ splitLeft L a b f) (Y := W ++ S)
    (by simp [hW, hMab, hS, splitLeft]) (by simp [hW])
  have m₀ : whisk k (W ++ Mab) [] (pieceCell k L (.coassoc a b f) (M ++ w.input ++ R)) ∈
      foamCells k n o (W ++ Mab ++ splitRight L a b f) (W ++ Mab ++ splitLeft L a b f) :=
    whisk_mem _ _ mc (by simp [ho]) (by simp) (by simp)
  have mT' : swapUp k L (.split (a + b) f) M w R ∈ foamCells k n o (W ++ S) (S ++ W₀) := by
    simpa [ho, hW, hW₀, hS, Vertex.input, Vertex.output] using mT
  have s₁ := (FoamEq.mul_left m₀ k₁).mul_right mT'
  -- the cap passes the last crossing
  have mk₀ : pieceCell k L (.cap a b) (f :: (M ++ w.output ++ R)) ∈
      foamCells k n (some (eraseZeros (L ++ [a + b, f] ++ M ++ w.output ++ R)))
        (Mab ++ splitWord L a b) [] := by simpa using mk'
  have hWS : wordAct (webAct n) (W ++ S) o =
      some (eraseZeros (L ++ [a + b, f] ++ M ++ w.output ++ R)) := by
    rw [wordAct_append, hS₀]
    simpa [hW, List.append_assoc] using
      Vertex.wordAct_word (n := n) w (L ++ [a + b, f] ++ M) R hw
  have k₂ : FoamEq k n o (Mab ++ splitWord L a b ++ (W ++ S)) ([] ++ (S ++ W₀))
      (whisk k [] (W ++ S) (pieceCell k L (.cap a b) (f :: (M ++ w.output ++ R))) *
        whisk k [] [] (swapUp k L (.split (a + b) f) M w R))
      (whisk k (Mab ++ splitWord L a b) [] (swapUp k L (.split (a + b) f) M w R) *
        whisk k [] (S ++ W₀) (pieceCell k L (.cap a b) (f :: (M ++ w.output ++ R)))) :=
    FoamEq.exchange mT' hWS mk₀
  -- the seam crossing passes the first crossing
  have k₃ : FoamEq k n o (W ++ Mab ++ splitRight L a b f)
      (Mab ++ w.word (L ++ [a, b, f] ++ M) ++ splitLeft L a b f)
      (whisk k [] (splitRight L a b f) (swapUp k L (.merge a b) (f :: M) w R) *
        whisk k (Mab ++ w.word (L ++ [a, b, f] ++ M)) []
          (pieceCell k L (.coassoc a b f) (M ++ w.input ++ R)))
      (whisk k (W ++ Mab) [] (pieceCell k L (.coassoc a b f) (M ++ w.input ++ R)) *
        whisk k [] (splitLeft L a b f) (swapUp k L (.merge a b) (f :: M) w R)) :=
    FoamEq.exchange (by simpa [ho] using mc) hSR
      (by simpa [hW, hMab, Vertex.input, Vertex.output] using mM)
  -- the seam crossing passes
  have k₄ := FoamEq.whisk (o := o) Mab []
    (coassoc_passes_right (k := k) (n := n) L M a b f R (w := w) h hw) (by simp [ho])
    (X := Mab ++ w.word (L ++ [a, b, f] ++ M) ++ splitRight L a b f)
    (Y := Mab ++ splitLeft L a b f ++ W₀) (by simp) (by simp [hW₀])
  have mM₀ : whisk k [] (splitRight L a b f) (swapUp k L (.merge a b) (f :: M) w R) ∈
      foamCells k n o (W ++ Mab ++ splitRight L a b f)
        (Mab ++ w.word (L ++ [a, b, f] ++ M) ++ splitRight L a b f) :=
    whisk_mem _ _ mM (hSR.trans (by simp [Vertex.input])) (by simp [hW, hMab, Vertex.output])
      (by simp [hMab, Vertex.input])
  have mcap' : whisk k [] (S ++ W₀) (pieceCell k L (.cap a b) (f :: (M ++ w.output ++ R))) ∈
      foamCells k n o (Mab ++ splitLeft L a b f ++ W₀) (S ++ W₀) := by
    refine whisk_mem _ _ mk' ?_ (by simp [hMab, hS, splitLeft]) (by simp)
    rw [wordAct_append, hW₀']
    simpa [hS] using wordAct_splitWord (n := n) L (a + b) f (M ++ w.output ++ R)
  have mSab : whisk k Mab S (swapUp k L (.split a b) (f :: M) w R) ∈ foamCells k n o
      (Mab ++ w.word (L ++ [a, b, f] ++ M) ++ splitLeft L a b f)
      (Mab ++ splitWord L a b ++ (W ++ S)) :=
    whisk_mem _ _ mS (hS₀.trans (by simp [Vertex.input]))
      (by simp [hS, splitLeft, Vertex.output]) (by simp [hW, Vertex.input])
  have mM₁ : whisk k [] (splitLeft L a b f) (swapUp k L (.merge a b) (f :: M) w R) ∈
      foamCells k n o (W ++ Mab ++ splitLeft L a b f)
        (Mab ++ w.word (L ++ [a, b, f] ++ M) ++ splitLeft L a b f) :=
    whisk_mem _ _ mM (hSL.trans (by simp [Vertex.input])) (by simp [hW, hMab, Vertex.output])
      (by simp [hMab, Vertex.input])
  have mTi : whisk k (Mab ++ splitWord L a b) [] (swapUp k L (.split (a + b) f) M w R) ∈
      foamCells k n o (Mab ++ splitWord L a b ++ (W ++ S))
        (Mab ++ splitLeft L a b f ++ W₀) :=
    whisk_mem _ _ mT' rfl (by simp) (by simp [hS, splitLeft])
  have s₂ := FoamEq.mul_left (mul_mem_cells (mul_mem_cells m₀ mM₁) mSab) k₂
  have s₃ := k₃.symm.mul_right (mul_mem_cells (mul_mem_cells mSab mTi) mcap')
  have s₄ := (FoamEq.mul_left mM₀ k₄).mul_right mcap'
  simp only [digonSeam, digonSwapUp, splitRightSwapUp, splitLeftSwapUp, splitLeft, splitRight,
    hS, hW, hW₀, hMab, ho, map_mul, whisk_whisk, List.append_nil, List.nil_append,
    List.append_assoc, List.cons_append, whisk_nil, mul_assoc, mul_one]
    at s₁ s₂ s₃ s₄ ⊢
  exact s₁.trans (s₂.trans (s₃.trans s₄))

/-- A cup passes a vertex to its right. -/
theorem cup_passes_right (L : List ℕ) (a b : ℕ) (M : List ℕ) (w : Vertex) (R : List ℕ)
    (hab : a + b ≤ n) (hw : w.input.sum ≤ n) :
    FoamPasses k n (some (eraseZeros (L ++ [a + b] ++ M ++ w.input ++ R)))
      (w.word (L ++ [a + b] ++ M)) (w.word (L ++ [a + b] ++ M))
      [] (mergeWord L a b ++ splitWord L a b)
      1 (digonSwapUp L M a b w R k) (pieceCell k L (.cup a b) (M ++ w.input ++ R))
      (pieceCell k L (.cup a b) (M ++ w.output ++ R)) := by
  by_cases hπ : a = 0 ∨ b = 0
  · have h1 : ∀ N, pieceCell k L (.cup a b) N = 1 := fun N =>
      pieceCell_eq_one L N (by simpa [FoamPiece.labels, eq_comm] using hπ)
    rw [h1, h1, digonSwapUp, (swap_eq_one L (.merge a b) M w R (by
      simp [Vertex.labels]; omega)).2, (swap_eq_one L (.split a b) M w R (by
      simp [Vertex.labels]; omega)).2]
    simp [FoamPasses, FoamEq.refl]
  by_cases hw₀ : 0 ∈ w.labels
  · obtain ⟨e, he⟩ := w.word_of_zero hw₀ (L ++ [a + b] ++ M)
    rw [digonSwapUp, (swap_eq_one L (.merge a b) M w R (by simp [hw₀])).2,
      (swap_eq_one L (.split a b) M w R (by simp [hw₀])).2, e]
    simp only [FoamPasses, map_one, mul_one, one_mul, whisk_nil]
    exact FoamEq.of_eq (pieceCell_congr _ rfl (by simp [he]))
  obtain ⟨ha, hb⟩ := not_or.1 hπ
  refine FoamEq.of_rel_sub ?_ (mul_mem_cells (whisk_mem _ _ (pieceCell_cup_mem L a b _ hab)
      (by simp) (by simp) (by simp)) (digonSwapUp_mem L M a b R hab hw))
    (mul_mem_cells (one_mem_cells _ _) (whisk_mem _ _
      (pieceCell_cup_mem L a b (M ++ w.output ++ R) hab) ?_ (by simp) (by simp)))
  · simp only [foamRel, Set.mem_union]
    refine .inl (.inl (.inl (.inl (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨eraseZeros L, .cup a b, eraseZeros M, w, eraseZeros R, ?_, ?_, ?_, ?_⟩)))))))))
    all_goals
      cases w <;> rename_i p q <;>
        obtain ⟨hp, hq⟩ : p ≠ 0 ∧ q ≠ 0 := by simp [Vertex.labels] at hw₀; omega
    all_goals
      simp [digonSwapUp, swapUp, slideRightVertex, pieceCell, FoamPiece.labels, Vertex.labels,
        stateAfter, WebStep.vertex, FoamPiece.top, FoamPiece.bottom, FoamPiece.source, Vertex.step,
        Vertex.input, Vertex.output, mergeWord, splitWord, eraseZeros_cons, WebStep.shift,
        WebStep.pos, webAct, WebStep.apply, WebStep.splitLabels, whisk_ι,
        Nat.add_comm, Nat.add_left_comm, hp, hq, Ne.symm hp, Ne.symm hq, ha, hb, Ne.symm ha,
        Ne.symm hb, Nat.pos_of_ne_zero ha, Nat.pos_of_ne_zero hb]
  · simpa [List.append_assoc] using Vertex.wordAct_word (n := n) w (L ++ [a + b] ++ M) R hw

/-- A cup, an exchange of heights and an unzip turn a vertex past a merge. -/
theorem cup_swap_unzip (L : List ℕ) (a b : ℕ) (M : List ℕ) (w : Vertex) (R : List ℕ)
    (hab : a + b ≤ n) (hw : w.input.sum ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [a, b] ++ M ++ w.input ++ R)))
      (w.word (L ++ [a + b] ++ M) ++ mergeWord L a b)
      (mergeWord L a b ++ w.word (L ++ [a, b] ++ M))
      (whisk k [] (w.word (L ++ [a + b] ++ M) ++ mergeWord L a b)
          (pieceCell k L (.cup a b) (M ++ w.output ++ R)) *
        whisk k (mergeWord L a b) (mergeWord L a b) (swapDown k L (.split a b) M w R) *
        whisk k (mergeWord L a b ++ w.word (L ++ [a, b] ++ M)) []
          (pieceCell k L (.unzip a b) (M ++ w.input ++ R)))
      (swapUp k L (.merge a b) M w R) := by
  set o := some (eraseZeros (L ++ [a, b] ++ M ++ w.input ++ R)) with ho
  set W := w.word (L ++ [a + b] ++ M) with hW
  set W' := w.word (L ++ [a, b] ++ M) with hW'
  set Mab := mergeWord L a b with hMab
  set Sab := splitWord L a b with hSab
  have hm : (Vertex.merge a b).input.sum ≤ n := by simpa [Vertex.input] using hab
  have hs : (Vertex.split a b).input.sum ≤ n := by simpa [Vertex.input] using hab
  have hM : wordAct (webAct n) Mab o = some (eraseZeros (L ++ [a + b] ++ M ++ w.input ++ R)) := by
    simpa [ho, hMab] using wordAct_mergeWord (n := n) L a b (M ++ w.input ++ R) hab
  have hSM : wordAct (webAct n) (Sab ++ Mab) o =
      some (eraseZeros (L ++ [a, b] ++ M ++ w.input ++ R)) := by
    rw [wordAct_append, hM]
    simpa [hSab] using wordAct_splitWord (n := n) L a b (M ++ w.input ++ R)
  have mC := pieceCell_cup_mem (k := k) (n := n) L a b (M ++ w.input ++ R) hab
  have mU := pieceCell_unzip_mem (k := k) (n := n) L a b (M ++ w.input ++ R) hab
  have mM := swapUp_mem (k := k) (n := n) L (.merge a b) M w R hm hw
  have mD := swapDown_mem (k := k) (n := n) L (.split a b) M w R hs hw
  have mC' : whisk k W Mab (pieceCell k L (.cup a b) (M ++ w.input ++ R)) ∈
      foamCells k n o (W ++ Mab) (W ++ Mab ++ Sab ++ Mab) :=
    whisk_mem _ _ mC (hM.trans (by simp)) (by simp) (by simp [hMab, hSab])
  have mD' : whisk k Mab Mab (swapDown k L (.split a b) M w R) ∈
      foamCells k n o (Mab ++ Sab ++ (W ++ Mab)) (Mab ++ W' ++ Sab ++ Mab) :=
    whisk_mem _ _ mD (hM.trans (by simp [Vertex.input])) (by simp [hSab, hW, Vertex.input])
      (by simp [hSab, hW', Vertex.output])
  have mU' : whisk k (Mab ++ W') [] (pieceCell k L (.unzip a b) (M ++ w.input ++ R)) ∈
      foamCells k n o (Mab ++ W' ++ Sab ++ Mab) (Mab ++ W') :=
    whisk_mem _ _ mU (by simp [ho]) (by simp [hMab, hSab]) (by simp)
  have mM' : whisk k [] (Sab ++ Mab) (swapUp k L (.merge a b) M w R) ∈
      foamCells k n o (W ++ Mab ++ Sab ++ Mab) (Mab ++ W' ++ Sab ++ Mab) :=
    whisk_mem _ _ mM (hSM.trans (by simp [Vertex.input]))
      (by simp [hMab, hW, Vertex.output]) (by simp [hMab, hW', Vertex.input])
  have k₁ := FoamEq.whisk (o := o) [] Mab
    (cup_passes_right (k := k) (n := n) L a b M w R hab hw) (hM.trans (by simp))
    (X := W ++ Mab) (Y := Mab ++ Sab ++ (W ++ Mab)) (by simp [hW]) (by simp [hMab, hSab, hW])
  have k₂ := (swapUp_mul_swapDown (k := k) (n := n) L (.split a b) M w R hs hw).whisk
    (o := o) Mab Mab (hM.trans (by simp [Vertex.input]))
    (X := Mab ++ W' ++ Sab ++ Mab) (Y := Mab ++ W' ++ Sab ++ Mab)
    (by simp [hSab, hW', Vertex.output]) (by simp [hSab, hW', Vertex.output])
  have k₃ : FoamEq k n o (W ++ Mab ++ Sab ++ Mab) (Mab ++ W')
      (whisk k [] (Sab ++ Mab) (swapUp k L (.merge a b) M w R) *
        whisk k (Mab ++ W') [] (pieceCell k L (.unzip a b) (M ++ w.input ++ R)))
      (whisk k (W ++ Mab) [] (pieceCell k L (.unzip a b) (M ++ w.input ++ R)) *
        whisk k [] [] (swapUp k L (.merge a b) M w R)) := by
    have m₁ : pieceCell k L (.unzip a b) (M ++ w.input ++ R) ∈
        foamCells k n o (Sab ++ Mab) [] := by simpa [ho, hMab, hSab] using mU
    have m₂ : swapUp k L (.merge a b) M w R ∈ foamCells k n o (W ++ Mab) (Mab ++ W') := by
      simpa [ho, hW, hW', hMab, Vertex.input, Vertex.output] using mM
    simpa only [List.append_assoc, List.append_nil] using FoamEq.exchange m₁ hSM m₂
  have k₄ := (isWebAdjoint_split (k := k) (n := n) L a b (M ++ w.input ++ R) hab).zigzag_right.whisk
    (o := o) W [] (by simp [ho]) (X := W ++ Mab) (Y := W ++ Mab) (by simp [hMab]) (by simp [hMab])
  have mM₀ : swapUp k L (.merge a b) M w R ∈ foamCells k n o (W ++ Mab) (Mab ++ W') := by
    simpa [ho, hW, hW', hMab, Vertex.input, Vertex.output] using mM
  have s₁ := k₁.symm.mul_right (mul_mem_cells mD' mU')
  have s₂ := FoamEq.mul_left (mul_mem_cells mC' mM') (k₂.mul_right mU')
  have s₃ := FoamEq.mul_left mC' k₃
  have s₄ := k₄.mul_right mM₀
  simp only [digonSwapUp, hW, hW', hMab, hSab, ho, map_mul, map_one, whisk_whisk,
    whisk_nil, List.append_nil, List.nil_append, List.append_assoc, List.cons_append, mul_assoc,
    one_mul] at s₁ s₂ s₃ s₄ ⊢
  exact s₁.trans (s₂.trans (s₃.trans s₄))

/-- A merge of two rungs passes a merge to its left downwards. -/
theorem digonSeam_passes_left_down (L : List ℕ) (p r e : ℕ) (R : List ℕ) (hp : p + 1 ≤ n)
    (he : r + 1 + e ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [p, 1, r + 1 + e] ++ R)))
      (mergeWord L p 1 ++ (mergeWord (L ++ [p, 1]) r 1 ++ splitRight (L ++ [p, 1]) r 1 e))
      (splitWord (L ++ [p + 1]) (r + 1) e ++ mergeWord L p 1)
      (whisk k (mergeWord L p 1) [] (digonSeam k (L ++ [p, 1]) r 1 e R) *
        swapDown k L (.merge p 1) [] (.split (r + 1) e) R)
      (whisk k [] (splitRight (L ++ [p, 1]) r 1 e)
          (swapDown k L (.merge p 1) [] (.merge r 1) (e :: R)) *
        whisk k (mergeWord (L ++ [p + 1]) r 1) (splitWord (L ++ [p, 1]) r (1 + e))
          (swapDown k L (.merge p 1) [r] (.split 1 e) R) *
        whisk k (mergeWord (L ++ [p + 1]) r 1 ++ splitWord (L ++ [p + 1, r]) 1 e) []
          (swapDown k L (.merge p 1) [] (.split r (1 + e)) R) *
        whisk k [] (mergeWord L p 1) (digonSeam k (L ++ [p + 1]) r 1 e R)) := by
  set o := some (eraseZeros (L ++ [p, 1, r + 1 + e] ++ R)) with ho
  set Mp := mergeWord L p 1 with hMp
  set Mi := mergeWord (L ++ [p, 1]) r 1 with hMi
  set Mo := mergeWord (L ++ [p + 1]) r 1 with hMo
  set Si := splitWord (L ++ [p, 1, r]) 1 e with hSi
  set So := splitWord (L ++ [p + 1, r]) 1 e with hSo
  set Ri := splitWord (L ++ [p, 1]) r (1 + e) with hRi
  set Ro := splitWord (L ++ [p + 1]) r (1 + e) with hRo
  set Ti := splitWord (L ++ [p, 1]) (r + 1) e with hTi
  set To := splitWord (L ++ [p + 1]) (r + 1) e with hTo
  have w₁ : (Vertex.merge p 1).input.sum ≤ n := by simpa [Vertex.input] using hp
  have w₂ : (Vertex.merge r 1).input.sum ≤ n := by simp [Vertex.input]; omega
  have w₃ : (Vertex.split 1 e).input.sum ≤ n := by simp [Vertex.input]; omega
  have w₄ : (Vertex.split r (1 + e)).input.sum ≤ n := by simp [Vertex.input]; omega
  have w₅ : (Vertex.split (r + 1) e).input.sum ≤ n := by simpa [Vertex.input] using he
  have hRi' : wordAct (webAct n) Ri o = some (eraseZeros (L ++ [p, 1, r, 1 + e] ++ R)) := by
    rw [hRi, ho, wordAct_splitWord' (L ++ [p, 1]) r (1 + e) R (by simp [add_assoc])]
    simp
  have hSRi : wordAct (webAct n) (Si ++ Ri) o =
      some (eraseZeros (L ++ [p, 1, r, 1, e] ++ R)) := by
    rw [wordAct_append, hRi', hSi, wordAct_splitWord' (L ++ [p, 1, r]) 1 e R (by simp)]
    simp
  have d₃ : whisk k [] (Si ++ Ri) (swapDown k L (.merge p 1) [] (.merge r 1) (e :: R)) ∈
      foamCells k n o (Mp ++ (Mi ++ (Si ++ Ri))) (Mo ++ Mp ++ (Si ++ Ri)) :=
    whisk_mem _ _ (swapDown_mem L (.merge p 1) [] (.merge r 1) (e :: R) w₁ w₂)
      (hSRi.trans (by simp [Vertex.input])) (by simp [hMp, hMi, Vertex.input])
      (by simp [hMp, hMo, Vertex.output])
  have u₃ : whisk k [] (Si ++ Ri) (swapUp k L (.merge p 1) [] (.merge r 1) (e :: R)) ∈
      foamCells k n o (Mo ++ Mp ++ (Si ++ Ri)) (Mp ++ (Mi ++ (Si ++ Ri))) :=
    whisk_mem _ _ (swapUp_mem L (.merge p 1) [] (.merge r 1) (e :: R) w₁ w₂)
      (hSRi.trans (by simp [Vertex.input])) (by simp [hMp, hMo, Vertex.output])
      (by simp [hMp, hMi, Vertex.input])
  have d₂ : whisk k Mo Ri (swapDown k L (.merge p 1) [r] (.split 1 e) R) ∈
      foamCells k n o (Mo ++ Mp ++ (Si ++ Ri)) (Mo ++ So ++ (Mp ++ Ri)) :=
    whisk_mem _ _ (swapDown_mem L (.merge p 1) [r] (.split 1 e) R w₁ w₃)
      (hRi'.trans (by simp [Vertex.input])) (by simp [hMp, hSi, Vertex.input])
      (by simp [hMp, hSo, Vertex.output])
  have u₂ : whisk k Mo Ri (swapUp k L (.merge p 1) [r] (.split 1 e) R) ∈
      foamCells k n o (Mo ++ So ++ (Mp ++ Ri)) (Mo ++ Mp ++ (Si ++ Ri)) :=
    whisk_mem _ _ (swapUp_mem L (.merge p 1) [r] (.split 1 e) R w₁ w₃)
      (hRi'.trans (by simp [Vertex.input])) (by simp [hMp, hSo, Vertex.output])
      (by simp [hMp, hSi, Vertex.input])
  have d₁ : whisk k (Mo ++ So) [] (swapDown k L (.merge p 1) [] (.split r (1 + e)) R) ∈
      foamCells k n o (Mo ++ So ++ (Mp ++ Ri)) (Mo ++ So ++ (Ro ++ Mp)) :=
    whisk_mem _ _ (swapDown_mem L (.merge p 1) [] (.split r (1 + e)) R w₁ w₄)
      (by simp [ho, Vertex.input, add_assoc]) (by simp [hMp, hRi, Vertex.input])
      (by simp [hMp, hRo, Vertex.output])
  have u₁ : whisk k (Mo ++ So) [] (swapUp k L (.merge p 1) [] (.split r (1 + e)) R) ∈
      foamCells k n o (Mo ++ So ++ (Ro ++ Mp)) (Mo ++ So ++ (Mp ++ Ri)) :=
    whisk_mem _ _ (swapUp_mem L (.merge p 1) [] (.split r (1 + e)) R w₁ w₄)
      (by simp [ho, Vertex.input, add_assoc]) (by simp [hMp, hRo, Vertex.output])
      (by simp [hMp, hRi, Vertex.input])
  have i₃ := (swapDown_mul_swapUp (k := k) L (.merge p 1) [] (.merge r 1) (e :: R) w₁ w₂).whisk
    (o := o) [] (Si ++ Ri) (hSRi.trans (by simp [Vertex.input]))
    (X := Mp ++ (Mi ++ (Si ++ Ri))) (Y := Mp ++ (Mi ++ (Si ++ Ri)))
    (by simp [hMp, hMi, Vertex.input]) (by simp [hMp, hMi, Vertex.input])
  have i₂ := (swapDown_mul_swapUp (k := k) L (.merge p 1) [r] (.split 1 e) R w₁ w₃).whisk
    (o := o) Mo Ri (hRi'.trans (by simp [Vertex.input]))
    (X := Mo ++ Mp ++ (Si ++ Ri)) (Y := Mo ++ Mp ++ (Si ++ Ri))
    (by simp [hMp, hSi, Vertex.input]) (by simp [hMp, hSi, Vertex.input])
  have i₁ := (swapDown_mul_swapUp (k := k) L (.merge p 1) [] (.split r (1 + e)) R w₁ w₄).whisk
    (o := o) (Mo ++ So) [] (by simp [ho, Vertex.input, add_assoc])
    (X := Mo ++ So ++ (Mp ++ Ri)) (Y := Mo ++ So ++ (Mp ++ Ri))
    (by simp [hMp, hRi, Vertex.input]) (by simp [hMp, hRi, Vertex.input])
  simp only [map_mul, map_one] at i₁ i₂ i₃
  have hSR := FoamEq.mul_nested d₃ u₃ i₃ (FoamEq.mul_nested d₂ u₂ i₂ i₁)
  -- the part inside, its image outside, and the exchanges on the right
  have mA : whisk k Mp [] (digonSeam k (L ++ [p, 1]) r 1 e R) ∈
      foamCells k n o (Mp ++ (Mi ++ (Si ++ Ri))) (Mp ++ Ti) :=
    whisk_mem _ _ (digonSeam_mem (L ++ [p, 1]) r 1 e R he) (by simp [ho])
      (by simp [hMi, hSi, hRi, splitRight]) (by simp [hTi])
  have mB : whisk k [] Mp (digonSeam k (L ++ [p + 1]) r 1 e R) ∈
      foamCells k n o (Mo ++ So ++ (Ro ++ Mp)) (To ++ Mp) :=
    whisk_mem _ _ (digonSeam_mem (L ++ [p + 1]) r 1 e R he)
      ((wordAct_mergeWord' L p 1 ((r + 1 + e) :: R) (by simp [ho]) hp).trans (by simp))
      (by simp [hMo, hSo, hRo, splitRight]) (by simp [hTo])
  have mT : swapDown k L (.merge p 1) [] (.split (r + 1) e) R ∈
      foamCells k n o (Mp ++ Ti) (To ++ Mp) := by
    simpa [ho, hMp, hTi, hTo, Vertex.input, Vertex.output] using
      swapDown_mem (k := k) (n := n) L (.merge p 1) [] (.split (r + 1) e) R w₁ w₅
  have iT : FoamEq k n o (To ++ Mp) (To ++ Mp)
      (swapUp k L (.merge p 1) [] (.split (r + 1) e) R *
        swapDown k L (.merge p 1) [] (.split (r + 1) e) R) 1 := by
    simpa [ho, hMp, hTo, Vertex.input, Vertex.output] using
      swapUp_mul_swapDown (k := k) (n := n) L (.merge p 1) [] (.split (r + 1) e) R w₁ w₅
  have h : FoamEq k n o (Mo ++ So ++ (Ro ++ Mp)) (Mp ++ Ti)
      (whisk k [] Mp (digonSeam k (L ++ [p + 1]) r 1 e R) *
        swapUp k L (.merge p 1) [] (.split (r + 1) e) R)
      (whisk k (Mo ++ So) [] (swapUp k L (.merge p 1) [] (.split r (1 + e)) R) *
        whisk k Mo Ri (swapUp k L (.merge p 1) [r] (.split 1 e) R) *
        whisk k [] (Si ++ Ri) (swapUp k L (.merge p 1) [] (.merge r 1) (e :: R)) *
        whisk k Mp [] (digonSeam k (L ++ [p, 1]) r 1 e R)) := by
    have m := merge_passes_digonSeam (k := k) (n := n) (L := L) (R := R) p 1 r 1 e hp he
    simp only [digonSeam, splitRight, hMp, hMo, hSi, hSo, hRi, hRo, hTi, map_mul,
      whisk_whisk, List.append_assoc, List.cons_append, List.nil_append, List.append_nil, mul_assoc,
      ho] at m ⊢
    exact m
  have sq := FoamEq.turn_square (mul_mem_cells d₃ (mul_mem_cells d₂ d₁)) mA mB mT hSR iT
    (by simpa only [mul_assoc] using h)
  simp only [splitRight, hMp, hMi, hMo, hSi, hSo, hRi, hTo, ho, List.append_assoc,
    List.cons_append, List.nil_append, mul_assoc] at sq ⊢
  exact sq

end FoamCat
