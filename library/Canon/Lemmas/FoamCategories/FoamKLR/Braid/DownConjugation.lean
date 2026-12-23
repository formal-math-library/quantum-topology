/-
The isomorphism on either side of the square in the term through `E_{i+1} E_{i+1} E_i`.
-/
import Canon.Lemmas.FoamCategories.FoamKLR.Braid.DownSlides
import Canon.Lemmas.FoamCategories.FoamKLR.Braid.NormalFormDown

/-!
# The isomorphism beside the square

For a web `Z` on the uprights `f + 1`, `1` the lowest split slides below the merge of `A`, `1`
and `Z`, joins the split under it, and the merges exchange. For `Z` the square `I` this is
`toNormalDown`.

* `FoamCat.downConj`, `FoamCat.downConjBack`: the isomorphism and its inverse.
* `FoamCat.toNormalDown_conj`: the case of the square `I`.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The webs around `Z` of three rungs go to the normal web around `Z`. -/
noncomputable def downConj (k : Type u) [CommRing k] (n : ℕ) (L : List ℕ) (A f c : ℕ)
    (R : List ℕ) (Z : List WebStep) : FoamCell k :=
  whisk k (mergeWord (L ++ [A + 1]) (f + 1) 1) (splitWord (L ++ [A, f + 1]) 1 (1 + c))
      (slideBack k n (eraseZeros L) (mergeWord [] A 1 ++ Z) (eraseZeros [A, f + 1, 1]) []
        (eraseZeros R) (splitWord [] 1 c) (eraseZeros [c + 1])) *
    whisk k (mergeWord (L ++ [A + 1]) (f + 1) 1 ++ mergeWord L A 1 ++
        Z.map (WebStep.shift (eraseZeros L).length)) []
      (pieceCell k (L ++ [A, f + 1]) (.coassoc 1 1 c) R) *
    whisk k [] (Z.map (WebStep.shift (eraseZeros L).length) ++ splitLeft (L ++ [A, f + 1]) 1 1 c)
      (pieceCell k L (.interchangeInv (.merge A 1) [] (.merge (f + 1) 1)) (c :: R))

/-- The inverse of `downConj`. -/
noncomputable def downConjBack (k : Type u) [CommRing k] (n : ℕ) (L : List ℕ) (A f c : ℕ)
    (R : List ℕ) (Z : List WebStep) : FoamCell k :=
  whisk k [] (Z.map (WebStep.shift (eraseZeros L).length) ++ splitLeft (L ++ [A, f + 1]) 1 1 c)
      (pieceCell k L (.interchange (.merge A 1) [] (.merge (f + 1) 1)) (c :: R)) *
    whisk k (mergeWord (L ++ [A + 1]) (f + 1) 1 ++ mergeWord L A 1 ++
        Z.map (WebStep.shift (eraseZeros L).length)) []
      (pieceCell k (L ++ [A, f + 1]) (.assoc 1 1 c) R) *
    whisk k (mergeWord (L ++ [A + 1]) (f + 1) 1) (splitWord (L ++ [A, f + 1]) 1 (1 + c))
      (slideWords k n (eraseZeros L) (mergeWord [] A 1 ++ Z) (eraseZeros [A, f + 1, 1]) []
        (eraseZeros R) (splitWord [] 1 c) (eraseZeros [c + 1]))

variable {L : List ℕ} {A f c : ℕ} {R : List ℕ} {Z : List WebStep}

/-- The labels above the lowest split. -/
theorem wordAct_conjBase :
    wordAct (webAct n) (splitWord (L ++ [A, f + 1]) 1 (1 + c))
        (some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))) =
      some (eraseZeros (L ++ [A, f + 1, 1, c + 1] ++ R)) := by
  rw [wordAct_splitWord' (L ++ [A, f + 1]) 1 (1 + c) R
    (by simp [show 1 + (1 + c) = c + 2 by omega])]
  simp [add_comm 1 c]

/-- The labels of the merge above `Z`. -/
theorem wordAct_conjLocal (hA : A + 1 ≤ n)
    (hZ : wordAct (webAct n) Z (some (eraseZeros [A, f + 1, 1])) =
      some (eraseZeros [A, 1, f + 1])) :
    wordAct (webAct n) (mergeWord [] A 1 ++ Z) (some (eraseZeros [A, f + 1, 1])) =
      some (eraseZeros [A + 1, f + 1]) := by
  rw [wordAct_append, hZ, wordAct_mergeWord' [] A 1 [f + 1] (by simp) hA]
  simp

/-- The labels below the two merges. -/
theorem wordAct_conjMerges
    (hZ : wordAct (webAct n) Z (some (eraseZeros [A, f + 1, 1])) =
      some (eraseZeros [A, 1, f + 1])) :
    wordAct (webAct n)
        (Z.map (WebStep.shift (eraseZeros L).length) ++ splitLeft (L ++ [A, f + 1]) 1 1 c)
        (some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))) =
      some (eraseZeros (L ++ [A, 1, f + 1, 1] ++ c :: R)) := by
  have := wordAct_splitLeft (n := n) (L ++ [A, f + 1]) 1 1 c R
  simp only [show 1 + 1 + c = c + 2 by omega, List.append_assoc, List.cons_append,
    List.nil_append] at this
  rw [wordAct_append]
  simp only [List.append_assoc, List.cons_append, List.nil_append, this]
  have e := wordAct_beside hZ (eraseZeros L) (eraseZeros (1 :: c :: R)) rfl
  simp only [← eraseZeros_append, List.append_assoc, List.cons_append, List.nil_append] at e
  exact e

/-- The isomorphism is made of foams. -/
theorem downConj_mem (hA : A + 1 ≤ n) (hf : f + 2 ≤ n)
    (hZ : wordAct (webAct n) Z (some (eraseZeros [A, f + 1, 1])) =
      some (eraseZeros [A, 1, f + 1])) :
    downConj k n L A f c R Z ∈ foamCells k n (some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
        (mergeWord (L ++ [A + 1]) (f + 1) 1 ++ splitWord (L ++ [A + 1, f + 1]) 1 c ++
          mergeWord L A 1 ++ Z.map (WebStep.shift (eraseZeros L).length) ++
          splitWord (L ++ [A, f + 1]) 1 (1 + c))
        (mergeWord L A 1 ++ mergeWord (L ++ [A, 1]) (f + 1) 1 ++
          Z.map (WebStep.shift (eraseZeros L).length) ++ splitLeft (L ++ [A, f + 1]) 1 1 c) ∧
      downConjBack k n L A f c R Z ∈
        foamCells k n (some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
          (mergeWord L A 1 ++ mergeWord (L ++ [A, 1]) (f + 1) 1 ++
            Z.map (WebStep.shift (eraseZeros L).length) ++ splitLeft (L ++ [A, f + 1]) 1 1 c)
          (mergeWord (L ++ [A + 1]) (f + 1) 1 ++ splitWord (L ++ [A + 1, f + 1]) 1 c ++
            mergeWord L A 1 ++ Z.map (WebStep.shift (eraseZeros L).length) ++
            splitWord (L ++ [A, f + 1]) 1 (1 + c)) := by
  have hw := wordAct_conjLocal hA hZ
  have hz : wordAct (webAct n) (splitWord [] 1 c) (some (eraseZeros [c + 1])) =
      some (eraseZeros [1, c]) := by
    simpa using wordAct_splitWord' (n := n) [] 1 c [] (by simp [add_comm 1 c])
  have hs := slideWords_mem (k := k) (M := []) (R := eraseZeros R) (eraseZeros L) hw hz
  have hb := slideBack_mem (k := k) (M := []) (R := eraseZeros R) (eraseZeros L) hw hz
  have hm := pieceCell_interchange_mem (k := k) (n := n) L (.merge A 1) [] (.merge (f + 1) 1)
    (c :: R) hA (show f + 1 + 1 ≤ n by omega)
  simp only [List.map_append, List.length_nil, Nat.add_zero, List.append_nil] at hs hb
  simp only [← List.length_append, ← eraseZeros_append, map_shift_mergeWord, map_shift_splitWord,
    List.append_assoc, List.cons_append, List.nil_append, List.append_nil] at hs hb
  simp only [Vertex.word, Vertex.input, Vertex.output, eraseZeros_nil, List.append_assoc,
    List.cons_append, List.nil_append, List.append_nil] at hm
  constructor
  · exact mul_mem_cells
      (y := mergeWord (L ++ [A + 1]) (f + 1) 1 ++ mergeWord L A 1 ++
        Z.map (WebStep.shift (eraseZeros L).length) ++ splitLeft (L ++ [A, f + 1]) 1 1 c)
      (mul_mem_cells
        (y := mergeWord (L ++ [A + 1]) (f + 1) 1 ++ mergeWord L A 1 ++
          Z.map (WebStep.shift (eraseZeros L).length) ++ splitRight (L ++ [A, f + 1]) 1 1 c)
        (whisk_mem _ _ hb (wordAct_conjBase.trans (by simp)) (by simp) (by simp [splitRight]))
        (whisk_mem _ _ (pieceCell_coassoc_mem (L ++ [A, f + 1]) 1 1 c R)
          (by simp [show 1 + 1 + c = c + 2 by omega]) (by simp) (by simp)))
      (whisk_mem _ _ hm.2 ((wordAct_conjMerges hZ).trans (by simp)) (by simp) (by simp))
  · exact mul_mem_cells
      (y := mergeWord (L ++ [A + 1]) (f + 1) 1 ++ mergeWord L A 1 ++
        Z.map (WebStep.shift (eraseZeros L).length) ++ splitRight (L ++ [A, f + 1]) 1 1 c)
      (mul_mem_cells
        (y := mergeWord (L ++ [A + 1]) (f + 1) 1 ++ mergeWord L A 1 ++
          Z.map (WebStep.shift (eraseZeros L).length) ++ splitLeft (L ++ [A, f + 1]) 1 1 c)
        (whisk_mem _ _ hm.1 ((wordAct_conjMerges hZ).trans (by simp)) (by simp) (by simp))
        (whisk_mem _ _ (pieceCell_assoc_mem (L ++ [A, f + 1]) 1 1 c R)
          (by simp [show 1 + 1 + c = c + 2 by omega]) (by simp) (by simp)))
      (whisk_mem _ _ hs (wordAct_conjBase.trans (by simp)) (by simp [splitRight]) (by simp))

/-- The two composites are inverse to each other. -/
theorem downConj_mul_back (hA : A + 1 ≤ n) (hf : f + 2 ≤ n) (hc : c + 2 ≤ n)
    (hZ : wordAct (webAct n) Z (some (eraseZeros [A, f + 1, 1])) =
      some (eraseZeros [A, 1, f + 1])) :
    FoamEq k n (some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
        (mergeWord (L ++ [A + 1]) (f + 1) 1 ++ splitWord (L ++ [A + 1, f + 1]) 1 c ++
          mergeWord L A 1 ++ Z.map (WebStep.shift (eraseZeros L).length) ++
          splitWord (L ++ [A, f + 1]) 1 (1 + c))
        (mergeWord (L ++ [A + 1]) (f + 1) 1 ++ splitWord (L ++ [A + 1, f + 1]) 1 c ++
          mergeWord L A 1 ++ Z.map (WebStep.shift (eraseZeros L).length) ++
          splitWord (L ++ [A, f + 1]) 1 (1 + c))
        (downConj k n L A f c R Z * downConjBack k n L A f c R Z) 1 ∧
      FoamEq k n (some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
        (mergeWord L A 1 ++ mergeWord (L ++ [A, 1]) (f + 1) 1 ++
          Z.map (WebStep.shift (eraseZeros L).length) ++ splitLeft (L ++ [A, f + 1]) 1 1 c)
        (mergeWord L A 1 ++ mergeWord (L ++ [A, 1]) (f + 1) 1 ++
          Z.map (WebStep.shift (eraseZeros L).length) ++ splitLeft (L ++ [A, f + 1]) 1 1 c)
        (downConjBack k n L A f c R Z * downConj k n L A f c R Z) 1 := by
  have hw := wordAct_conjLocal hA hZ
  have hz : wordAct (webAct n) (splitWord [] 1 c) (some (eraseZeros [c + 1])) =
      some (eraseZeros [1, c]) := by
    simpa using wordAct_splitWord' (n := n) [] 1 c [] (by simp [add_comm 1 c])
  have is := slideWords_mul_slideBack (k := k) (M := []) (R := eraseZeros R) (eraseZeros L) hw hz
  have hs := slideWords_mem (k := k) (M := []) (R := eraseZeros R) (eraseZeros L) hw hz
  have hb := slideBack_mem (k := k) (M := []) (R := eraseZeros R) (eraseZeros L) hw hz
  have hm := pieceCell_interchange_mem (k := k) (n := n) L (.merge A 1) [] (.merge (f + 1) 1)
    (c :: R) hA (show f + 1 + 1 ≤ n by omega)
  have im := pieceCell_interchange_mul (k := k) (n := n) L (.merge A 1) [] (.merge (f + 1) 1)
    (c :: R) hA (show f + 1 + 1 ≤ n by omega)
  have ic := coassoc_mul_assoc (k := k) (n := n) (L ++ [A, f + 1]) 1 1 c R (by omega)
  have ia := assoc_mul_coassoc (k := k) (n := n) (L ++ [A, f + 1]) 1 1 c R (by omega)
  simp only [List.map_append, List.length_nil, Nat.add_zero, List.append_nil] at hs hb is
  simp only [← List.length_append, ← eraseZeros_append, map_shift_mergeWord, map_shift_splitWord,
    List.append_assoc, List.cons_append, List.nil_append, List.append_nil] at hs hb is
  simp only [Vertex.word, Vertex.input, Vertex.output, eraseZeros_nil, List.append_assoc,
    List.cons_append, List.nil_append, List.append_nil] at hm im
  have mb := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
    (mergeWord (L ++ [A + 1]) (f + 1) 1) (splitWord (L ++ [A, f + 1]) 1 (1 + c)) hb
    (wordAct_conjBase.trans (by simp)) rfl rfl
  have ms := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
    (mergeWord (L ++ [A + 1]) (f + 1) 1) (splitWord (L ++ [A, f + 1]) 1 (1 + c)) hs
    (wordAct_conjBase.trans (by simp)) rfl rfl
  have ma := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
    (mergeWord (L ++ [A + 1]) (f + 1) 1 ++ mergeWord L A 1 ++
      Z.map (WebStep.shift (eraseZeros L).length)) []
    (pieceCell_assoc_mem (k := k) (n := n) (L ++ [A, f + 1]) 1 1 c R)
    (by simp [show 1 + 1 + c = c + 2 by omega]) rfl rfl
  have mc := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
    (mergeWord (L ++ [A + 1]) (f + 1) 1 ++ mergeWord L A 1 ++
      Z.map (WebStep.shift (eraseZeros L).length)) []
    (pieceCell_coassoc_mem (k := k) (n := n) (L ++ [A, f + 1]) 1 1 c R)
    (by simp [show 1 + 1 + c = c + 2 by omega]) rfl rfl
  have mm := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))) []
    (Z.map (WebStep.shift (eraseZeros L).length) ++ splitLeft (L ++ [A, f + 1]) 1 1 c) hm.1
    ((wordAct_conjMerges hZ).trans (by simp)) rfl rfl
  have mm' := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))) []
    (Z.map (WebStep.shift (eraseZeros L).length) ++ splitLeft (L ++ [A, f + 1]) 1 1 c) hm.2
    ((wordAct_conjMerges hZ).trans (by simp)) rfl rfl
  have e₁ := is.2.whisk (mergeWord (L ++ [A + 1]) (f + 1) 1)
    (splitWord (L ++ [A, f + 1]) 1 (1 + c)) (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
    (wordAct_conjBase.trans (by simp)) rfl rfl
  have e₁' := is.1.whisk (mergeWord (L ++ [A + 1]) (f + 1) 1)
    (splitWord (L ++ [A, f + 1]) 1 (1 + c)) (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
    (wordAct_conjBase.trans (by simp)) rfl rfl
  have e₂ := ic.whisk (mergeWord (L ++ [A + 1]) (f + 1) 1 ++ mergeWord L A 1 ++
      Z.map (WebStep.shift (eraseZeros L).length)) []
    (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
    (by simp [show 1 + 1 + c = c + 2 by omega]) rfl rfl
  have e₂' := ia.whisk (mergeWord (L ++ [A + 1]) (f + 1) 1 ++ mergeWord L A 1 ++
      Z.map (WebStep.shift (eraseZeros L).length)) []
    (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
    (by simp [show 1 + 1 + c = c + 2 by omega]) rfl rfl
  have e₃ := im.2.whisk []
    (Z.map (WebStep.shift (eraseZeros L).length) ++ splitLeft (L ++ [A, f + 1]) 1 1 c)
    (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
    ((wordAct_conjMerges hZ).trans (by simp)) rfl rfl
  have e₃' := im.1.whisk []
    (Z.map (WebStep.shift (eraseZeros L).length) ++ splitLeft (L ++ [A, f + 1]) 1 1 c)
    (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
    ((wordAct_conjMerges hZ).trans (by simp)) rfl rfl
  simp only [downConj, downConjBack, splitRight, map_mul, map_one, List.append_assoc,
    List.cons_append, List.nil_append, List.append_nil, mul_assoc]
    at mb ms ma mc mm mm' e₁ e₁' e₂ e₂' e₃ e₃' ⊢
  constructor
  · have s₁ := (FoamEq.mul_left (mul_mem_cells mb mc) e₃).mul_right (mul_mem_cells ma ms)
    have s₂ := (FoamEq.mul_left mb e₂).mul_right ms
    simp only [mul_assoc, one_mul] at s₁ s₂
    exact s₁.trans (s₂.trans e₁)
  · have s₁ := (FoamEq.mul_left (mul_mem_cells mm ma) e₁').mul_right (mul_mem_cells mc mm')
    have s₂ := (FoamEq.mul_left mm e₂').mul_right mm'
    simp only [mul_assoc, one_mul] at s₁ s₂
    exact s₁.trans (s₂.trans e₃')

end FoamCat
