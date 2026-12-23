/-
The digon of the crossing of two rungs passes a merge to its right.
-/
import Canon.Lemmas.FoamCategories.FoamKLR.Braid.SquarePastMerge

/-!
# The digon passes a merge to its right

* `FoamCat.digon_past_merge`: the cap and cup on the digon pass the merge.
* `FoamCat.coassoc_past_merges`: the seam crossings of splits below pass the slide.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

variable {L : List ℕ} {A f : ℕ} {R : List ℕ}

/-- The cap and cup of a digon on a 2-edge pass a merge to its right. -/
theorem capCup_past_merge (h : 2 ≤ n) (hf : f + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [2, f, 1] ++ R)))
      (mergeWord L 1 1 ++ splitWord L 1 1 ++ mergeWord (L ++ [2]) f 1)
      (mergeWord (L ++ [2]) f 1 ++ (mergeWord L 1 1 ++ splitWord L 1 1))
      (whisk k [] (mergeWord (L ++ [2]) f 1)
          (pieceCell k L (.cap 1 1) ((f + 1) :: R) * pieceCell k L (.cup 1 1) ((f + 1) :: R)) *
        (whisk k (mergeWord L 1 1) []
            (pieceCell k L (.interchange (.split 1 1) [] (.merge f 1)) R) *
          whisk k [] (splitWord L 1 1)
            (pieceCell k L (.interchange (.merge 1 1) [] (.merge f 1)) R)))
      (whisk k (mergeWord L 1 1) []
          (pieceCell k L (.interchange (.split 1 1) [] (.merge f 1)) R) *
        whisk k [] (splitWord L 1 1)
          (pieceCell k L (.interchange (.merge 1 1) [] (.merge f 1)) R) *
        whisk k (mergeWord (L ++ [2]) f 1) []
          (pieceCell k L (.cap 1 1) (f :: 1 :: R) * pieceCell k L (.cup 1 1) (f :: 1 :: R))) := by
  have as : wordAct (webAct n) (splitWord [] 1 1) (some (eraseZeros [2])) =
      some (eraseZeros [1, 1]) := by simpa using wordAct_splitWord' (n := n) [] 1 1 [] rfl
  have ad : wordAct (webAct n) (mergeWord [] 1 1) (some (eraseZeros [1, 1])) =
      some (eraseZeros [2]) := by
    simpa using wordAct_mergeWord' [] 1 1 [] rfl (show 1 + 1 ≤ n by omega)
  have aw := wordAct_append_of_eq as ad
  have az : wordAct (webAct n) (mergeWord [] f 1) (some (eraseZeros [f, 1])) =
      some (eraseZeros [f + 1]) := by simpa using wordAct_mergeWord' [] f 1 [] rfl hf
  have hσ := mul_mem_cells (k := k)
    (pieceCell_cap_mem (k := k) (n := n) [] 1 1 [] (show 1 + 1 ≤ n by omega))
    (pieceCell_cup_mem (k := k) (n := n) [] 1 1 [] (show 1 + 1 ≤ n by omega))
  have e := slideWords_natural_left (k := k) (M := []) (R := eraseZeros R) (eraseZeros L) aw aw az
    (by simpa using hσ)
  have h₁ := slideWords_word (k := k) (n := n) (u := .merge 1 1) (v := .merge f 1)
    (show 1 + 1 ≤ n by omega) hf L [] [] [] [] [] R rfl rfl
  have h₂ := slideWords_word (k := k) (n := n) (u := .split 1 1) (v := .merge f 1)
    trivial hf L [] [] [] [] [] R rfl rfl
  simp only [Vertex.word, Vertex.input, List.append_nil, List.nil_append, eraseZeros_nil,
    Nat.reduceAdd] at h₁ h₂
  rw [slideWords_append_left (eraseZeros L) (M := []) (R := eraseZeros R) _ _ as ad, h₁, h₂] at e
  simp only [List.map_append, List.length_nil, Nat.add_zero, List.append_nil, map_mul] at e
  simp only [← List.length_append, ← eraseZeros_append, map_shift_mergeWord, map_shift_splitWord,
    sheeted_pieceCell', List.append_assoc, List.cons_append, List.nil_append, List.append_nil] at e
  simp only [map_mul, List.append_assoc, List.cons_append, List.nil_append]
  exact e

/-- The cap and cup of a digon, conjugated by the slide of its merge, are the cap and cup
conjugated by the slide of its split. -/
theorem capCup_conj (h : 2 ≤ n) (hf : f + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [2, f, 1] ++ R)))
      (mergeWord L 1 1 ++ mergeWord (L ++ [1, 1]) f 1 ++ splitWord L 1 1)
      (mergeWord L 1 1 ++ mergeWord (L ++ [1, 1]) f 1 ++ splitWord L 1 1)
      (whisk k [] (splitWord L 1 1)
          (pieceCell k L (.interchange (.merge 1 1) [] (.merge f 1)) R) *
        whisk k (mergeWord (L ++ [2]) f 1) []
          (pieceCell k L (.cap 1 1) (f :: 1 :: R) * pieceCell k L (.cup 1 1) (f :: 1 :: R)) *
        whisk k [] (splitWord L 1 1)
          (pieceCell k L (.interchangeInv (.merge 1 1) [] (.merge f 1)) R))
      (whisk k (mergeWord L 1 1) []
          (pieceCell k L (.interchangeInv (.split 1 1) [] (.merge f 1)) R) *
        whisk k [] (mergeWord (L ++ [2]) f 1)
          (pieceCell k L (.cap 1 1) ((f + 1) :: R) * pieceCell k L (.cup 1 1) ((f + 1) :: R)) *
        whisk k (mergeWord L 1 1) []
          (pieceCell k L (.interchange (.split 1 1) [] (.merge f 1)) R)) := by
  have hd : Vertex.WeakFits n (.merge 1 1) := show 1 + 1 ≤ n by omega
  have hq : Vertex.WeakFits n (.merge f 1) := hf
  have ws : wordAct (webAct n) (splitWord L 1 1) (some (eraseZeros (L ++ [2, f, 1] ++ R))) =
      some (eraseZeros (L ++ [1, 1, f, 1] ++ R)) := by
    rw [wordAct_splitWord' L 1 1 (f :: 1 :: R) (by simp)]
    simp
  have nat := capCup_past_merge (k := k) (L := L) (R := R) h hf
  have jS := ((pieceCell_interchange_mul (k := k) L (.split 1 1) [] (.merge f 1) R trivial
    hq).2).whisk (mergeWord L 1 1) []
    (o := some (eraseZeros (L ++ [2, f, 1] ++ R))) (by simp [Vertex.input]) rfl rfl
  have jD := ((pieceCell_interchange_mul (k := k) L (.merge 1 1) [] (.merge f 1) R hd
    hq).1).whisk [] (splitWord L 1 1)
    (o := some (eraseZeros (L ++ [2, f, 1] ++ R))) (ws.trans (by simp [Vertex.input])) rfl rfl
  have mS := whisk_mem (o := some (eraseZeros (L ++ [2, f, 1] ++ R))) (mergeWord L 1 1) []
    (pieceCell_interchange_mem (k := k) (n := n) L (.split 1 1) [] (.merge f 1) R trivial
      hq).2 (by simp [Vertex.input]) rfl rfl
  have mS' := whisk_mem (o := some (eraseZeros (L ++ [2, f, 1] ++ R))) (mergeWord L 1 1) []
    (pieceCell_interchange_mem (k := k) (n := n) L (.split 1 1) [] (.merge f 1) R trivial
      hq).1 (by simp [Vertex.input]) rfl rfl
  have mD := whisk_mem (o := some (eraseZeros (L ++ [2, f, 1] ++ R))) [] (splitWord L 1 1)
    (pieceCell_interchange_mem (k := k) (n := n) L (.merge 1 1) [] (.merge f 1) R hd hq).1
    (ws.trans (by simp [Vertex.input])) rfl rfl
  have mD' := whisk_mem (o := some (eraseZeros (L ++ [2, f, 1] ++ R))) [] (splitWord L 1 1)
    (pieceCell_interchange_mem (k := k) (n := n) L (.merge 1 1) [] (.merge f 1) R hd hq).2
    (ws.trans (by simp [Vertex.input])) rfl rfl
  have hcc : ∀ R' : List ℕ, pieceCell k L (.cap 1 1) R' * pieceCell k L (.cup 1 1) R' ∈
      foamCells k n (some (eraseZeros (L ++ [1 + 1] ++ R')))
        (mergeWord L 1 1 ++ splitWord L 1 1) (mergeWord L 1 1 ++ splitWord L 1 1) := fun R' =>
    mul_mem_cells (pieceCell_cap_mem L 1 1 R' (by omega)) (pieceCell_cup_mem L 1 1 R' (by omega))
  have mC := whisk_mem (o := some (eraseZeros (L ++ [2, f, 1] ++ R))) (mergeWord (L ++ [2]) f 1) []
    (hcc (f :: 1 :: R)) (by simp) rfl rfl
  have mE := whisk_mem (o := some (eraseZeros (L ++ [2, f, 1] ++ R))) []
    (mergeWord (L ++ [2]) f 1) (hcc ((f + 1) :: R))
    (by rw [wordAct_mergeWord' (L ++ [2]) f 1 R (by simp) hf]; simp) rfl rfl
  simp only [map_mul, map_one, Vertex.word, Vertex.input, Vertex.output,
    List.append_assoc, List.cons_append, List.nil_append, List.append_nil, eraseZeros_nil,
    Nat.reduceAdd] at nat jS jD mS mS' mD mD' mC mE ⊢
  have s₃ := (jS.mul_right (mul_mem_cells mD (mul_mem_cells mC mD'))).symm
  have s₄ := (FoamEq.mul_left mS nat.symm).mul_right mD'
  have s₅ := FoamEq.mul_left (mul_mem_cells (mul_mem_cells mS mE) mS') jD
  simp only [mul_assoc, one_mul, mul_one] at s₃ s₄ s₅ ⊢
  exact s₃.trans (s₄.trans s₅)

/-- The cap and cup on the digon, moved past the merge `f`, `1`, are those of `R3KLR1`. -/
theorem digon_past_merge (hA : A + 2 ≤ n) (hf : f + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, 2, f, 1] ++ R)))
      (mergeRight L A 1 1 ++ mergeWord (L ++ [A, 1, 1]) f 1 ++ splitWord (L ++ [A]) 1 1)
      (mergeRight L A 1 1 ++ mergeWord (L ++ [A, 1, 1]) f 1 ++ splitWord (L ++ [A]) 1 1)
      (whisk k [] (splitWord (L ++ [A]) 1 1) (rightMergesSlide k L A f R) *
        whisk k (mergeWord (L ++ [A + 2]) f 1 ++ mergeWord L A 2) []
          (pieceCell k (L ++ [A]) (.cap 1 1) (f :: 1 :: R) *
            pieceCell k (L ++ [A]) (.cup 1 1) (f :: 1 :: R)) *
        whisk k [] (splitWord (L ++ [A]) 1 1) (rightMergesSlideBack k L A f R))
      (whisk k (mergeRight L A 1 1) []
          (pieceCell k (L ++ [A]) (.interchangeInv (.split 1 1) [] (.merge f 1)) R) *
        whisk k (mergeWord L A 2) (mergeWord (L ++ [A, 2]) f 1)
          (pieceCell k (L ++ [A]) (.cap 1 1) ((f + 1) :: R) *
            pieceCell k (L ++ [A]) (.cup 1 1) ((f + 1) :: R)) *
        whisk k (mergeRight L A 1 1) []
          (pieceCell k (L ++ [A]) (.interchange (.split 1 1) [] (.merge f 1)) R)) := by
  have hq : Vertex.WeakFits n (.merge f 1) := hf
  have wd : wordAct (webAct n) (mergeWord (L ++ [A]) 1 1 ++ splitWord (L ++ [A]) 1 1)
      (some (eraseZeros (L ++ [A, 2, f, 1] ++ R))) =
      some (eraseZeros (L ++ [A, 2, f, 1] ++ R)) := by
    rw [wordAct_append, wordAct_splitWord' (L ++ [A]) 1 1 (f :: 1 :: R) (by simp),
      wordAct_mergeWord' (L ++ [A]) 1 1 (f :: 1 :: R) (by simp) (by omega)]
    simp
  have ws : wordAct (webAct n) (splitWord (L ++ [A]) 1 1)
      (some (eraseZeros (L ++ [A, 2, f, 1] ++ R))) =
      some (eraseZeros (L ++ [A, 1, 1, f, 1] ++ R)) := by
    rw [wordAct_splitWord' (L ++ [A]) 1 1 (f :: 1 :: R) (by simp)]
    simp
  have hcc := mul_mem_cells (k := k)
    (pieceCell_cap_mem (k := k) (n := n) (L ++ [A]) 1 1 (f :: 1 :: R) (show 1 + 1 ≤ n by omega))
    (pieceCell_cup_mem (k := k) (n := n) (L ++ [A]) 1 1 (f :: 1 :: R) (show 1 + 1 ≤ n by omega))
  simp only [List.append_assoc, List.cons_append, List.nil_append, Nat.reduceAdd] at hcc
  have mU := (pieceCell_interchange_mem (k := k) (n := n) L (.merge A 2) [] (.merge f 1) R hA hq).1
  simp only [Vertex.word, Vertex.input, Vertex.output, eraseZeros_nil, List.append_assoc,
    List.cons_append, List.nil_append] at mU
  have hex := FoamEq.exchange (o := some (eraseZeros (L ++ [A, 2, f, 1] ++ R)))
    (o' := some (eraseZeros (L ++ [A, 2, f, 1] ++ R)))
    (p := pieceCell k L (.interchange (.merge A 2) [] (.merge f 1)) R)
    (by simpa [List.append_assoc] using hcc) wd (by simpa [List.append_assoc] using mU)
  have jU := ((pieceCell_interchange_mul (k := k) L (.merge A 2) [] (.merge f 1) R hA hq).1).whisk
    [] (mergeWord (L ++ [A]) 1 1 ++ splitWord (L ++ [A]) 1 1)
    (o := some (eraseZeros (L ++ [A, 2, f, 1] ++ R))) (wd.trans (by simp [Vertex.input])) rfl rfl
  have conj := (capCup_conj (k := k) (L := L ++ [A]) (R := R) (show 2 ≤ n by omega) hf).whisk
    (mergeWord L A 2) [] (o := some (eraseZeros (L ++ [A, 2, f, 1] ++ R))) (by simp) rfl rfl
  have hd : Vertex.WeakFits n (.merge 1 1) := show 1 + 1 ≤ n by omega
  have mD := whisk_mem (o := some (eraseZeros (L ++ [A, 2, f, 1] ++ R))) (mergeWord L A 2)
    (splitWord (L ++ [A]) 1 1)
    (pieceCell_interchange_mem (k := k) (n := n) (L ++ [A]) (.merge 1 1) [] (.merge f 1) R hd hq).1
    (ws.trans (by simp [Vertex.input])) rfl rfl
  have mD' := whisk_mem (o := some (eraseZeros (L ++ [A, 2, f, 1] ++ R))) (mergeWord L A 2)
    (splitWord (L ++ [A]) 1 1)
    (pieceCell_interchange_mem (k := k) (n := n) (L ++ [A]) (.merge 1 1) [] (.merge f 1) R hd hq).2
    (ws.trans (by simp [Vertex.input])) rfl rfl
  have mB := whisk_mem (o := some (eraseZeros (L ++ [A, 2, f, 1] ++ R))) []
    (mergeWord (L ++ [A]) 1 1 ++ splitWord (L ++ [A]) 1 1)
    (pieceCell_interchange_mem (k := k) (n := n) L (.merge A 2) [] (.merge f 1) R hA hq).2
    (wd.trans (by simp [Vertex.input])) rfl rfl
  have mC := whisk_mem (o := some (eraseZeros (L ++ [A, 2, f, 1] ++ R)))
    (mergeWord L A 2 ++ mergeWord (L ++ [A, 2]) f 1) [] hcc (by simp) rfl rfl
  simp only [map_mul, map_one, Vertex.word, Vertex.input, Vertex.output, rightMergesSlide,
    rightMergesSlideBack, placed, mergeRight, whisk_whisk, List.append_assoc, List.cons_append,
    List.nil_append, List.append_nil, eraseZeros_nil, Nat.reduceAdd]
    at hex jU conj mD mD' mB mC ⊢
  -- the exchange above the digon cancels
  have s₁ := (FoamEq.mul_left mD hex).mul_right (mul_mem_cells mB mD')
  have s₂ := (FoamEq.mul_left (mul_mem_cells mD mC) jU).mul_right mD'
  simp only [mul_assoc, mul_one] at s₁ s₂ conj ⊢
  exact s₁.trans (s₂.trans conj)

/-- The slides of the merges of a rung `2` past a merge to their right are foams. -/
theorem rightMergesSlide_mem (hA : A + 2 ≤ n) (hf : f + 1 ≤ n) :
    rightMergesSlide k L A f R ∈
      foamCells k n (some (eraseZeros (L ++ [A, 1, 1, f, 1] ++ R)))
        (mergeRight L A 1 1 ++ mergeWord (L ++ [A, 1, 1]) f 1)
        (mergeWord (L ++ [A + 2]) f 1 ++ mergeRight L A 1 1) ∧
      rightMergesSlideBack k L A f R ∈
      foamCells k n (some (eraseZeros (L ++ [A, 1, 1, f, 1] ++ R)))
        (mergeWord (L ++ [A + 2]) f 1 ++ mergeRight L A 1 1)
        (mergeRight L A 1 1 ++ mergeWord (L ++ [A, 1, 1]) f 1) := by
  have hq : Vertex.WeakFits n (.merge f 1) := hf
  have w₂ : wordAct (webAct n) (mergeWord (L ++ [A]) 1 1)
      (some (eraseZeros (L ++ [A, 1, 1, f, 1] ++ R))) =
      some (eraseZeros (L ++ [A, 2, f, 1] ++ R)) := by
    rw [wordAct_mergeWord' (L ++ [A]) 1 1 (f :: 1 :: R) (by simp) (by omega)]
    simp
  have hd := pieceCell_interchange_mem (k := k) (n := n) (L ++ [A]) (.merge 1 1) [] (.merge f 1) R
    (show 1 + 1 ≤ n by omega) hq
  have hU := pieceCell_interchange_mem (k := k) (n := n) L (.merge A 2) [] (.merge f 1) R hA hq
  constructor
  · exact mul_mem_cells (y := mergeWord L A 2 ++ mergeWord (L ++ [A, 2]) f 1 ++
        mergeWord (L ++ [A]) 1 1)
      (placed_mem _ _ hd.1 (by simp [Vertex.input])
        (by simp [Vertex.word, Vertex.input, mergeRight])
        (by simp [Vertex.word, Vertex.output]))
      (placed_mem _ _ hU.1 (w₂.trans (by simp [Vertex.input]))
        (by simp [Vertex.word, Vertex.input])
        (by simp [Vertex.word, Vertex.output, mergeRight]))
  · exact mul_mem_cells (y := mergeWord L A 2 ++ mergeWord (L ++ [A, 2]) f 1 ++
        mergeWord (L ++ [A]) 1 1)
      (placed_mem _ _ hU.2 (w₂.trans (by simp [Vertex.input]))
        (by simp [Vertex.word, Vertex.output, mergeRight])
        (by simp [Vertex.word, Vertex.input]))
      (placed_mem _ _ hd.2 (by simp [Vertex.input])
        (by simp [Vertex.word, Vertex.output])
        (by simp [Vertex.word, Vertex.input, mergeRight]))

/-- The seam crossings of splits between the merges and the digon move past the slide of the
merges. -/
theorem coassoc_past_merges (hA : A + 2 ≤ n) (hf : f + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, f + 2, 1] ++ R)))
      (mergeRight L A 1 1 ++ mergeWord (L ++ [A, 1, 1]) f 1 ++ splitRight (L ++ [A]) 1 1 f)
      (mergeWord (L ++ [A + 2]) f 1 ++ mergeRight L A 1 1 ++ splitLeft (L ++ [A]) 1 1 f)
      (whisk k [] (splitRight (L ++ [A]) 1 1 f) (rightMergesSlide k L A f R) *
        whisk k (mergeWord (L ++ [A + 2]) f 1 ++ mergeRight L A 1 1) []
          (pieceCell k (L ++ [A]) (.coassoc 1 1 f) (1 :: R)))
      (whisk k (mergeRight L A 1 1 ++ mergeWord (L ++ [A, 1, 1]) f 1) []
          (pieceCell k (L ++ [A]) (.coassoc 1 1 f) (1 :: R)) *
        whisk k [] (splitLeft (L ++ [A]) 1 1 f) (rightMergesSlide k L A f R)) ∧
    FoamEq k n (some (eraseZeros (L ++ [A, f + 2, 1] ++ R)))
      (mergeWord (L ++ [A + 2]) f 1 ++ mergeRight L A 1 1 ++ splitLeft (L ++ [A]) 1 1 f)
      (mergeRight L A 1 1 ++ mergeWord (L ++ [A, 1, 1]) f 1 ++ splitRight (L ++ [A]) 1 1 f)
      (whisk k (mergeWord (L ++ [A + 2]) f 1 ++ mergeRight L A 1 1) []
          (pieceCell k (L ++ [A]) (.assoc 1 1 f) (1 :: R)) *
        whisk k [] (splitRight (L ++ [A]) 1 1 f) (rightMergesSlideBack k L A f R))
      (whisk k [] (splitLeft (L ++ [A]) 1 1 f) (rightMergesSlideBack k L A f R) *
        whisk k (mergeRight L A 1 1 ++ mergeWord (L ++ [A, 1, 1]) f 1) []
          (pieceCell k (L ++ [A]) (.assoc 1 1 f) (1 :: R))) := by
  have hS := rightMergesSlide_mem (k := k) (L := L) (R := R) hA (show f + 1 ≤ n by omega)
  have hc := pieceCell_coassoc_mem (k := k) (n := n) (L ++ [A]) 1 1 f (1 :: R)
  have ha := pieceCell_assoc_mem (k := k) (n := n) (L ++ [A]) 1 1 f (1 :: R)
  simp only [show 1 + 1 + f = f + 2 by omega, List.append_assoc, List.cons_append,
    List.nil_append] at hc ha
  have wl : wordAct (webAct n) (splitLeft (L ++ [A]) 1 1 f)
      (some (eraseZeros (L ++ [A, f + 2, 1] ++ R))) =
      some (eraseZeros (L ++ [A, 1, 1, f, 1] ++ R)) := by
    have := wordAct_splitLeft (n := n) (L ++ [A]) 1 1 f (1 :: R)
    simpa [show 1 + 1 + f = f + 2 by omega] using this
  have wr : wordAct (webAct n) (splitRight (L ++ [A]) 1 1 f)
      (some (eraseZeros (L ++ [A, f + 2, 1] ++ R))) =
      some (eraseZeros (L ++ [A, 1, 1, f, 1] ++ R)) := by
    have := wordAct_splitRight (n := n) (L ++ [A]) 1 1 f (1 :: R)
    simpa [show 1 + 1 + f = f + 2 by omega] using this
  constructor
  · exact FoamEq.exchange (by simpa [List.append_assoc] using hc) wr hS.1
  · exact (FoamEq.exchange (by simpa [List.append_assoc] using ha) wl hS.2).symm

end FoamCat
