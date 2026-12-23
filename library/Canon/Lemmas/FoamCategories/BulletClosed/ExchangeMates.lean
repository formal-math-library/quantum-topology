/-
Exchanges of a split as mates of those of the merge.
-/
import Canon.Lemmas.FoamCategories.BulletClosed.ExchangeExpansions
import Canon.Lemmas.FoamCategories.Sideways.MergeAdjoint

/-!
# Exchanges of a split through exchanges of the merge

A zip or a cup slides past a distant vertex, so the exchange of a split with a vertex is a mate
of that of the merge with the same labels.

* `FoamCat.swapDown_split_right`, `FoamCat.swapUp_split_right`: the split on the right.
* `FoamCat.swapDown_split_left`, `FoamCat.swapUp_split_left`: the split on the left.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

/-- Nothing to slide past. -/
theorem slideWords_nil (L M R : List ℕ) (w : Vertex) (p q : List ℕ) :
    slideWords k n L (w.word []) p M R [] q = 1 := by
  rw [Vertex.word_eq]
  split_ifs <;> simp [slideWords, slideLeftVertex]

variable (L : List ℕ) (u : Vertex) (M : List ℕ) (c d : ℕ) (R : List ℕ)

/-- The slides of a vertex past a split over a merge, and past a merge over a split, to its
right. -/
theorem slideWords_right_pair (hu : u.input.sum ≤ n) (h : c + d ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ u.input ++ M ++ [c, d] ++ R)))
      (u.word L ++ (splitWord (L ++ u.input ++ M) c d ++ mergeWord (L ++ u.input ++ M) c d))
      (splitWord (L ++ u.output ++ M) c d ++ mergeWord (L ++ u.output ++ M) c d ++ u.word L)
      (slideWords k n (eraseZeros L) (u.word []) (eraseZeros u.input) (eraseZeros M)
        (eraseZeros R) (splitWord [] c d ++ mergeWord [] c d) (eraseZeros [c, d]))
      (whisk k [] (mergeWord (L ++ u.input ++ M) c d) (swapDown k L u M (.split c d) R) *
        whisk k (splitWord (L ++ u.output ++ M) c d) [] (swapDown k L u M (.merge c d) R)) := by
  have hw := Vertex.weakFits_of_le hu
  have au : wordAct (webAct n) (u.word []) (some (eraseZeros u.input)) =
      some (eraseZeros u.output) := by
    simpa using hw.act [] []
  have a₁ : wordAct (webAct n) (mergeWord [] c d) (some (eraseZeros [c, d])) =
      some (eraseZeros [c + d]) := by
    simpa using wordAct_mergeWord' (n := n) [] c d [] rfl h
  have a₂ : wordAct (webAct n) (splitWord [] c d) (some (eraseZeros [c + d])) =
      some (eraseZeros [c, d]) := by
    simpa using wordAct_splitWord' (n := n) [] c d [] rfl
  have e := slideWords_append_right (k := k) (M := eraseZeros M) (R := eraseZeros R)
    (eraseZeros L) au a₁ a₂
  have s₁ := slideWords_vertexWord (k := k) (n := n) L u M (.merge c d) R
  have s₂ := slideWords_vertexWord (k := k) (n := n) L u M (.split c d) R
  simp only [Vertex.word_merge, Vertex.word_split,
    show (Vertex.merge c d).input = [c, d] from rfl,
    show (Vertex.split c d).input = [c + d] from rfl] at s₁ s₂
  rw [s₁, s₂] at e
  simpa [swapDown, ← eraseZeros_append, ← List.length_append, map_shift_mergeWord,
    map_shift_splitWord, map_shift_vertexWord] using e

/-- A split over a merge of two labels keeps them. -/
theorem wordAct_split_merge_base (h : c + d ≤ n) :
    wordAct (webAct n) (splitWord [] c d ++ mergeWord [] c d) (some (eraseZeros [c, d])) =
      some (eraseZeros [c, d]) := by
  refine wordAct_append_of_eq ((wordAct_mergeWord' (n := n) [] c d [] rfl h).trans ?_)
    ((wordAct_splitWord' (n := n) [] c d [] rfl).trans ?_) <;> simp

/-- A zip and an unzip slide past a vertex to their left. -/
theorem zip_unzip_slide_right (hu : u.input.sum ≤ n) (h : c + d ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ u.input ++ M ++ [c, d] ++ R))) (u.word L)
        (splitWord (L ++ u.output ++ M) c d ++ mergeWord (L ++ u.output ++ M) c d ++ u.word L)
        (whisk k [] (u.word L) (pieceCell k (L ++ u.output ++ M) (.zip c d) R))
        (whisk k (u.word L) [] (pieceCell k (L ++ u.input ++ M) (.zip c d) R) *
          (whisk k [] (mergeWord (L ++ u.input ++ M) c d) (swapDown k L u M (.split c d) R) *
            whisk k (splitWord (L ++ u.output ++ M) c d) []
              (swapDown k L u M (.merge c d) R))) ∧
      FoamEq k n (some (eraseZeros (L ++ u.input ++ M ++ [c, d] ++ R)))
        (u.word L ++ (splitWord (L ++ u.input ++ M) c d ++ mergeWord (L ++ u.input ++ M) c d))
        (u.word L)
        (whisk k [] (mergeWord (L ++ u.input ++ M) c d) (swapDown k L u M (.split c d) R) *
            whisk k (splitWord (L ++ u.output ++ M) c d) [] (swapDown k L u M (.merge c d) R) *
          whisk k [] (u.word L) (pieceCell k (L ++ u.output ++ M) (.unzip c d) R))
        (whisk k (u.word L) [] (pieceCell k (L ++ u.input ++ M) (.unzip c d) R)) := by
  have hw := Vertex.weakFits_of_le hu
  have au : wordAct (webAct n) (u.word []) (some (eraseZeros u.input)) =
      some (eraseZeros u.output) := by
    simpa using hw.act [] []
  have hσ : pieceCell k [] (.zip c d) [] ∈ foamCells k n (some (eraseZeros [c, d])) []
      (splitWord [] c d ++ mergeWord [] c d) := by
    simpa using pieceCell_zip_mem (k := k) (n := n) [] c d [] h
  have hσ' : pieceCell k [] (.unzip c d) [] ∈ foamCells k n (some (eraseZeros [c, d]))
      (splitWord [] c d ++ mergeWord [] c d) [] := by
    simpa using pieceCell_unzip_mem (k := k) (n := n) [] c d [] h
  have n₁ := slideWords_natural_right (k := k) (M := eraseZeros M) (R := eraseZeros R)
    (eraseZeros L) au (wordAct_nil _) (wordAct_split_merge_base c d h) hσ
  have n₂ := slideWords_natural_right (k := k) (M := eraseZeros M) (R := eraseZeros R)
    (eraseZeros L) au (wordAct_split_merge_base c d h) (wordAct_nil _) hσ'
  rw [slideWords_nil] at n₁ n₂
  have sY := slideWords_right_pair (k := k) (n := n) L u M c d R hu h
  have mz : whisk k (u.word L) [] (pieceCell k (L ++ u.input ++ M) (.zip c d) R) ∈
      foamCells k n (some (eraseZeros (L ++ u.input ++ M ++ [c, d] ++ R))) (u.word L)
        (u.word L ++ (splitWord (L ++ u.input ++ M) c d ++ mergeWord (L ++ u.input ++ M) c d)) :=
    whisk_mem _ _ (pieceCell_zip_mem _ c d R h) (by simp) (by simp) (by simp)
  have mu : whisk k [] (u.word L) (pieceCell k (L ++ u.output ++ M) (.unzip c d) R) ∈
      foamCells k n (some (eraseZeros (L ++ u.input ++ M ++ [c, d] ++ R)))
        (splitWord (L ++ u.output ++ M) c d ++ mergeWord (L ++ u.output ++ M) c d ++ u.word L)
        (u.word L) := by
    refine whisk_mem _ _ (pieceCell_unzip_mem _ c d R h) ?_ (by simp) (by simp)
    simpa using Vertex.wordAct_word (n := n) u L (M ++ [c, d] ++ R) hu
  simp only [← List.length_append, ← eraseZeros_append, map_shift_mergeWord, map_shift_splitWord,
    map_shift_vertexWord, sheeted_pieceCell', List.map_nil, List.map_append, List.append_assoc,
    List.cons_append, List.nil_append, List.append_nil, one_mul, mul_one] at n₁ n₂ sY mz mu ⊢
  exact ⟨n₁.symm.trans (FoamEq.mul_left mz sY), (sY.symm.mul_right mu).trans n₂.symm⟩

/-- **A split on the right passed downwards**: a mate of the merge passed upwards. -/
theorem swapDown_split_right (hu : u.input.sum ≤ n) (h : c + d ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ u.input ++ M ++ [c + d] ++ R)))
      (u.word L ++ splitWord (L ++ u.input ++ M) c d)
      (splitWord (L ++ u.output ++ M) c d ++ u.word L)
      (swapDown k L u M (.split c d) R)
      (whisk k [] (u.word L ++ splitWord (L ++ u.input ++ M) c d)
          (pieceCell k (L ++ u.output ++ M) (.zip c d) R) *
        whisk k (splitWord (L ++ u.output ++ M) c d) (splitWord (L ++ u.input ++ M) c d)
          (swapUp k L u M (.merge c d) R) *
        whisk k (splitWord (L ++ u.output ++ M) c d ++ u.word L) []
          (pieceCell k (L ++ u.input ++ M) (.cap c d) R)) := by
  set o := some (eraseZeros (L ++ u.input ++ M ++ [c + d] ++ R)) with ho
  set I := L ++ u.input ++ M with hI
  set O := L ++ u.output ++ M with hO
  set S := splitWord I c d with hS
  set S' := splitWord O c d with hS'
  set N := mergeWord I c d with hN
  set N' := mergeWord O c d with hN'
  set W := u.word L with hW
  have hsp : (Vertex.split c d).input.sum ≤ n := by simpa [Vertex.input] using h
  have hm : (Vertex.merge c d).input.sum ≤ n := by simpa [Vertex.input] using h
  have aS : wordAct (webAct n) S o = some (eraseZeros (I ++ [c, d] ++ R)) := by
    rw [ho, hS, wordAct_splitWord' I c d R (by simp [hI])]
  -- the zip slides past the vertex
  have z := (zip_unzip_slide_right (k := k) (n := n) L u M c d R hu h).1
  have z' := z.whisk (o := o) [] S (aS.trans (by simp [hI])) (X := W ++ S)
    (Y := S' ++ N' ++ W ++ S) (by simp [hW]) (by simp [hS', hN', hO, hW])
  -- the composite
  have mU : whisk k S' S (swapUp k L u M (.merge c d) R) ∈
      foamCells k n o (S' ++ N' ++ W ++ S) (S' ++ (W ++ N ++ S)) :=
    whisk_mem _ _ (swapUp_mem L u M _ R hu hm) (aS.trans (by simp [hI, Vertex.input]))
      (by simp [hN', hO, hW, Vertex.output]) (by simp [hN, hI, hW, Vertex.input])
  have mC : whisk k (S' ++ W) [] (pieceCell k I (.cap c d) R) ∈
      foamCells k n o (S' ++ (W ++ N ++ S)) (S' ++ W) :=
    whisk_mem _ _ (pieceCell_cap_mem I c d R h) (by simp [ho, hI]) (by simp [hN, hS]) (by simp)
  have iM := (swapDown_mul_swapUp (k := k) L u M (.merge c d) R hu hm).whisk (o := o) S' S
    (aS.trans (by simp [hI, Vertex.input])) (X := S' ++ (W ++ N ++ S))
    (Y := S' ++ (W ++ N ++ S)) (by simp [hN, hI, hW, Vertex.input])
    (by simp [hN, hI, hW, Vertex.input])
  have mD : swapDown k L u M (.split c d) R ∈ foamCells k n o (W ++ S) (S' ++ W) := by
    simpa [ho, hI, hO, hS, hS', hW, Vertex.input, Vertex.output] using
      swapDown_mem L u M _ R hu hsp
  have mcap : pieceCell k I (.cap c d) R ∈ foamCells k n o (N ++ S) [] := by
    simpa [ho, hI, hN, hS] using pieceCell_cap_mem (k := k) (n := n) I c d R h
  have aNS : wordAct (webAct n) (N ++ S) o = o := by
    rw [wordAct_append, aS, hN, wordAct_mergeWord I c d R h]
  have ex : FoamEq k n o ((W ++ S) ++ (N ++ S)) ((S' ++ W) ++ [])
      (whisk k [] (N ++ S) (swapDown k L u M (.split c d) R) *
        whisk k (S' ++ W) [] (pieceCell k I (.cap c d) R))
      (whisk k (W ++ S) [] (pieceCell k I (.cap c d) R) *
        whisk k [] [] (swapDown k L u M (.split c d) R)) :=
    FoamEq.exchange mcap aNS mD
  have mz' : whisk k W S (pieceCell k I (.zip c d) R) ∈
      foamCells k n o (W ++ S) ((W ++ S) ++ (N ++ S)) :=
    whisk_mem _ _ (pieceCell_zip_mem I c d R h) (aS.trans (by simp)) (by simp)
      (by simp [hN, hS])
  have hsplit := (isWebAdjoint_merge (k := k) (n := n) I c d R h).zigzag_right.whisk (o := o) W []
    (by simp [ho, hI]) (X := W ++ S) (Y := W ++ S) (by simp [hS]) (by simp [hS])
  have mDw : whisk k [] (N ++ S) (swapDown k L u M (.split c d) R) ∈
      foamCells k n o ((W ++ S) ++ (N ++ S)) (S' ++ (W ++ N ++ S)) :=
    whisk_mem _ _ mD aNS (by simp) (by simp)
  have e₁ := z'.mul_right (mul_mem_cells mU mC)
  have e₂ := (FoamEq.mul_left (mul_mem_cells mz' mDw) iM).mul_right mC
  have e₃ := FoamEq.mul_left mz' ex
  have e₄ := hsplit.mul_right mD
  simp only [map_mul, map_one, whisk_whisk, whisk_nil, List.append_assoc, List.nil_append,
    List.append_nil, one_mul, mul_one, mul_assoc, hS, hS', hN, hI, hO, hW] at e₁ e₂ e₃ e₄ ⊢
  exact (e₁.trans (e₂.trans (e₃.trans e₄))).symm

/-- **A split on the right passed upwards**: the other mate of the merge passed downwards. -/
theorem swapUp_split_right (hu : u.input.sum ≤ n) (h : c + d ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ u.input ++ M ++ [c + d] ++ R)))
      (splitWord (L ++ u.output ++ M) c d ++ u.word L)
      (u.word L ++ splitWord (L ++ u.input ++ M) c d)
      (swapUp k L u M (.split c d) R)
      (whisk k (splitWord (L ++ u.output ++ M) c d ++ u.word L) []
          (pieceCell k (L ++ u.input ++ M) (.cup c d) R) *
        whisk k (splitWord (L ++ u.output ++ M) c d) (splitWord (L ++ u.input ++ M) c d)
          (swapDown k L u M (.merge c d) R) *
        whisk k [] (u.word L ++ splitWord (L ++ u.input ++ M) c d)
          (pieceCell k (L ++ u.output ++ M) (.unzip c d) R)) := by
  set o := some (eraseZeros (L ++ u.input ++ M ++ [c + d] ++ R)) with ho
  set I := L ++ u.input ++ M with hI
  set O := L ++ u.output ++ M with hO
  set S := splitWord I c d with hS
  set S' := splitWord O c d with hS'
  set N := mergeWord I c d with hN
  set N' := mergeWord O c d with hN'
  set W := u.word L with hW
  have hsp : (Vertex.split c d).input.sum ≤ n := by simpa [Vertex.input] using h
  have hm : (Vertex.merge c d).input.sum ≤ n := by simpa [Vertex.input] using h
  have aS : wordAct (webAct n) S o = some (eraseZeros (I ++ [c, d] ++ R)) := by
    rw [ho, hS, wordAct_splitWord' I c d R (by simp [hI])]
  have aNS : wordAct (webAct n) (N ++ S) o = o := by
    rw [wordAct_append, aS, hN, wordAct_mergeWord I c d R h]
  have hcup : pieceCell k I (.cup c d) R ∈ foamCells k n o [] (N ++ S) := by
    simpa [ho, hI, hN, hS] using pieceCell_cup_mem (k := k) (n := n) I c d R h
  have mc : whisk k (S' ++ W) [] (pieceCell k I (.cup c d) R) ∈
      foamCells k n o (S' ++ W) ((S' ++ W) ++ (N ++ S)) :=
    whisk_mem _ _ hcup rfl (by simp) (by simp)
  have mD : whisk k S' S (swapDown k L u M (.merge c d) R) ∈
      foamCells k n o ((S' ++ W) ++ (N ++ S)) (S' ++ N' ++ (W ++ S)) :=
    whisk_mem _ _ (swapDown_mem L u M _ R hu hm) (aS.trans (by simp [hI, Vertex.input]))
      (by simp [hN, hI, hW, Vertex.input]) (by simp [hN', hO, hW, Vertex.output])
  have aWS : wordAct (webAct n) (W ++ S) o = some (eraseZeros (O ++ [c, d] ++ R)) := by
    rw [wordAct_append, aS]
    simpa [hI, hO, hW] using Vertex.wordAct_word (n := n) u L (M ++ [c, d] ++ R) hu
  have mu : whisk k [] (W ++ S) (pieceCell k O (.unzip c d) R) ∈
      foamCells k n o (S' ++ N' ++ (W ++ S)) (W ++ S) :=
    whisk_mem _ _ (pieceCell_unzip_mem O c d R h) aWS (by simp [hS', hN']) (by simp)
  have mU : swapUp k L u M (.split c d) R ∈ foamCells k n o (S' ++ W) (W ++ S) := by
    simpa [ho, hI, hO, hS, hS', hW, Vertex.input, Vertex.output] using
      swapUp_mem L u M _ R hu hsp
  have mUw : whisk k [] (N ++ S) (swapUp k L u M (.split c d) R) ∈
      foamCells k n o ((S' ++ W) ++ (N ++ S)) ((W ++ S) ++ (N ++ S)) :=
    whisk_mem _ _ mU aNS (by simp) (by simp)
  have iS : FoamEq k n o (S' ++ W) (S' ++ W)
      (swapUp k L u M (.split c d) R * swapDown k L u M (.split c d) R) 1 := by
    simpa [ho, hI, hO, hS, hS', hW, Vertex.input, Vertex.output] using
      swapUp_mul_swapDown (k := k) L u M (.split c d) R hu hsp
  have i₁ := iS.whisk [] (N ++ S) aNS (X := (S' ++ W) ++ (N ++ S))
    (Y := (S' ++ W) ++ (N ++ S)) (by simp) (by simp)
  have z' := ((zip_unzip_slide_right (k := k) (n := n) L u M c d R hu h).2).whisk (o := o) [] S
    (aS.trans (by simp [hI])) (X := (W ++ S) ++ (N ++ S)) (Y := W ++ S)
    (by simp [hN, hS, hI, hW]) (by simp [hW])
  have ex : FoamEq k n o ((S' ++ W) ++ []) ((W ++ S) ++ (N ++ S))
      (whisk k [] [] (swapUp k L u M (.split c d) R) *
        whisk k (W ++ S) [] (pieceCell k I (.cup c d) R))
      (whisk k (S' ++ W) [] (pieceCell k I (.cup c d) R) *
        whisk k [] (N ++ S) (swapUp k L u M (.split c d) R)) :=
    FoamEq.exchange hcup (wordAct_nil _) mU
  have hsplit := (isWebAdjoint_split (k := k) (n := n) I c d R h).zigzag_left.whisk (o := o) W []
    (by simp [ho, hI]) (X := W ++ S) (Y := W ++ S) (by simp [hS]) (by simp [hS])
  have mv : whisk k W S (pieceCell k I (.unzip c d) R) ∈
      foamCells k n o ((W ++ S) ++ (N ++ S)) (W ++ S) :=
    whisk_mem _ _ (pieceCell_unzip_mem I c d R h) aS (by simp [hS, hN]) (by simp)
  have e₁ := (FoamEq.mul_left mc i₁).mul_right (mul_mem_cells mD mu)
  have e₂ := FoamEq.mul_left (mul_mem_cells mc mUw) z'
  have e₃ := ex.mul_right mv
  have e₄ := FoamEq.mul_left mU hsplit
  simp only [map_mul, map_one, whisk_whisk, whisk_nil, List.append_assoc, List.nil_append,
    List.append_nil, mul_one, mul_assoc, hS, hS', hN, hI, hO, hW] at e₁ e₂ e₃ e₄ ⊢
  exact ((e₁.symm.trans e₂).trans (e₃.symm.trans e₄)).symm

variable (v : Vertex)

/-- A zip and an unzip slide past a vertex to their right. -/
theorem zip_unzip_slide_left (hv : v.input.sum ≤ n) (h : c + d ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [c, d] ++ M ++ v.input ++ R)))
        (v.word (L ++ [c, d] ++ M))
        (v.word (L ++ [c, d] ++ M) ++ (splitWord L c d ++ mergeWord L c d))
        (whisk k [] (v.word (L ++ [c, d] ++ M)) (pieceCell k L (.zip c d) (M ++ v.output ++ R)) *
          (whisk k (splitWord L c d) [] (swapDown k L (.merge c d) M v R) *
            whisk k [] (mergeWord L c d) (swapDown k L (.split c d) M v R)))
        (whisk k (v.word (L ++ [c, d] ++ M)) [] (pieceCell k L (.zip c d) (M ++ v.input ++ R))) ∧
      FoamEq k n (some (eraseZeros (L ++ [c, d] ++ M ++ v.input ++ R)))
        (splitWord L c d ++ mergeWord L c d ++ v.word (L ++ [c, d] ++ M))
        (v.word (L ++ [c, d] ++ M))
        (whisk k [] (v.word (L ++ [c, d] ++ M)) (pieceCell k L (.unzip c d) (M ++ v.output ++ R)))
        (whisk k (splitWord L c d) [] (swapDown k L (.merge c d) M v R) *
            whisk k [] (mergeWord L c d) (swapDown k L (.split c d) M v R) *
          whisk k (v.word (L ++ [c, d] ++ M)) []
            (pieceCell k L (.unzip c d) (M ++ v.input ++ R))) := by
  have hw := Vertex.weakFits_of_le hv
  have av : wordAct (webAct n) (v.word []) (some (eraseZeros v.input)) =
      some (eraseZeros v.output) := by
    simpa using hw.act [] []
  have hσ : pieceCell k [] (.zip c d) [] ∈ foamCells k n (some (eraseZeros [c, d])) []
      (splitWord [] c d ++ mergeWord [] c d) := by
    simpa using pieceCell_zip_mem (k := k) (n := n) [] c d [] h
  have hσ' : pieceCell k [] (.unzip c d) [] ∈ foamCells k n (some (eraseZeros [c, d]))
      (splitWord [] c d ++ mergeWord [] c d) [] := by
    simpa using pieceCell_unzip_mem (k := k) (n := n) [] c d [] h
  have n₁ := slideWords_natural_left (k := k) (M := eraseZeros M) (R := eraseZeros R)
    (eraseZeros L) (wordAct_nil _) (wordAct_split_merge_base c d h) av hσ
  have n₂ := slideWords_natural_left (k := k) (M := eraseZeros M) (R := eraseZeros R)
    (eraseZeros L) (wordAct_split_merge_base c d h) (wordAct_nil _) av hσ'
  have a₁ : wordAct (webAct n) (mergeWord [] c d) (some (eraseZeros [c, d])) =
      some (eraseZeros [c + d]) := by
    simpa using wordAct_mergeWord' (n := n) [] c d [] rfl h
  have a₂ : wordAct (webAct n) (splitWord [] c d) (some (eraseZeros [c + d])) =
      some (eraseZeros [c, d]) := by
    simpa using wordAct_splitWord' (n := n) [] c d [] rfl
  have e := slideWords_append_left (k := k) (n := n) (M := eraseZeros M) (R := eraseZeros R)
    (eraseZeros L) (v.word []) (eraseZeros v.input) a₁ a₂
  have s₁ := slideWords_vertexWord (k := k) (n := n) L (.merge c d) M v R
  have s₂ := slideWords_vertexWord (k := k) (n := n) L (.split c d) M v R
  simp only [Vertex.word_merge, Vertex.word_split,
    show (Vertex.merge c d).input = [c, d] from rfl,
    show (Vertex.split c d).input = [c + d] from rfl] at s₁ s₂
  rw [s₁, s₂] at e
  rw [e] at n₁ n₂
  simp only [slideWords, ← List.length_append, ← eraseZeros_append, map_shift_mergeWord,
    map_shift_splitWord, map_shift_vertexWord, sheeted_pieceCell', List.map_nil, List.map_append,
    List.append_assoc, List.cons_append, List.nil_append, List.append_nil, one_mul, mul_one,
    swapDown] at n₁ n₂ ⊢
  exact ⟨n₁, n₂⟩

/-- **A split on the left passed downwards**: a mate of the merge passed upwards. -/
theorem swapDown_split_left (hv : v.input.sum ≤ n) (h : c + d ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [c + d] ++ M ++ v.input ++ R)))
      (splitWord L c d ++ v.word (L ++ [c + d] ++ M))
      (v.word (L ++ [c, d] ++ M) ++ splitWord L c d)
      (swapDown k L (.split c d) M v R)
      (whisk k (splitWord L c d ++ v.word (L ++ [c + d] ++ M)) []
          (pieceCell k L (.cup c d) (M ++ v.input ++ R)) *
        whisk k (splitWord L c d) (splitWord L c d) (swapUp k L (.merge c d) M v R) *
        whisk k [] (v.word (L ++ [c, d] ++ M) ++ splitWord L c d)
          (pieceCell k L (.unzip c d) (M ++ v.output ++ R))) := by
  set o := some (eraseZeros (L ++ [c + d] ++ M ++ v.input ++ R)) with ho
  set S := splitWord L c d with hS
  set N := mergeWord L c d with hN
  set V := v.word (L ++ [c, d] ++ M) with hV
  set V' := v.word (L ++ [c + d] ++ M) with hV'
  have hsp : (Vertex.split c d).input.sum ≤ n := by simpa [Vertex.input] using h
  have hm : (Vertex.merge c d).input.sum ≤ n := by simpa [Vertex.input] using h
  have aS : wordAct (webAct n) S o =
      some (eraseZeros (L ++ [c, d] ++ M ++ v.input ++ R)) := by
    rw [ho, hS, wordAct_splitWord' L c d (M ++ v.input ++ R) (by simp)]
    simp
  have aNS : wordAct (webAct n) (N ++ S) o = o := by
    rw [wordAct_append, aS, hN, ho, wordAct_mergeWord' L c d (M ++ v.input ++ R) (by simp) h]
    simp
  have hcup : pieceCell k L (.cup c d) (M ++ v.input ++ R) ∈ foamCells k n o [] (N ++ S) := by
    simpa [ho, hN, hS] using pieceCell_cup_mem (k := k) (n := n) L c d (M ++ v.input ++ R) h
  have mc : whisk k (S ++ V') [] (pieceCell k L (.cup c d) (M ++ v.input ++ R)) ∈
      foamCells k n o (S ++ V') (S ++ V' ++ (N ++ S)) :=
    whisk_mem _ _ hcup rfl (by simp) (by simp)
  have mU : whisk k S S (swapUp k L (.merge c d) M v R) ∈
      foamCells k n o (S ++ V' ++ (N ++ S)) (S ++ N ++ (V ++ S)) :=
    whisk_mem _ _ (swapUp_mem L _ M v R hm hv) (aS.trans (by simp [Vertex.input]))
      (by simp [hN, hV', Vertex.output]) (by simp [hN, hV, Vertex.input])
  have iM := (swapUp_mul_swapDown (k := k) L (.merge c d) M v R hm hv).whisk (o := o) S S
    (aS.trans (by simp [Vertex.input])) (X := S ++ V' ++ (N ++ S)) (Y := S ++ V' ++ (N ++ S))
    (by simp [hN, hV', Vertex.output]) (by simp [hN, hV', Vertex.output])
  have z' := ((zip_unzip_slide_left (k := k) (n := n) L M c d R v hv h).2).whisk (o := o) [] S aS
    (X := S ++ N ++ (V ++ S)) (Y := V ++ S) (by simp [hS, hN, hV]) (by simp [hV])
  have mD : swapDown k L (.split c d) M v R ∈ foamCells k n o (S ++ V') (V ++ S) := by
    simpa [ho, hS, hV, hV', Vertex.input, Vertex.output] using swapDown_mem L _ M v R hsp hv
  have mDw : whisk k [] (N ++ S) (swapDown k L (.split c d) M v R) ∈
      foamCells k n o (S ++ V' ++ (N ++ S)) (V ++ S ++ (N ++ S)) :=
    whisk_mem _ _ mD aNS (by simp) (by simp)
  have mv : whisk k V S (pieceCell k L (.unzip c d) (M ++ v.input ++ R)) ∈
      foamCells k n o (V ++ S ++ (N ++ S)) (V ++ S) :=
    whisk_mem _ _ (pieceCell_unzip_mem L c d _ h) (aS.trans (by simp)) (by simp [hS, hN])
      (by simp)
  have ex : FoamEq k n o ((S ++ V') ++ []) ((V ++ S) ++ (N ++ S))
      (whisk k [] [] (swapDown k L (.split c d) M v R) *
        whisk k (V ++ S) [] (pieceCell k L (.cup c d) (M ++ v.input ++ R)))
      (whisk k (S ++ V') [] (pieceCell k L (.cup c d) (M ++ v.input ++ R)) *
        whisk k [] (N ++ S) (swapDown k L (.split c d) M v R)) :=
    FoamEq.exchange hcup (wordAct_nil _) mD
  have hsplit := (isWebAdjoint_split (k := k) (n := n) L c d (M ++ v.input ++ R) h).zigzag_left
    |>.whisk (o := o) V [] (by simp [ho]) (X := V ++ S) (Y := V ++ S) (by simp [hS]) (by simp [hS])
  have e₁ := FoamEq.mul_left (mul_mem_cells mc mU) z'
  have e₂ := (FoamEq.mul_left mc iM).mul_right (mul_mem_cells mDw mv)
  have e₃ := ex.mul_right mv
  have e₄ := FoamEq.mul_left mD hsplit
  simp only [map_mul, map_one, whisk_whisk, whisk_nil, List.append_assoc, List.nil_append,
    List.append_nil, List.cons_append, mul_one, mul_assoc, hS, hN, hV, hV']
    at e₁ e₂ e₃ e₄ ⊢
  exact ((e₁.trans e₂).trans (e₃.symm.trans e₄)).symm

/-- **A split on the left passed upwards**: the other mate of the merge passed downwards. -/
theorem swapUp_split_left (hv : v.input.sum ≤ n) (h : c + d ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [c + d] ++ M ++ v.input ++ R)))
      (v.word (L ++ [c, d] ++ M) ++ splitWord L c d)
      (splitWord L c d ++ v.word (L ++ [c + d] ++ M))
      (swapUp k L (.split c d) M v R)
      (whisk k [] (v.word (L ++ [c, d] ++ M) ++ splitWord L c d)
          (pieceCell k L (.zip c d) (M ++ v.output ++ R)) *
        whisk k (splitWord L c d) (splitWord L c d) (swapDown k L (.merge c d) M v R) *
        whisk k (splitWord L c d ++ v.word (L ++ [c + d] ++ M)) []
          (pieceCell k L (.cap c d) (M ++ v.input ++ R))) := by
  set o := some (eraseZeros (L ++ [c + d] ++ M ++ v.input ++ R)) with ho
  set S := splitWord L c d with hS
  set N := mergeWord L c d with hN
  set V := v.word (L ++ [c, d] ++ M) with hV
  set V' := v.word (L ++ [c + d] ++ M) with hV'
  have hsp : (Vertex.split c d).input.sum ≤ n := by simpa [Vertex.input] using h
  have hm : (Vertex.merge c d).input.sum ≤ n := by simpa [Vertex.input] using h
  have aS : wordAct (webAct n) S o =
      some (eraseZeros (L ++ [c, d] ++ M ++ v.input ++ R)) := by
    rw [ho, hS, wordAct_splitWord' L c d (M ++ v.input ++ R) (by simp)]
    simp
  have aNS : wordAct (webAct n) (N ++ S) o = o := by
    rw [wordAct_append, aS, hN, ho, wordAct_mergeWord' L c d (M ++ v.input ++ R) (by simp) h]
    simp
  have aVS : wordAct (webAct n) (V ++ S) o =
      some (eraseZeros (L ++ [c, d] ++ (M ++ v.output ++ R))) := by
    rw [wordAct_append, aS]
    simpa [hV] using Vertex.wordAct_word (n := n) v (L ++ [c, d] ++ M) R hv
  have mz : whisk k [] (V ++ S) (pieceCell k L (.zip c d) (M ++ v.output ++ R)) ∈
      foamCells k n o (V ++ S) (S ++ N ++ (V ++ S)) :=
    whisk_mem _ _ (pieceCell_zip_mem L c d _ h) aVS (by simp) (by simp [hS, hN])
  have mD : whisk k S S (swapDown k L (.merge c d) M v R) ∈
      foamCells k n o (S ++ N ++ (V ++ S)) (S ++ V' ++ (N ++ S)) :=
    whisk_mem _ _ (swapDown_mem L _ M v R hm hv) (aS.trans (by simp [Vertex.input]))
      (by simp [hN, hV, Vertex.input]) (by simp [hN, hV', Vertex.output])
  have hcap : pieceCell k L (.cap c d) (M ++ v.input ++ R) ∈ foamCells k n o (N ++ S) [] := by
    simpa [ho, hN, hS] using pieceCell_cap_mem (k := k) (n := n) L c d (M ++ v.input ++ R) h
  have mcap : whisk k (S ++ V') [] (pieceCell k L (.cap c d) (M ++ v.input ++ R)) ∈
      foamCells k n o (S ++ V' ++ (N ++ S)) (S ++ V') :=
    whisk_mem _ _ hcap rfl (by simp) (by simp)
  have mU : swapUp k L (.split c d) M v R ∈ foamCells k n o (V ++ S) (S ++ V') := by
    simpa [ho, hS, hV, hV', Vertex.input, Vertex.output] using swapUp_mem L _ M v R hsp hv
  have mUw : whisk k [] (N ++ S) (swapUp k L (.split c d) M v R) ∈
      foamCells k n o (V ++ S ++ (N ++ S)) (S ++ V' ++ (N ++ S)) :=
    whisk_mem _ _ mU aNS (by simp) (by simp)
  have iS : FoamEq k n o (S ++ V') (S ++ V')
      (swapDown k L (.split c d) M v R * swapUp k L (.split c d) M v R) 1 := by
    simpa [ho, hS, hV, hV', Vertex.input, Vertex.output] using
      swapDown_mul_swapUp (k := k) L (.split c d) M v R hsp hv
  have i₁ := iS.whisk [] (N ++ S) aNS (X := S ++ V' ++ (N ++ S)) (Y := S ++ V' ++ (N ++ S))
    (by simp) (by simp)
  have z' := ((zip_unzip_slide_left (k := k) (n := n) L M c d R v hv h).1).whisk (o := o) [] S aS
    (X := V ++ S) (Y := V ++ S ++ (N ++ S)) (by simp [hV]) (by simp [hS, hN, hV])
  have ex : FoamEq k n o ((V ++ S) ++ (N ++ S)) ((S ++ V') ++ [])
      (whisk k [] (N ++ S) (swapUp k L (.split c d) M v R) *
        whisk k (S ++ V') [] (pieceCell k L (.cap c d) (M ++ v.input ++ R)))
      (whisk k (V ++ S) [] (pieceCell k L (.cap c d) (M ++ v.input ++ R)) *
        whisk k [] [] (swapUp k L (.split c d) M v R)) :=
    FoamEq.exchange hcap aNS mU
  have mz' : whisk k V S (pieceCell k L (.zip c d) (M ++ v.input ++ R)) ∈
      foamCells k n o (V ++ S) (V ++ S ++ (N ++ S)) :=
    whisk_mem _ _ (pieceCell_zip_mem L c d _ h) (aS.trans (by simp)) (by simp)
      (by simp [hS, hN])
  have hmerge := (isWebAdjoint_merge (k := k) (n := n) L c d (M ++ v.input ++ R) h).zigzag_right
    |>.whisk (o := o) V [] (by simp [ho]) (X := V ++ S) (Y := V ++ S) (by simp [hS]) (by simp [hS])
  have e₁ := (FoamEq.mul_left (mul_mem_cells mz mD) i₁).mul_right mcap
  have e₂ := z'.mul_right (mul_mem_cells mUw mcap)
  have e₃ := FoamEq.mul_left mz' ex
  have e₄ := hmerge.mul_right mU
  simp only [map_mul, map_one, whisk_whisk, whisk_nil, List.append_assoc, List.nil_append,
    List.append_nil, List.cons_append, one_mul, mul_one, mul_assoc, hS, hN, hV, hV']
    at e₁ e₂ e₃ e₄ ⊢
  exact (((e₁.symm.trans e₂).trans e₃).trans e₄).symm

end FoamCat
