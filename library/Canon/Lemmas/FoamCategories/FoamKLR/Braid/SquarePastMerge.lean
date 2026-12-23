/-
A square and a seam crossing of merges pass a neighbouring vertex.
-/
import Canon.Lemmas.FoamCategories.FoamKLR.Braid.SlidePieces

/-!
# A square past a merge to its left, a seam crossing past a merge to its right

Instances of the naturality of slides that the braid relation uses.

* `FoamCat.squareToN_past_merge`, `FoamCat.squareToI_past_merge`: the squares on two uprights
  pass a merge to their left.
* `FoamCat.mergeSeam_past_merge`: the seam crossings of merges pass a merge to their right.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The merge of `A`, `1` slides down past the square `I` to its right. -/
noncomputable def squareISlide (k : Type u) [CommRing k] (L : List ℕ) (A f : ℕ) (R : List ℕ) :
    FoamCell k :=
  placed k [] L (.interchange (.merge A 1) [] (.split 1 (1 + f))) R
      (mergeWord (L ++ [A, 1]) (1 + f) 1) *
    placed k (splitWord (L ++ [A + 1]) 1 (1 + f)) L
      (.interchange (.merge A 1) [] (.merge (1 + f) 1)) R []

/-- The merge of `A`, `1` slides back up past the square `I` to its right. -/
noncomputable def squareISlideBack (k : Type u) [CommRing k] (L : List ℕ) (A f : ℕ)
    (R : List ℕ) : FoamCell k :=
  placed k (splitWord (L ++ [A + 1]) 1 (1 + f)) L
      (.interchangeInv (.merge A 1) [] (.merge (1 + f) 1)) R [] *
    placed k [] L (.interchangeInv (.merge A 1) [] (.split 1 (1 + f))) R
      (mergeWord (L ++ [A, 1]) (1 + f) 1)

/-- The merge of `A`, `1` slides down past the square `N` to its right. -/
noncomputable def squareNSlide (k : Type u) [CommRing k] (L : List ℕ) (A f : ℕ) (R : List ℕ) :
    FoamCell k :=
  placed k [] L (.interchange (.merge A 1) (eraseZeros [1]) (.merge f 1)) R
      (splitWord (L ++ [A, 1]) 1 f) *
    placed k (mergeWord (L ++ [A + 1, 1]) f 1) L
      (.interchange (.merge A 1) [] (.split 1 f)) (1 :: R) []

/-- The merge of `A`, `1` slides back up past the square `N` to its right. -/
noncomputable def squareNSlideBack (k : Type u) [CommRing k] (L : List ℕ) (A f : ℕ)
    (R : List ℕ) : FoamCell k :=
  placed k (mergeWord (L ++ [A + 1, 1]) f 1) L
      (.interchangeInv (.merge A 1) [] (.split 1 f)) (1 :: R) [] *
    placed k [] L (.interchangeInv (.merge A 1) (eraseZeros [1]) (.merge f 1)) R
      (splitWord (L ++ [A, 1]) 1 f)

/-- Two merges slide down past a merge `f`, `1` to their right. -/
noncomputable def mergesSlide (k : Type u) [CommRing k] (L : List ℕ) (A f : ℕ) (R : List ℕ) :
    FoamCell k :=
  placed k (mergeWord L (A + 1) 1) L (.interchange (.merge A 1) (eraseZeros [1]) (.merge f 1))
      R [] *
    placed k [] L (.interchange (.merge (A + 1) 1) [] (.merge f 1)) R (mergeWord L A 1)

/-- A merge and the merge of a rung `2` slide down past a merge `f`, `1` to their right. -/
noncomputable def rightMergesSlide (k : Type u) [CommRing k] (L : List ℕ) (A f : ℕ)
    (R : List ℕ) : FoamCell k :=
  placed k (mergeWord L A 2) (L ++ [A]) (.interchange (.merge 1 1) [] (.merge f 1)) R [] *
    placed k [] L (.interchange (.merge A 2) [] (.merge f 1)) R (mergeWord (L ++ [A]) 1 1)

/-- The inverse of `mergesSlide`. -/
noncomputable def mergesSlideBack (k : Type u) [CommRing k] (L : List ℕ) (A f : ℕ)
    (R : List ℕ) : FoamCell k :=
  placed k [] L (.interchangeInv (.merge (A + 1) 1) [] (.merge f 1)) R (mergeWord L A 1) *
    placed k (mergeWord L (A + 1) 1) L
      (.interchangeInv (.merge A 1) (eraseZeros [1]) (.merge f 1)) R []

/-- The inverse of `rightMergesSlide`. -/
noncomputable def rightMergesSlideBack (k : Type u) [CommRing k] (L : List ℕ) (A f : ℕ)
    (R : List ℕ) : FoamCell k :=
  placed k [] L (.interchangeInv (.merge A 2) [] (.merge f 1)) R (mergeWord (L ++ [A]) 1 1) *
    placed k (mergeWord L A 2) (L ++ [A]) (.interchangeInv (.merge 1 1) [] (.merge f 1)) R []

variable {L : List ℕ} {A f : ℕ} {R : List ℕ}

/-- The slide of a merge past the square `I`, from the general slide. -/
theorem slideWords_squareI (hA : A + 1 ≤ n) (hf : f + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R)))
      (mergeWord L A 1 ++ squareI (L ++ [A, 1]) 1 1 f)
      (squareI (L ++ [A + 1]) 1 1 f ++ mergeWord L A 1)
      (slideWords k n (eraseZeros L) (mergeWord [] A 1) (eraseZeros [A, 1]) []
        (eraseZeros R) (squareI [] 1 1 f) (eraseZeros [1 + f, 1]))
      (squareISlide k L A f R) := by
  have au : wordAct (webAct n) (mergeWord [] A 1) (some (eraseZeros [A, 1])) =
      some (eraseZeros [A + 1]) := by simpa using wordAct_mergeWord' [] A 1 [] rfl hA
  have av : wordAct (webAct n) (mergeWord [] (1 + f) 1) (some (eraseZeros [1 + f, 1])) =
      some (eraseZeros [1 + f + 1]) := by
    simpa using wordAct_mergeWord' [] (1 + f) 1 [] rfl (show 1 + f + 1 ≤ n by omega)
  have av' : wordAct (webAct n) (splitWord [] 1 (1 + f)) (some (eraseZeros [1 + f + 1])) =
      some (eraseZeros [1, 1 + f]) := by
    simpa [add_comm 1 f, add_comm 1 (f + 1)] using wordAct_splitWord' (n := n) [] 1 (1 + f) [] rfl
  have e := slideWords_append_right (k := k) (M := []) (R := eraseZeros R) (eraseZeros L) au av av'
  have h₁ := slideWords_word (k := k) (n := n) (u := .merge A 1) (v := .split 1 (1 + f)) hA
    trivial L [] [] [] [] [] R rfl rfl
  have h₂ := slideWords_word (k := k) (n := n) (u := .merge A 1) (v := .merge (1 + f) 1) hA
    (show 1 + f + 1 ≤ n by omega) L [] [] [] [] [] R rfl rfl
  simp only [Vertex.word, Vertex.input, List.append_nil, List.nil_append, eraseZeros_nil,
    show 1 + (1 + f) = 1 + f + 1 by omega] at h₁ h₂
  rw [h₁, h₂] at e
  simp only [List.map_append, List.length_nil, Nat.add_zero, List.append_nil] at e
  simp only [← List.length_append, ← eraseZeros_append, map_shift_mergeWord, map_shift_splitWord,
    List.append_assoc, List.cons_append, List.nil_append, List.append_nil] at e
  simpa only [squareI, squareISlide, placed, List.append_assoc, List.cons_append,
    List.nil_append, List.append_nil] using e

/-- The slide of a merge past the square `N`, from the general slide. -/
theorem slideWords_squareN (hA : A + 1 ≤ n) (hf : f + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R)))
      (mergeWord L A 1 ++ squareN (L ++ [A, 1]) 1 1 f)
      (squareN (L ++ [A + 1]) 1 1 f ++ mergeWord L A 1)
      (slideWords k n (eraseZeros L) (mergeWord [] A 1) (eraseZeros [A, 1]) []
        (eraseZeros R) (squareN [] 1 1 f) (eraseZeros [1 + f, 1]))
      (squareNSlide k L A f R) := by
  have au : wordAct (webAct n) (mergeWord [] A 1) (some (eraseZeros [A, 1])) =
      some (eraseZeros [A + 1]) := by simpa using wordAct_mergeWord' [] A 1 [] rfl hA
  have av : wordAct (webAct n) (splitWord [] 1 f) (some (eraseZeros [1 + f, 1])) =
      some (eraseZeros [1, f, 1]) := by
    simpa using wordAct_splitWord' (n := n) [] 1 f [1] rfl
  have av' : wordAct (webAct n) (mergeWord [1] f 1) (some (eraseZeros [1, f, 1])) =
      some (eraseZeros [1, f + 1]) := by
    simpa using wordAct_mergeWord' [1] f 1 [] rfl (show f + 1 ≤ n by omega)
  have e := slideWords_append_right (k := k) (M := []) (R := eraseZeros R) (eraseZeros L) au av av'
  have h₁ := slideWords_word (k := k) (n := n) (u := .merge A 1) (v := .merge f 1) hA
    (show f + 1 ≤ n by omega) L [] [] [] [1] [] R rfl rfl
  have h₂ := slideWords_word (k := k) (n := n) (u := .merge A 1) (v := .split 1 f) hA
    trivial L [] [] [] [] [1] R rfl rfl
  simp only [Vertex.word, Vertex.input, List.append_nil, List.nil_append, eraseZeros_nil,
    List.cons_append] at h₁ h₂
  rw [h₁, h₂] at e
  simp only [List.map_append, List.length_nil, Nat.add_zero, List.append_nil] at e
  simp only [← List.length_append, ← eraseZeros_append, map_shift_mergeWord, map_shift_splitWord,
    List.append_assoc, List.cons_append, List.nil_append, List.append_nil] at e
  simpa only [squareN, squareNSlide, placed, List.append_assoc, List.cons_append,
    List.nil_append, List.append_nil] using e

/-- The labels after the two squares on two uprights. -/
theorem wordAct_square_base (hf : f + 2 ≤ n) :
    wordAct (webAct n) (squareI [] 1 1 f) (some (eraseZeros [1 + f, 1])) =
        some (eraseZeros [1, 1 + f]) ∧
      wordAct (webAct n) (squareN [] 1 1 f) (some (eraseZeros [1 + f, 1])) =
        some (eraseZeros [1, 1 + f]) := by
  constructor
  · rw [squareI, wordAct_append, wordAct_mergeWord' (n := n) [] (1 + f) 1 [] (by simp) (by omega),
      wordAct_splitWord' [] 1 (1 + f) [] (by simp [add_comm, add_left_comm])]
    simp
  · simp only [squareN, List.nil_append]
    rw [wordAct_append, wordAct_splitWord' [] 1 f [1] (by simp),
      wordAct_mergeWord' [1] f 1 [] (by simp) (by omega)]
    simp [add_comm 1 f]

/-- The square from `I` to `N` passes a merge to its left. -/
theorem squareToN_past_merge (hA : A + 1 ≤ n) (hf : f + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R)))
      (mergeWord L A 1 ++ squareI (L ++ [A, 1]) 1 1 f)
      (squareN (L ++ [A + 1]) 1 1 f ++ mergeWord L A 1)
      (whisk k (mergeWord L A 1) [] (squareToN k (L ++ [A, 1]) 1 1 f R) * squareNSlide k L A f R)
      (squareISlide k L A f R *
        whisk k [] (mergeWord L A 1) (squareToN k (L ++ [A + 1]) 1 1 f R)) := by
  have hm := squareToN_mem (k := k) (n := n) [] 1 1 f [] (by omega)
  have au : wordAct (webAct n) (mergeWord [] A 1) (some (eraseZeros [A, 1])) =
      some (eraseZeros [A + 1]) := by simpa using wordAct_mergeWord' [] A 1 [] rfl hA
  obtain ⟨ax, ay⟩ := wordAct_square_base (n := n) (f := f) hf
  have e := slideWords_natural_right (k := k) (M := []) (R := eraseZeros R) (eraseZeros L) au ax ay
    (by simpa using hm)
  have s₁ := slideWords_squareI (k := k) (L := L) (R := R) hA hf
  have s₂ := slideWords_squareN (k := k) (L := L) (R := R) hA hf
  have m₁ := whisk_mem (o := some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R))) (mergeWord L A 1) []
    (squareToN_mem (k := k) (n := n) (L ++ [A, 1]) 1 1 f R (by omega)) (by simp) rfl rfl
  have m₂ := whisk_mem (o := some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R))) []
    (mergeWord L A 1) (squareToN_mem (k := k) (n := n) (L ++ [A + 1]) 1 1 f R (by omega))
    ((wordAct_mergeWord' L A 1 ((1 + f) :: 1 :: R) (by simp) hA).trans (by simp)) rfl rfl
  simp only [squareI, squareN, List.map_append, List.length_nil, Nat.add_zero, List.append_nil]
    at e s₁ s₂ m₁ m₂
  simp only [← List.length_append, ← eraseZeros_append, map_shift_mergeWord, map_shift_splitWord,
    sheeted_squareToN, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
    at e s₁ s₂ m₁ m₂
  simp only [squareI, squareN, List.append_assoc, List.cons_append, List.nil_append]
  exact ((FoamEq.mul_left m₁ s₂.symm).trans e).trans (s₁.mul_right m₂)

/-- The square from `N` to `I` passes a merge to its left. -/
theorem squareToI_past_merge (hA : A + 1 ≤ n) (hf : f + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R)))
      (mergeWord L A 1 ++ squareN (L ++ [A, 1]) 1 1 f)
      (squareI (L ++ [A + 1]) 1 1 f ++ mergeWord L A 1)
      (whisk k (mergeWord L A 1) [] (squareToI k (L ++ [A, 1]) 1 1 f R) * squareISlide k L A f R)
      (squareNSlide k L A f R *
        whisk k [] (mergeWord L A 1) (squareToI k (L ++ [A + 1]) 1 1 f R)) := by
  have hm := squareToI_mem (k := k) (n := n) [] 1 1 f [] (by omega)
  have au : wordAct (webAct n) (mergeWord [] A 1) (some (eraseZeros [A, 1])) =
      some (eraseZeros [A + 1]) := by simpa using wordAct_mergeWord' [] A 1 [] rfl hA
  obtain ⟨ax, ay⟩ := wordAct_square_base (n := n) (f := f) hf
  have e := slideWords_natural_right (k := k) (M := []) (R := eraseZeros R) (eraseZeros L) au ay ax
    (by simpa using hm)
  have s₁ := slideWords_squareI (k := k) (L := L) (R := R) hA hf
  have s₂ := slideWords_squareN (k := k) (L := L) (R := R) hA hf
  have m₁ := whisk_mem (o := some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R))) (mergeWord L A 1) []
    (squareToI_mem (k := k) (n := n) (L ++ [A, 1]) 1 1 f R (by omega)) (by simp) rfl rfl
  have m₂ := whisk_mem (o := some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R))) []
    (mergeWord L A 1) (squareToI_mem (k := k) (n := n) (L ++ [A + 1]) 1 1 f R (by omega))
    ((wordAct_mergeWord' L A 1 ((1 + f) :: 1 :: R) (by simp) hA).trans (by simp)) rfl rfl
  simp only [squareI, squareN, List.map_append, List.length_nil, Nat.add_zero, List.append_nil]
    at e s₁ s₂ m₁ m₂
  simp only [← List.length_append, ← eraseZeros_append, map_shift_mergeWord, map_shift_splitWord,
    sheeted_squareToI, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
    at e s₁ s₂ m₁ m₂
  simp only [squareI, squareN, List.append_assoc, List.cons_append, List.nil_append]
  exact ((FoamEq.mul_left m₁ s₁.symm).trans e).trans (s₂.mul_right m₂)

/-- The slides of two merges past a merge to their right, from the general slides. -/
theorem slideWords_merges (hA : A + 2 ≤ n) (hf : f + 1 ≤ n) :
    slideWords k n (eraseZeros L) (mergeLeft [] A 1 1) (eraseZeros [A, 1, 1]) []
        (eraseZeros R) (mergeWord [] f 1) (eraseZeros [f, 1]) = mergesSlide k L A f R ∧
    slideWords k n (eraseZeros L) (mergeRight [] A 1 1) (eraseZeros [A, 1, 1]) []
        (eraseZeros R) (mergeWord [] f 1) (eraseZeros [f, 1]) =
      rightMergesSlide k L A f R := by
  have a₁ : wordAct (webAct n) (mergeWord [] A 1) (some (eraseZeros [A, 1, 1])) =
      some (eraseZeros [A + 1, 1]) := by
    simpa using wordAct_mergeWord' [] A 1 [1] rfl (show A + 1 ≤ n by omega)
  have b₁ : wordAct (webAct n) (mergeWord [] (A + 1) 1) (some (eraseZeros [A + 1, 1])) =
      some (eraseZeros [A + 1 + 1]) := by
    simpa using wordAct_mergeWord' [] (A + 1) 1 [] rfl (show A + 1 + 1 ≤ n by omega)
  have a₂ : wordAct (webAct n) (mergeWord [A] 1 1) (some (eraseZeros [A, 1, 1])) =
      some (eraseZeros [A, 2]) := by
    simpa using wordAct_mergeWord' [A] 1 1 [] rfl (show 1 + 1 ≤ n by omega)
  have b₂ : wordAct (webAct n) (mergeWord [] A 2) (some (eraseZeros [A, 2])) =
      some (eraseZeros [A + 2]) := by
    simpa using wordAct_mergeWord' [] A 2 [] rfl hA
  have h₁ := slideWords_word (k := k) (n := n) (u := .merge A 1) (v := .merge f 1)
    (show A + 1 ≤ n by omega) hf L [] [1] [] [] [] R rfl rfl
  have h₂ := slideWords_word (k := k) (n := n) (u := .merge (A + 1) 1) (v := .merge f 1)
    (show A + 1 + 1 ≤ n by omega) hf L [] [] [] [] [] R rfl rfl
  have h₃ := slideWords_word (k := k) (n := n) (u := .merge 1 1) (v := .merge f 1)
    (show 1 + 1 ≤ n by omega) hf L [A] [] [] [] [] R rfl rfl
  have h₄ := slideWords_word (k := k) (n := n) (u := .merge A 2) (v := .merge f 1)
    hA hf L [] [] [] [] [] R rfl rfl
  simp only [Vertex.word, Vertex.input, List.append_nil, List.nil_append, eraseZeros_nil,
    List.cons_append] at h₁ h₂ h₃ h₄
  simp only [mergeLeft, mergeRight, List.nil_append, Nat.reduceAdd]
  constructor
  · rw [slideWords_append_left (eraseZeros L) (M := []) (R := eraseZeros R) _ _ a₁ b₁, h₁, h₂]
    simp only [map_shift_mergeWord, mergesSlide, placed, List.append_nil]
  · rw [slideWords_append_left (eraseZeros L) (M := []) (R := eraseZeros R) _ _ a₂ b₂, h₃, h₄]
    simp only [map_shift_mergeWord, rightMergesSlide, placed, List.append_nil]

/-- A seam crossing of merges passes a merge to its right, in the two directions. -/
theorem mergeSeam_past_merge (hA : A + 2 ≤ n) (hf : f + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, 1, 1, f, 1] ++ R)))
      (mergeLeft L A 1 1 ++ mergeWord (L ++ [A, 1, 1]) f 1)
      (mergeWord (L ++ [A + 2]) f 1 ++ mergeRight L A 1 1)
      (whisk k [] (mergeWord (L ++ [A, 1, 1]) f 1) (mergeCoassoc k L A 1 1 ((f + 1) :: R)) *
        rightMergesSlide k L A f R)
      (mergesSlide k L A f R *
        whisk k (mergeWord (L ++ [A + 2]) f 1) [] (mergeCoassoc k L A 1 1 (f :: 1 :: R))) ∧
    FoamEq k n (some (eraseZeros (L ++ [A, 1, 1, f, 1] ++ R)))
      (mergeRight L A 1 1 ++ mergeWord (L ++ [A, 1, 1]) f 1)
      (mergeWord (L ++ [A + 2]) f 1 ++ mergeLeft L A 1 1)
      (whisk k [] (mergeWord (L ++ [A, 1, 1]) f 1) (mergeAssoc k L A 1 1 ((f + 1) :: R)) *
        mergesSlide k L A f R)
      (rightMergesSlide k L A f R *
        whisk k (mergeWord (L ++ [A + 2]) f 1) [] (mergeAssoc k L A 1 1 (f :: 1 :: R))) := by
  have hc := mergeCoassoc_mem (k := k) (n := n) [] A 1 1 [] (by omega)
  have ha := mergeAssoc_mem (k := k) (n := n) [] A 1 1 [] (by omega)
  have al : wordAct (webAct n) (mergeLeft [] A 1 1) (some (eraseZeros [A, 1, 1])) =
      some (eraseZeros [A + 2]) := by
    simpa using wordAct_mergeLeft [] A 1 1 [] (show A + 1 + 1 ≤ n by omega)
  have ar : wordAct (webAct n) (mergeRight [] A 1 1) (some (eraseZeros [A, 1, 1])) =
      some (eraseZeros [A + 2]) := by
    simpa using wordAct_mergeRight [] A 1 1 [] (show A + 1 + 1 ≤ n by omega)
  have az : wordAct (webAct n) (mergeWord [] f 1) (some (eraseZeros [f, 1])) =
      some (eraseZeros [f + 1]) := by
    simpa using wordAct_mergeWord' [] f 1 [] rfl hf
  have e₁ := slideWords_natural_left (k := k) (M := []) (R := eraseZeros R) (eraseZeros L) al ar az
    (by simpa using hc)
  have e₂ := slideWords_natural_left (k := k) (M := []) (R := eraseZeros R) (eraseZeros L) ar al az
    (by simpa using ha)
  rw [(slideWords_merges (k := k) (L := L) (R := R) hA hf).1,
    (slideWords_merges (k := k) (L := L) (R := R) hA hf).2] at e₁ e₂
  simp only [mergeLeft, mergeRight, List.map_append, List.length_nil, Nat.add_zero,
    List.append_nil] at e₁ e₂
  simp only [← List.length_append, ← eraseZeros_append, map_shift_mergeWord,
    sheeted_mergeCoassoc, sheeted_mergeAssoc, List.append_assoc, List.cons_append,
    List.nil_append, List.append_nil] at e₁ e₂
  simp only [mergeLeft, mergeRight, List.append_assoc, List.cons_append, List.nil_append]
  exact ⟨e₁, e₂⟩

/-- The slides of the merge past the squares are inverse to the slides back. -/
theorem squareSlideBack_mul (hA : A + 1 ≤ n) (hf : f + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R)))
      (squareI (L ++ [A + 1]) 1 1 f ++ mergeWord L A 1)
      (squareI (L ++ [A + 1]) 1 1 f ++ mergeWord L A 1)
      (squareISlideBack k L A f R * squareISlide k L A f R) 1 ∧
    FoamEq k n (some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R)))
      (squareN (L ++ [A + 1]) 1 1 f ++ mergeWord L A 1)
      (squareN (L ++ [A + 1]) 1 1 f ++ mergeWord L A 1)
      (squareNSlideBack k L A f R * squareNSlide k L A f R) 1 := by
  have w₁ : wordAct (webAct n) (mergeWord (L ++ [A, 1]) (1 + f) 1)
      (some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R))) =
      some (eraseZeros (L ++ [A, 1, 1 + (1 + f)] ++ R)) := by
    rw [wordAct_mergeWord' (L ++ [A, 1]) (1 + f) 1 R (by simp) (by omega)]
    simp [add_comm, add_left_comm]
  have w₂ : wordAct (webAct n) (splitWord (L ++ [A, 1]) 1 f)
      (some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R))) =
      some (eraseZeros (L ++ [A, 1, 1, f, 1] ++ R)) := by
    rw [wordAct_splitWord' (L ++ [A, 1]) 1 f (1 :: R) (by simp)]
    simp
  have hu : Vertex.WeakFits n (.merge A 1) := hA
  have hp : Vertex.WeakFits n (.merge (1 + f) 1) := show 1 + f + 1 ≤ n by omega
  have hq : Vertex.WeakFits n (.merge f 1) := show f + 1 ≤ n by omega
  constructor
  · have i₁ := ((pieceCell_interchange_mul (k := k) L (.merge A 1) [] (.split 1 (1 + f)) R hu
      trivial).2).whisk [] (mergeWord (L ++ [A, 1]) (1 + f) 1)
      (o := some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R)))
      (w₁.trans (by simp [Vertex.input])) rfl rfl
    have i₂ := ((pieceCell_interchange_mul (k := k) L (.merge A 1) [] (.merge (1 + f) 1) R hu
      hp).2).whisk (splitWord (L ++ [A + 1]) 1 (1 + f)) []
      (o := some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R))) (by simp [Vertex.input]) rfl rfl
    have c₂ := whisk_mem (o := some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R)))
      (splitWord (L ++ [A + 1]) 1 (1 + f)) []
      (pieceCell_interchange_mem (k := k) L (.merge A 1) [] (.merge (1 + f) 1) R hu hp).2
      (by simp [Vertex.input]) rfl rfl
    have c₂' := whisk_mem (o := some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R)))
      (splitWord (L ++ [A + 1]) 1 (1 + f)) []
      (pieceCell_interchange_mem (k := k) L (.merge A 1) [] (.merge (1 + f) 1) R hu hp).1
      (by simp [Vertex.input]) rfl rfl
    simp only [map_mul, map_one, Vertex.word, Vertex.input, Vertex.output, eraseZeros_nil,
      squareI, squareISlide, squareISlideBack, placed, List.append_assoc, List.cons_append,
      List.nil_append, List.append_nil] at i₁ i₂ c₂ c₂' ⊢
    exact FoamEq.mul_nested c₂ c₂' i₂ i₁
  · have i₁ := ((pieceCell_interchange_mul (k := k) L (.merge A 1) [1] (.merge f 1) R hu
      hq).2).whisk [] (splitWord (L ++ [A, 1]) 1 f)
      (o := some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R)))
      (w₂.trans (by simp [Vertex.input])) rfl rfl
    have i₂ := ((pieceCell_interchange_mul (k := k) L (.merge A 1) [] (.split 1 f) (1 :: R) hu
      trivial).2).whisk (mergeWord (L ++ [A + 1, 1]) f 1) []
      (o := some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R))) (by simp [Vertex.input]) rfl rfl
    have c₂ := whisk_mem (o := some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R)))
      (mergeWord (L ++ [A + 1, 1]) f 1) []
      (pieceCell_interchange_mem (k := k) (n := n) L (.merge A 1) [] (.split 1 f) (1 :: R) hu
        trivial).2
      (by simp [Vertex.input]) rfl rfl
    have c₂' := whisk_mem (o := some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R)))
      (mergeWord (L ++ [A + 1, 1]) f 1) []
      (pieceCell_interchange_mem (k := k) (n := n) L (.merge A 1) [] (.split 1 f) (1 :: R) hu
        trivial).1
      (by simp [Vertex.input]) rfl rfl
    simp only [map_mul, map_one, Vertex.word, Vertex.input, Vertex.output, eraseZeros_nil,
      squareN, squareNSlide, squareNSlideBack, placed, List.append_assoc, List.cons_append,
      List.nil_append, List.append_nil] at i₁ i₂ c₂ c₂' ⊢
    exact FoamEq.mul_nested c₂ c₂' i₂ i₁

/-- The slides of two merges past a merge to their right are invertible. -/
theorem mergesSlide_inverse (hA : A + 2 ≤ n) (hf : f + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, 1, 1, f, 1] ++ R)))
      (mergeLeft L A 1 1 ++ mergeWord (L ++ [A, 1, 1]) f 1)
      (mergeLeft L A 1 1 ++ mergeWord (L ++ [A, 1, 1]) f 1)
      (mergesSlide k L A f R * mergesSlideBack k L A f R) 1 ∧
    FoamEq k n (some (eraseZeros (L ++ [A, 1, 1, f, 1] ++ R)))
      (mergeRight L A 1 1 ++ mergeWord (L ++ [A, 1, 1]) f 1)
      (mergeRight L A 1 1 ++ mergeWord (L ++ [A, 1, 1]) f 1)
      (rightMergesSlide k L A f R * rightMergesSlideBack k L A f R) 1 ∧
    FoamEq k n (some (eraseZeros (L ++ [A, 1, 1, f, 1] ++ R)))
      (mergeWord (L ++ [A + 2]) f 1 ++ mergeRight L A 1 1)
      (mergeWord (L ++ [A + 2]) f 1 ++ mergeRight L A 1 1)
      (rightMergesSlideBack k L A f R * rightMergesSlide k L A f R) 1 := by
  have hv : Vertex.WeakFits n (.merge f 1) := hf
  have hm : Vertex.WeakFits n (.merge A 1) := show A + 1 ≤ n by omega
  have hm' : Vertex.WeakFits n (.merge (A + 1) 1) := show A + 1 + 1 ≤ n by omega
  have hd : Vertex.WeakFits n (.merge 1 1) := show 1 + 1 ≤ n by omega
  have hU : Vertex.WeakFits n (.merge A 2) := hA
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
  have i₁ := ((pieceCell_interchange_mul (k := k) L (.merge A 1) [1] (.merge f 1) R hm
    hv).1).whisk (mergeWord L (A + 1) 1) []
    (o := some (eraseZeros (L ++ [A, 1, 1, f, 1] ++ R))) (by simp [Vertex.input]) rfl rfl
  have j₁ := ((pieceCell_interchange_mul (k := k) L (.merge (A + 1) 1) [] (.merge f 1) R hm'
    hv).1).whisk [] (mergeWord L A 1)
    (o := some (eraseZeros (L ++ [A, 1, 1, f, 1] ++ R)))
    (w₁.trans (by simp [Vertex.input])) rfl rfl
  have c₁ := whisk_mem (o := some (eraseZeros (L ++ [A, 1, 1, f, 1] ++ R)))
    (mergeWord L (A + 1) 1) []
    (pieceCell_interchange_mem (k := k) (n := n) L (.merge A 1) [1] (.merge f 1) R hm hv).1
    (by simp [Vertex.input]) rfl rfl
  have c₁' := whisk_mem (o := some (eraseZeros (L ++ [A, 1, 1, f, 1] ++ R)))
    (mergeWord L (A + 1) 1) []
    (pieceCell_interchange_mem (k := k) (n := n) L (.merge A 1) [1] (.merge f 1) R hm hv).2
    (by simp [Vertex.input]) rfl rfl
  have i₂ := (pieceCell_interchange_mul (k := k) (n := n) (L ++ [A]) (.merge 1 1) [] (.merge f 1) R
    hd hv).1.whisk (mergeWord L A 2) []
    (o := some (eraseZeros (L ++ [A, 1, 1, f, 1] ++ R))) (by simp [Vertex.input]) rfl rfl
  have i₂' := (pieceCell_interchange_mul (k := k) (n := n) (L ++ [A]) (.merge 1 1) [] (.merge f 1)
    R hd hv).2.whisk (mergeWord L A 2) []
    (o := some (eraseZeros (L ++ [A, 1, 1, f, 1] ++ R))) (by simp [Vertex.input]) rfl rfl
  have j₂ := ((pieceCell_interchange_mul (k := k) L (.merge A 2) [] (.merge f 1) R hU
    hv).1).whisk [] (mergeWord (L ++ [A]) 1 1)
    (o := some (eraseZeros (L ++ [A, 1, 1, f, 1] ++ R)))
    (w₂.trans (by simp [Vertex.input])) rfl rfl
  have j₂' := ((pieceCell_interchange_mul (k := k) L (.merge A 2) [] (.merge f 1) R hU
    hv).2).whisk [] (mergeWord (L ++ [A]) 1 1)
    (o := some (eraseZeros (L ++ [A, 1, 1, f, 1] ++ R)))
    (w₂.trans (by simp [Vertex.input])) rfl rfl
  have c₂ := whisk_mem (o := some (eraseZeros (L ++ [A, 1, 1, f, 1] ++ R))) (mergeWord L A 2) []
    (pieceCell_interchange_mem (k := k) (n := n) (L ++ [A]) (.merge 1 1) [] (.merge f 1) R hd hv).1
    (by simp [Vertex.input]) rfl rfl
  have c₂' := whisk_mem (o := some (eraseZeros (L ++ [A, 1, 1, f, 1] ++ R))) (mergeWord L A 2) []
    (pieceCell_interchange_mem (k := k) (n := n) (L ++ [A]) (.merge 1 1) [] (.merge f 1) R hd hv).2
    (by simp [Vertex.input]) rfl rfl
  have d₂ := whisk_mem (o := some (eraseZeros (L ++ [A, 1, 1, f, 1] ++ R))) []
    (mergeWord (L ++ [A]) 1 1)
    (pieceCell_interchange_mem (k := k) (n := n) L (.merge A 2) [] (.merge f 1) R hU hv).1
    (w₂.trans (by simp [Vertex.input])) rfl rfl
  have d₂' := whisk_mem (o := some (eraseZeros (L ++ [A, 1, 1, f, 1] ++ R))) []
    (mergeWord (L ++ [A]) 1 1)
    (pieceCell_interchange_mem (k := k) (n := n) L (.merge A 2) [] (.merge f 1) R hU hv).2
    (w₂.trans (by simp [Vertex.input])) rfl rfl
  simp only [map_mul, map_one, Vertex.word, Vertex.input, Vertex.output, eraseZeros_nil,
    mergesSlide, mergesSlideBack, rightMergesSlide, rightMergesSlideBack, placed, mergeLeft,
    mergeRight, List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
    Nat.reduceAdd] at i₁ j₁ c₁ c₁' i₂ i₂' j₂ j₂' c₂ c₂' d₂ d₂' ⊢
  exact ⟨FoamEq.mul_nested c₁ c₁' i₁ j₁, FoamEq.mul_nested c₂ c₂' i₂ j₂,
    FoamEq.mul_nested d₂' d₂ j₂' i₂'⟩

end FoamCat
