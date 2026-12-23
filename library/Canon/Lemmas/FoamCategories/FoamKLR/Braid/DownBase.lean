/-
The foams after the square, the last upright carrying 2.
-/
import Canon.Lemmas.FoamCategories.FoamKLR.Braid.DownLift

/-!
# The exchanges after the square, the last upright carrying a 2

With the lowest split slid away, the exchange of two merges, the seam crossing of merges and the
slide of the rung are the middle part of `tripleSecondB` followed by slides of the merge `A`, `1`.

* `FoamCat.downBase`, `FoamCat.downBaseNormal`: the two composites.
* `FoamCat.downBase_eq`: they are equal.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The exchange, the seam crossing and the slide of the rung. -/
noncomputable def downBase (k : Type u) [CommRing k] (n : ℕ) (L : List ℕ) (A f : ℕ) (R : List ℕ) :
    FoamCell k :=
  whisk k [] (splitWord (L ++ [A, f + 1]) 1 1)
      (whisk k (mergeWord (L ++ [A + 1]) (f + 1) 1) []
          (placed k [] L (.interchange (.merge A 1) [] (.merge f 1)) (1 :: R)
            (splitWord (L ++ [A]) 1 f)) *
        whisk k [] (eRung L A f 1) (mergeCoassoc k (L ++ [A + 1]) f 1 1 R)) *
    whisk k (mergeRight (L ++ [A + 1]) f 1 1) []
      (slideWords k n (eraseZeros L) (eRung [] A f 1) (eraseZeros [A, f + 1]) [] (eraseZeros R)
        (splitWord [] 1 1) (eraseZeros [2]))

/-- The merge of `A`, `1` slid past the rung `2` and its digon. -/
noncomputable def mergePastDigon (k : Type u) [CommRing k] (n : ℕ) (L : List ℕ) (A f : ℕ)
    (R : List ℕ) : FoamCell k :=
  placed k [] L (.interchange (.merge A 1) [] (.merge f 2)) R
      (mergeWord (L ++ [A, 1, f]) 1 1 ++ splitWord (L ++ [A, 1, f]) 1 1 ++
        splitWord (L ++ [A]) 1 f) *
    whisk k (mergeWord (L ++ [A + 1]) f 2) (splitWord (L ++ [A]) 1 f)
      (slideWords k n (eraseZeros L) (mergeWord [] A 1) (eraseZeros [A, 1]) [] (eraseZeros R)
        (mergeWord [f] 1 1 ++ splitWord [f] 1 1) (eraseZeros [f, 2]))

/-- The middle part of `tripleSecondB`, followed by the slides of the merge. -/
noncomputable def downBaseNormal (k : Type u) [CommRing k] (n : ℕ) (L : List ℕ) (A f : ℕ)
    (R : List ℕ) : FoamCell k :=
  placed k [] L (.interchangeInv (.merge A 1) [] (.merge (f + 1) 1)) R
      (squareN (L ++ [A]) 1 1 f ++ splitWord (L ++ [A, f + 1]) 1 1) *
    whisk k (mergeWord L A 1) []
      (whisk k [] (splitWord (L ++ [A]) 1 f ++ splitWord (L ++ [A] ++ [f + 1]) 1 1)
          (mergeCoassoc k (L ++ [A] ++ [1]) f 1 1 R) *
        placed k (mergeWord (L ++ [A] ++ [1]) f 2 ++ mergeWord (L ++ [A] ++ [1, f]) 1 1) (L ++ [A])
          (.interchange (.split 1 f) [] (.split 1 1)) R []) *
    mergePastDigon k n L A f R

variable {L : List ℕ} {A f : ℕ} {R : List ℕ}

/-- Two merges under a merge slide past it, joined by a seam crossing. -/
theorem mergeSlides_coassoc (hA : A + 1 ≤ n) (hf : f + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, 1, f, 1, 1] ++ R)))
      (mergeWord L A 1 ++ mergeLeft (L ++ [A, 1]) f 1 1)
      (mergeRight (L ++ [A + 1]) f 1 1 ++ mergeWord L A 1)
      (whisk k [] (mergeWord (L ++ [A, 1]) f 1)
          (pieceCell k L (.interchange (.merge A 1) [] (.merge (f + 1) 1)) R) *
        whisk k (mergeWord (L ++ [A + 1]) (f + 1) 1) []
          (pieceCell k L (.interchange (.merge A 1) [] (.merge f 1)) (1 :: R)) *
        whisk k [] (mergeWord L A 1) (mergeCoassoc k (L ++ [A + 1]) f 1 1 R))
      (whisk k (mergeWord L A 1) [] (mergeCoassoc k (L ++ [A, 1]) f 1 1 R) *
        whisk k [] (mergeWord (L ++ [A, 1, f]) 1 1)
          (pieceCell k L (.interchange (.merge A 1) [] (.merge f 2)) R) *
        whisk k (mergeWord (L ++ [A + 1]) f 2) []
          (slideWords k n (eraseZeros L) (mergeWord [] A 1) (eraseZeros [A, 1]) [] (eraseZeros R)
            (mergeWord [f] 1 1) (eraseZeros [f, 1, 1]))) := by
  have au : wordAct (webAct n) (mergeWord [] A 1) (some (eraseZeros [A, 1])) =
      some (eraseZeros [A + 1]) := by simpa using wordAct_mergeWord' [] A 1 [] rfl hA
  have b₁ : wordAct (webAct n) (mergeWord [] f 1) (some (eraseZeros [f, 1, 1])) =
      some (eraseZeros [f + 1, 1]) := by
    simpa using wordAct_mergeWord' [] f 1 [1] rfl (show f + 1 ≤ n by omega)
  have b₂ : wordAct (webAct n) (mergeWord [] (f + 1) 1) (some (eraseZeros [f + 1, 1])) =
      some (eraseZeros [f + 2]) := by
    simpa using wordAct_mergeWord' [] (f + 1) 1 [] rfl (show f + 1 + 1 ≤ n by omega)
  have c₁ : wordAct (webAct n) (mergeWord [f] 1 1) (some (eraseZeros [f, 1, 1])) =
      some (eraseZeros [f, 2]) := by
    simpa using wordAct_mergeWord' [f] 1 1 [] rfl (show 1 + 1 ≤ n by omega)
  have c₂ : wordAct (webAct n) (mergeWord [] f 2) (some (eraseZeros [f, 2])) =
      some (eraseZeros [f + 2]) := by
    simpa using wordAct_mergeWord' [] f 2 [] rfl hf
  have eL := slideWords_append_right (k := k) (M := []) (R := eraseZeros R) (eraseZeros L) au b₁ b₂
  have eR := slideWords_append_right (k := k) (M := []) (R := eraseZeros R) (eraseZeros L) au c₁ c₂
  have h₁ := slideWords_word (k := k) (n := n) (u := .merge A 1) (v := .merge (f + 1) 1) hA
    (show f + 1 + 1 ≤ n by omega) L [] [] [] [] [] R (p := eraseZeros [A, 1])
    (q := eraseZeros [f + 1, 1]) (by simp [Vertex.input]) (by simp [Vertex.input])
  have h₂ := slideWords_word (k := k) (n := n) (u := .merge A 1) (v := .merge f 1) hA
    (show f + 1 ≤ n by omega) L [] [] [] [] [1] R (p := eraseZeros [A, 1])
    (q := eraseZeros [f, 1, 1]) (by simp [Vertex.input]) (by simp [Vertex.input])
  have h₃ := slideWords_word (k := k) (n := n) (u := .merge A 1) (v := .merge f 2) hA hf L
    [] [] [] [] [] R (p := eraseZeros [A, 1]) (q := eraseZeros [f, 2]) (by simp [Vertex.input])
    (by simp [Vertex.input])
  simp only [Vertex.word, List.append_nil, List.nil_append, eraseZeros_nil,
    List.cons_append] at h₁ h₂ h₃
  rw [h₁, h₂] at eL
  rw [h₃] at eR
  have hzL := wordAct_append_of_eq b₁ b₂
  have hzR := wordAct_append_of_eq c₁ c₂
  have hσ := mergeCoassoc_mem (k := k) (n := n) [] f 1 1 [] (by omega)
  simp only [mergeLeft, mergeRight, List.nil_append, List.append_nil, Nat.reduceAdd] at hσ
  have nat := slideWords_natural_right (k := k) (L := eraseZeros L) (M := []) (R := eraseZeros R)
    au hzL hzR hσ
  have hC := mergeCoassoc_mem (k := k) (n := n) (L ++ [A + 1]) f 1 1 R (by omega)
  have m₁ := whisk_mem (o := some (eraseZeros (L ++ [A, 1, f, 1, 1] ++ R))) [] (mergeWord L A 1)
    hC
    (by
      rw [wordAct_mergeWord' L A 1 (f :: 1 :: 1 :: R) (by simp) hA]
      simp) rfl rfl
  have hC' := mergeCoassoc_mem (k := k) (n := n) (L ++ [A, 1]) f 1 1 R (by omega)
  have m₂ := whisk_mem (o := some (eraseZeros (L ++ [A, 1, f, 1, 1] ++ R))) (mergeWord L A 1) []
    hC' (by simp) rfl rfl
  simp only [List.map_append, List.length_nil, Nat.add_zero, List.append_nil] at eL eR nat
  simp only [← List.length_append, ← eraseZeros_append, sheeted_mergeCoassoc, mergeLeft,
    mergeRight, Nat.reduceAdd, map_shift_mergeWord, List.append_assoc, List.cons_append,
    List.nil_append, List.append_nil, mul_assoc] at eL eR nat m₁ m₂ ⊢
  have s₁ := eL.symm.mul_right m₁
  have s₃ := FoamEq.mul_left m₂ eR
  simp only [mul_assoc] at s₁ s₃
  exact s₁.trans (nat.symm.trans s₃)

/-- The two composites after the square are equal. -/
theorem downBase_eq (hA : A + 1 ≤ n) (hf : f + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, f + 1, 2] ++ R)))
      (mergeWord (L ++ [A + 1]) (f + 1) 1 ++ mergeWord L A 1 ++ squareN (L ++ [A]) 1 1 f ++
        splitWord (L ++ [A, f + 1]) 1 1)
      (mergeRight (L ++ [A + 1]) f 1 1 ++ splitWord (L ++ [A + 1, f]) 1 1 ++ eRung L A f 1)
      (downBase k n L A f R) (downBaseNormal k n L A f R) := by
  have au : wordAct (webAct n) (splitWord [A] 1 f) (some (eraseZeros [A, f + 1])) =
      some (eraseZeros [A, 1, f]) := by
    simpa using wordAct_splitWord' (n := n) [A] 1 f [] (by simp [add_comm 1 f])
  have av : wordAct (webAct n) (mergeWord [] A 1) (some (eraseZeros [A, 1, f])) =
      some (eraseZeros [A + 1, f]) := by simpa using wordAct_mergeWord' [] A 1 [f] rfl hA
  have el := slideWords_append_left (k := k) (M := []) (R := eraseZeros R) (L := eraseZeros L)
    (splitWord [] 1 1) (eraseZeros [2]) au av
  have g₁ := slideWords_word (k := k) (n := n) (u := .merge A 1) (v := .split 1 1) hA trivial L
    [] [f] [] [] [] R (p := eraseZeros [A, 1, f]) (q := eraseZeros [2]) (by simp [Vertex.input])
    (by simp [Vertex.input])
  have g₂ := slideWords_word (k := k) (n := n) (u := .split 1 f) (v := .split 1 1) trivial trivial L
    [A] [] [] [] [] R (p := eraseZeros [A, f + 1]) (q := eraseZeros [2])
    (by simp [Vertex.input, add_comm 1 f]) (by simp [Vertex.input])
  have g₃ := slideWords_word (k := k) (n := n) (u := .merge A 1) (v := .split 1 1) hA trivial L
    [] [] [] [f] [] R (p := eraseZeros [A, 1]) (q := eraseZeros [f, 2]) (by simp [Vertex.input])
    (by simp [Vertex.input])
  simp only [Vertex.word, List.append_nil, List.nil_append, eraseZeros_nil] at g₁ g₂ g₃
  rw [g₁, g₂] at el
  have ap : wordAct (webAct n) (mergeWord [] A 1) (some (eraseZeros [A, 1])) =
      some (eraseZeros [A + 1]) := by simpa using wordAct_mergeWord' [] A 1 [] rfl hA
  have d₁ : wordAct (webAct n) (splitWord [f] 1 1) (some (eraseZeros [f, 2])) =
      some (eraseZeros [f, 1, 1]) := by
    simpa using wordAct_splitWord' (n := n) [f] 1 1 [] (by simp)
  have d₂ : wordAct (webAct n) (mergeWord [f] 1 1) (some (eraseZeros [f, 1, 1])) =
      some (eraseZeros [f, 2]) := by
    simpa using wordAct_mergeWord' [f] 1 1 [] rfl (show 1 + 1 ≤ n by omega)
  have eD := slideWords_append_right (k := k) (M := []) (R := eraseZeros R) (eraseZeros L) ap d₁ d₂
  rw [g₃] at eD
  have hT := slideWords_mem (k := k) (M := []) (R := eraseZeros R) (eraseZeros L) ap d₂
  have hp₁ := pieceCell_interchange_mem (k := k) (n := n) L (.merge A 1) [] (.merge (f + 1) 1) R hA
    (show f + 1 + 1 ≤ n by omega)
  have i₁ := (pieceCell_interchange_mul (k := k) (n := n) L (.merge A 1) [] (.merge (f + 1) 1) R hA
    (show f + 1 + 1 ≤ n by omega)).2
  have hp₂ := pieceCell_interchange_mem (k := k) (n := n) L (.merge A 1) [] (.merge f 2) R hA hf
  have hp₃ := pieceCell_interchange_mem (k := k) (n := n) (L ++ [A]) (.split 1 f) [] (.split 1 1) R
    trivial trivial
  have hp₄ := pieceCell_interchange_mem (k := k) (n := n) L (.merge A 1) [f] (.split 1 1) R hA
    trivial
  simp only [Vertex.word, Vertex.input, Vertex.output, eraseZeros_nil, List.append_assoc,
    List.cons_append, List.nil_append, List.append_nil] at hp₁ i₁ hp₂ hp₃ hp₄
  simp only [List.map_append, List.length_nil, Nat.add_zero, List.append_nil] at el eD hT
  simp only [← List.length_append, ← eraseZeros_append, map_shift_mergeWord, map_shift_splitWord,
    List.append_assoc, List.cons_append, List.nil_append, List.append_nil] at el eD hT
  have wS : wordAct (webAct n) (splitWord (L ++ [A]) 1 f ++ splitWord (L ++ [A, f + 1]) 1 1)
      (some (eraseZeros (L ++ [A, f + 1, 2] ++ R))) =
      some (eraseZeros (L ++ [A, 1, f, 1, 1] ++ R)) := by
    rw [wordAct_append, wordAct_splitWord' (L ++ [A, f + 1]) 1 1 R (by simp),
      wordAct_splitWord' (L ++ [A]) 1 f (1 :: 1 :: R) (by simp [add_comm 1 f])]
    simp
  have wN : wordAct (webAct n) (squareN (L ++ [A]) 1 1 f ++ splitWord (L ++ [A, f + 1]) 1 1)
      (some (eraseZeros (L ++ [A, f + 1, 2] ++ R))) =
      some (eraseZeros (L ++ [A, 1, f + 1, 1] ++ R)) := by
    rw [squareN, List.append_assoc, wordAct_append, wS,
      wordAct_mergeWord' (L ++ [A] ++ [1]) f 1 (1 :: R) (by simp) (by omega)]
    simp
  have w2 : wordAct (webAct n) (splitWord (L ++ [A, 1, f]) 1 1 ++ splitWord (L ++ [A]) 1 f)
      (some (eraseZeros (L ++ [A, f + 1, 2] ++ R))) =
      some (eraseZeros (L ++ [A, 1, f, 1, 1] ++ R)) := by
    rw [wordAct_append, wordAct_splitWord' (L ++ [A]) 1 f (2 :: R) (by simp [add_comm 1 f]),
      wordAct_splitWord' (L ++ [A, 1, f]) 1 1 R (by simp)]
    simp
  have e₁ := i₁.whisk [] (squareN (L ++ [A]) 1 1 f ++ splitWord (L ++ [A, f + 1]) 1 1)
    (o := some (eraseZeros (L ++ [A, f + 1, 2] ++ R))) (wN.trans (by simp)) rfl rfl
  have mI := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, 2] ++ R))) []
    (squareN (L ++ [A]) 1 1 f ++ splitWord (L ++ [A, f + 1]) 1 1) hp₁.2 (wN.trans (by simp))
    rfl rfl
  have mF := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, 2] ++ R)))
    (mergeWord (L ++ [A + 1]) (f + 1) 1) (splitWord (L ++ [A]) 1 f ++
      splitWord (L ++ [A, f + 1]) 1 1)
    (pieceCell_interchange_mem (k := k) (n := n) L (.merge A 1) [] (.merge f 1) (1 :: R) hA
      (show f + 1 ≤ n by omega)).1 (wS.trans (by simp [Vertex.input])) rfl rfl
  have mC := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, 2] ++ R))) []
    (eRung L A f 1 ++ splitWord (L ++ [A, f + 1]) 1 1)
    (mergeCoassoc_mem (k := k) (n := n) (L ++ [A + 1]) f 1 1 R (by omega))
    (by
      rw [wordAct_append, wordAct_splitWord' (L ++ [A, f + 1]) 1 1 R (by simp)]
      simpa using eRung_act (n := n) L A f (1 :: 1 :: R) hA) rfl rfl
  have m3 := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, 2] ++ R)))
    (mergeRight (L ++ [A + 1]) f 1 1 ++ mergeWord L A 1) [] hp₃.1 (by simp [add_comm 1 f]) rfl rfl
  have m4 := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, 2] ++ R)))
    (mergeRight (L ++ [A + 1]) f 1 1) (splitWord (L ++ [A]) 1 f) hp₄.1
    (by
      rw [wordAct_splitWord' (L ++ [A]) 1 f (2 :: R) (by simp [add_comm 1 f])]
      simp) rfl rfl
  have eC := (mergeSlides_coassoc (k := k) (L := L) (R := R) hA hf).whisk []
    (splitWord (L ++ [A]) 1 f ++ splitWord (L ++ [A, f + 1]) 1 1)
    (o := some (eraseZeros (L ++ [A, f + 1, 2] ++ R))) wS rfl rfl
  have hX := mul_mem_cells
    (whisk_mem (o := some (eraseZeros (L ++ [A, 1, f, 1, 1] ++ R))) []
      (mergeWord (L ++ [A, 1, f]) 1 1) hp₂.1
      (by
        rw [wordAct_mergeWord' (L ++ [A, 1, f]) 1 1 R (by simp) (by omega)]
        simp) (X := mergeWord L A 1 ++ (mergeWord (L ++ [A, 1]) f 2 ++
          mergeWord (L ++ [A, 1, f]) 1 1))
      (Y := mergeWord (L ++ [A + 1]) f 2 ++ (mergeWord L A 1 ++
          mergeWord (L ++ [A, 1, f]) 1 1)) (by simp) (by simp))
    (whisk_mem (o := some (eraseZeros (L ++ [A, 1, f, 1, 1] ++ R)))
      (mergeWord (L ++ [A + 1]) f 2) [] hT (by simp) (X := mergeWord (L ++ [A + 1]) f 2 ++
        (mergeWord L A 1 ++ mergeWord (L ++ [A, 1, f]) 1 1)) (by simp) rfl)
  have ex := FoamEq.exchange hp₃.1 (by simpa [add_comm 1 f] using wS) hX
  have hC' := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, 2] ++ R))) (mergeWord L A 1)
    (splitWord (L ++ [A]) 1 f ++ splitWord (L ++ [A, f + 1]) 1 1)
    (mergeCoassoc_mem (k := k) (n := n) (L ++ [A, 1]) f 1 1 R (by omega)) (wS.trans (by simp))
    rfl rfl
  have mT := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, 2] ++ R)))
    (mergeWord L A 1 ++ mergeWord (L ++ [A, 1]) f 2 ++ mergeWord (L ++ [A, 1, f]) 1 1) []
    hp₃.1 (by simp [add_comm 1 f]) rfl rfl
  have mM := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, 2] ++ R))) []
    (mergeWord (L ++ [A, 1, f]) 1 1 ++ splitWord (L ++ [A, 1, f]) 1 1 ++
      splitWord (L ++ [A]) 1 f) hp₂.1
    (by
      rw [List.append_assoc, wordAct_append, w2,
        wordAct_mergeWord' (L ++ [A, 1, f]) 1 1 R (by simp) (by omega)]
      simp) rfl rfl
  have eD' := eD.whisk (mergeWord (L ++ [A + 1]) f 2) (splitWord (L ++ [A]) 1 f)
    (o := some (eraseZeros (L ++ [A, f + 1, 2] ++ R)))
    (by
      rw [wordAct_splitWord' (L ++ [A]) 1 f (2 :: R) (by simp [add_comm 1 f])]
      simp) rfl rfl
  simp only [downBase, downBaseNormal, mergePastDigon, squareN, mergeLeft, mergeRight, eRung,
    placed, map_mul, map_one, whisk_whisk, el, List.append_assoc, List.cons_append,
    List.nil_append, List.append_nil, Nat.reduceAdd, add_comm 1 f, mul_assoc]
    at e₁ mI mF mC m3 m4 eC ex hC' mT mM eD' ⊢
  have s₀ := e₁.symm.mul_right (mul_mem_cells mF (mul_mem_cells mC (mul_mem_cells m3 m4)))
  have s₁ := (FoamEq.mul_left mI eC).mul_right (mul_mem_cells m3 m4)
  have s₂ := (FoamEq.mul_left (mul_mem_cells mI hC') ex).mul_right m4
  have s₃ := FoamEq.mul_left (mul_mem_cells mI (mul_mem_cells hC' (mul_mem_cells mT mM))) eD'.symm
  simp only [mul_assoc, one_mul] at s₀ s₁ s₂ s₃
  exact s₀.trans (s₁.trans (s₂.trans s₃))

end FoamCat
