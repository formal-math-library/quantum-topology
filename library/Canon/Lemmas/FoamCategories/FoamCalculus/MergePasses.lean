/-
The reverse seam crossing of merges passes vertices.
-/
import Canon.Lemmas.FoamCategories.FoamCalculus.MergeAdjoint

/-!
# The reverse seam crossing of merges passes a vertex

* `FoamCat.mergeLeftSwapUp`, `FoamCat.mergeRightSwapUp`: the crossings of a vertex with two
  merges to its left.
* `FoamCat.mergeCoassoc_passes_right`: a reverse seam crossing of merges passes a vertex to
  its right.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

variable (L M : List ℕ) (a b c : ℕ) (w : Vertex) (R : List ℕ)

/-- The crossing of a vertex and two merges to its left, the left one first. -/
noncomputable def mergeLeftSwapUp (k : Type u) [CommRing k] : FoamCell k :=
  whisk k [] (mergeWord L a b) (swapUp k L (.merge (a + b) c) M w R) *
    whisk k (mergeWord L (a + b) c) [] (swapUp k L (.merge a b) (c :: M) w R)

/-- The crossing of a vertex and two merges to its left, the right one first. -/
noncomputable def mergeRightSwapUp (k : Type u) [CommRing k] : FoamCell k :=
  whisk k [] (mergeWord (L ++ [a]) b c) (swapUp k L (.merge a (b + c)) M w R) *
    whisk k (mergeWord L a (b + c)) [] (swapUp k (L ++ [a]) (.merge b c) M w R)

variable {w}

/-- The crossing with two merges, the left one first, is a foam. -/
theorem mergeLeftSwapUp_mem (h : a + b + c ≤ n) (hw : w.input.sum ≤ n) :
    mergeLeftSwapUp L M a b c w R k ∈ foamCells k n
      (some (eraseZeros (L ++ [a, b, c] ++ M ++ w.input ++ R)))
      (w.word (L ++ [a + b + c] ++ M) ++ mergeLeft L a b c)
      (mergeLeft L a b c ++ w.word (L ++ [a, b, c] ++ M)) := by
  refine mul_mem_cells (y := mergeWord L (a + b) c ++ w.word (L ++ [a + b, c] ++ M) ++
      mergeWord L a b)
    (whisk_mem _ _ (swapUp_mem L (.merge (a + b) c) M w R (by simp [Vertex.input]; omega) hw)
      ?_ (by simp [mergeLeft, Vertex.output]) (by simp [Vertex.input]))
    (whisk_mem _ _ (swapUp_mem L (.merge a b) (c :: M) w R (by simp [Vertex.input]; omega) hw)
      ?_ (by simp [Vertex.output]) (by simp [mergeLeft, Vertex.input]))
  · exact (wordAct_mergeWord' L a b (c :: (M ++ w.input ++ R)) (by simp) (by omega)).trans
      (by simp [Vertex.input])
  · simp [Vertex.input]

/-- The crossing with two merges, the right one first, is a foam. -/
theorem mergeRightSwapUp_mem (h : a + b + c ≤ n) (hw : w.input.sum ≤ n) :
    mergeRightSwapUp L M a b c w R k ∈ foamCells k n
      (some (eraseZeros (L ++ [a, b, c] ++ M ++ w.input ++ R)))
      (w.word (L ++ [a + b + c] ++ M) ++ mergeRight L a b c)
      (mergeRight L a b c ++ w.word (L ++ [a, b, c] ++ M)) := by
  refine mul_mem_cells (y := mergeWord L a (b + c) ++ w.word (L ++ [a, b + c] ++ M) ++
      mergeWord (L ++ [a]) b c)
    (whisk_mem _ _ (swapUp_mem L (.merge a (b + c)) M w R (by simp [Vertex.input]; omega) hw)
      ?_ (by simp [mergeRight, Vertex.output, add_assoc]) (by simp [Vertex.input]))
    (whisk_mem _ _ (swapUp_mem (L ++ [a]) (.merge b c) M w R (by simp [Vertex.input]; omega) hw)
      ?_ (by simp [Vertex.output]) (by simp [mergeRight, Vertex.input]))
  · exact (wordAct_mergeWord' (L ++ [a]) b c (M ++ w.input ++ R) (by simp) (by omega)).trans
      (by simp [Vertex.input])
  · simp [Vertex.input]

/-- A reverse seam crossing of merges passes a vertex to its right. -/
theorem mergeCoassoc_passes_right (h : a + b + c ≤ n) (hw : w.input.sum ≤ n) :
    FoamPasses k n (some (eraseZeros (L ++ [a, b, c] ++ M ++ w.input ++ R)))
      (w.word (L ++ [a + b + c] ++ M)) (w.word (L ++ [a, b, c] ++ M))
      (mergeLeft L a b c) (mergeRight L a b c)
      (mergeLeftSwapUp L M a b c w R k) (mergeRightSwapUp L M a b c w R k)
      (mergeCoassoc k L a b c (M ++ w.input ++ R))
      (mergeCoassoc k L a b c (M ++ w.output ++ R)) := by
  have hbc : b + c ≤ n := by omega
  have habc : a + (b + c) ≤ n := by omega
  have hab : a + b ≤ n := by omega
  -- the units
  have z₁ := zip_passes_right (k := k) (n := n) (L ++ [a]) M b c R (w := w) hbc hw
  have z₂ := zip_passes_right (k := k) (n := n) L M a (b + c) R (w := w) habc hw
  have mz₂ := crossSwapUp_mem (k := k) (n := n) L M a (b + c) R (w := w) habc hw
  have cs := swapUp_mem (k := k) (n := n) (L ++ [a]) (.split b c) M w R
    (by simpa [Vertex.input] using hbc) hw
  have cm := swapUp_mem (k := k) (n := n) (L ++ [a]) (.merge b c) M w R
    (by simpa [Vertex.input] using hbc) hw
  -- the counits
  have c₁ := cap_passes_right (k := k) (n := n) L (c :: M) a b R (w := w) hab hw
  have c₂ := cap_passes_right (k := k) (n := n) L M (a + b) c R (w := w) h hw
  have mc₁ := digonSwapUp_mem (k := k) (n := n) L (c :: M) a b R (w := w) hab hw
  have ct := swapUp_mem (k := k) (n := n) L (.merge (a + b) c) M w R
    (by simpa [Vertex.input] using h) hw
  have cu := swapUp_mem (k := k) (n := n) L (.split (a + b) c) M w R
    (by simpa [Vertex.input] using h) hw
  -- the middle
  have ν := coassoc_passes_right (k := k) (n := n) L M a b c R (w := w) h hw
  have mν₁ := splitRightSwapUp_mem (k := k) (n := n) L M a b c R (w := w) h hw
  have mν₂ := splitLeftSwapUp_mem (k := k) (n := n) L M a b c R (w := w) h hw
  have mL := mergeLeftSwapUp_mem (k := k) L M a b c R (w := w) h hw
  have mR := mergeRightSwapUp_mem (k := k) L M a b c R (w := w) h hw
  have pZ₁ : ∀ N, pieceCell k (L ++ [a]) (.zip b c) N ∈ foamCells k n
      (some (eraseZeros (L ++ a :: b :: c :: N))) []
      (splitWord (L ++ [a]) b c ++ mergeWord (L ++ [a]) b c) := fun N => by
    simpa using pieceCell_zip_mem (k := k) (n := n) (L ++ [a]) b c N hbc
  have pZ₂ : ∀ N, pieceCell k L (.zip a (b + c)) N ∈ foamCells k n
      (some (eraseZeros (L ++ a :: (b + c) :: N))) []
      (splitWord L a (b + c) ++ mergeWord L a (b + c)) := fun N => by
    simpa using pieceCell_zip_mem (k := k) (n := n) L a (b + c) N habc
  have pN : ∀ N, pieceCell k L (.coassoc a b c) N ∈ foamCells k n
      (some (eraseZeros (L ++ (a + b + c) :: N))) (splitRight L a b c) (splitLeft L a b c) :=
    fun N => by simpa using pieceCell_coassoc_mem (k := k) (n := n) L a b c N
  have pC₁ : ∀ N, pieceCell k L (.cap a b) N ∈ foamCells k n
      (some (eraseZeros (L ++ (a + b) :: N))) (mergeWord L a b ++ splitWord L a b) [] :=
    fun N => by simpa using pieceCell_cap_mem (k := k) (n := n) L a b N hab
  have pC₂ : ∀ N, pieceCell k L (.cap (a + b) c) N ∈ foamCells k n
      (some (eraseZeros (L ++ (a + b + c) :: N)))
      (mergeWord L (a + b) c ++ splitWord L (a + b) c) [] :=
    fun N => by simpa using pieceCell_cap_mem (k := k) (n := n) L (a + b) c N h
  have sbc : ∀ N, wordAct (webAct n) (mergeWord (L ++ [a]) b c)
      (some (eraseZeros (L ++ a :: b :: c :: N))) = some (eraseZeros (L ++ a :: (b + c) :: N)) :=
    fun N => by simpa using wordAct_mergeWord (n := n) (L ++ [a]) b c N hbc
  have sMR : ∀ N, wordAct (webAct n) (mergeRight L a b c)
      (some (eraseZeros (L ++ a :: b :: c :: N))) = some (eraseZeros (L ++ (a + b + c) :: N)) :=
    fun N => by simpa using wordAct_mergeRight (n := n) L a b c N h
  have sSc : ∀ N, wordAct (webAct n) (splitWord L (a + b) c)
      (some (eraseZeros (L ++ (a + b + c) :: N))) = some (eraseZeros (L ++ (a + b) :: c :: N)) :=
    fun N => by simpa using wordAct_splitWord (n := n) L (a + b) c N
  have sSL : ∀ N, wordAct (webAct n) (splitLeft L a b c)
      (some (eraseZeros (L ++ (a + b + c) :: N))) = some (eraseZeros (L ++ a :: b :: c :: N)) :=
    fun N => by simpa using wordAct_splitLeft (n := n) L a b c N
  have sw₁ : wordAct (webAct n) (w.word (L ++ a :: b :: c :: M))
      (some (eraseZeros (L ++ a :: b :: c :: (M ++ (w.input ++ R))))) =
      some (eraseZeros (L ++ a :: b :: c :: (M ++ (w.output ++ R)))) := by
    simpa using Vertex.wordAct_word (n := n) w (L ++ [a, b, c] ++ M) R hw
  have sw₂ : wordAct (webAct n) (w.word (L ++ a :: (b + c) :: M))
      (some (eraseZeros (L ++ a :: (b + c) :: (M ++ (w.input ++ R))))) =
      some (eraseZeros (L ++ a :: (b + c) :: (M ++ (w.output ++ R)))) := by
    simpa using Vertex.wordAct_word (n := n) w (L ++ [a, b + c] ++ M) R hw
  have sw₃ : wordAct (webAct n) (w.word (L ++ (a + b) :: c :: M))
      (some (eraseZeros (L ++ (a + b) :: c :: (M ++ (w.input ++ R))))) =
      some (eraseZeros (L ++ (a + b) :: c :: (M ++ (w.output ++ R)))) := by
    simpa using Vertex.wordAct_word (n := n) w (L ++ [a + b, c] ++ M) R hw
  have sw₄ : wordAct (webAct n) (w.word (L ++ (a + b + c) :: M))
      (some (eraseZeros (L ++ (a + b + c) :: (M ++ (w.input ++ R))))) =
      some (eraseZeros (L ++ (a + b + c) :: (M ++ (w.output ++ R)))) := by
    simpa using Vertex.wordAct_word (n := n) w (L ++ [a + b + c] ++ M) R hw
  have im : ∀ p q, (Vertex.merge p q).input = [p, q] := fun _ _ => rfl
  have om : ∀ p q, (Vertex.merge p q).output = [p + q] := fun _ _ => rfl
  have is : ∀ p q, (Vertex.split p q).input = [p + q] := fun _ _ => rfl
  have os : ∀ p q, (Vertex.split p q).output = [p, q] := fun _ _ => rfl
  have sD : ∀ N, wordAct (webAct n) (mergeWord L a b ++ splitWord L a b)
      (some (eraseZeros (L ++ (a + b) :: c :: N))) =
        some (eraseZeros (L ++ (a + b) :: c :: N)) := by
    intro N
    rw [wordAct_append, wordAct_splitWord' L a b (c :: N) (by simp)]
    simpa using wordAct_mergeWord (n := n) L a b (c :: N) hab
  simp only [im, om, is, os, Vertex.word_merge, Vertex.word_split, List.append_assoc,
    List.cons_append, List.nil_append] at z₁ z₂ mz₂ cs cm c₁ c₂ mc₁ ct cu ν mν₁ mν₂ mL mR ⊢
  have η₂ := FoamPasses.whisk (u := splitWord (L ++ [a]) b c) (v := mergeWord (L ++ [a]) b c)
    (u' := splitWord (L ++ [a]) b c) (v' := mergeWord (L ++ [a]) b c) (x' := [])
    (x := []) (y := splitWord L a (b + c) ++ mergeWord L a (b + c))
    (o := some (eraseZeros (L ++ a :: b :: c :: (M ++ (w.input ++ R)))))
    (o₁ := some (eraseZeros (L ++ a :: (b + c) :: (M ++ (w.input ++ R)))))
    (o₂ := some (eraseZeros (L ++ a :: (b + c) :: (M ++ (w.input ++ R)))))
    (W := w.word (L ++ a :: (b + c) :: M)) (W' := w.word (L ++ a :: (b + c) :: M))
    (sbc _) (wordAct_nil _) sw₂ (pZ₂ _) (pZ₂ _) (one_mem_cells_of_eq _ (by simp))
    (by simpa using mz₂) (by simpa using cs) (by simpa using cm) z₂
  simp only [crossSwapUp, map_mul, map_one, whisk_whisk, one_mul, List.nil_append,
    List.append_nil, List.append_assoc, mul_assoc] at z₁ η₂
  have η := z₁.mul (pZ₁ _) sw₁ (whisk_mem
    (X := splitWord (L ++ [a]) b c ++ mergeWord (L ++ [a]) b c)
    (Y := splitWord (L ++ [a]) b c ++ (splitWord L a (b + c) ++ (mergeWord L a (b + c) ++
      mergeWord (L ++ [a]) b c))) _ _ (pZ₂ _) (sbc _) (by simp) (by simp)) η₂
  have ε₁ := FoamPasses.whisk (u := mergeWord L (a + b) c) (v := splitWord L (a + b) c)
    (u' := mergeWord L (a + b) c) (v' := splitWord L (a + b) c) (x' := mergeWord L a b ++
      splitWord L a b) (x := mergeWord L a b ++ splitWord L a b) (y := []) (y' := [])
    (o := some (eraseZeros (L ++ (a + b + c) :: (M ++ (w.input ++ R)))))
    (o₁ := some (eraseZeros (L ++ (a + b) :: c :: (M ++ (w.input ++ R)))))
    (o₂ := some (eraseZeros (L ++ (a + b) :: c :: (M ++ (w.input ++ R)))))
    (W := w.word (L ++ (a + b) :: c :: M)) (W' := w.word (L ++ (a + b) :: c :: M))
    (W₂ := w.word (L ++ (a + b + c) :: M)) (W₀ := w.word (L ++ (a + b + c) :: M))
    (sSc _) (sD _) sw₃ (pC₁ _) (pC₁ _)
    (by simpa using mc₁) (one_mem_cells_of_eq _ (by simp)) (by simpa using ct) (by simpa using cu)
    c₁
  simp only [digonSwapUp, map_mul, map_one, whisk_whisk, one_mul, List.nil_append,
    List.append_nil, List.append_assoc, mul_assoc] at ε₁ c₂
  have ε := ε₁.mul (whisk_mem (X := mergeWord L (a + b) c ++ (mergeWord L a b ++
    (splitWord L a b ++ splitWord L (a + b) c))) (Y := mergeWord L (a + b) c ++
    splitWord L (a + b) c) _ _ (pC₁ _) (sSc _) (by simp) (by simp)) sw₄ (pC₂ _) c₂
  have sSR : ∀ N, wordAct (webAct n) (splitRight L a b c)
      (some (eraseZeros (L ++ (a + b + c) :: N))) = some (eraseZeros (L ++ a :: b :: c :: N)) :=
    fun N => by simpa using wordAct_splitRight (n := n) L a b c N
  have sML : ∀ N, wordAct (webAct n) (mergeLeft L a b c)
      (some (eraseZeros (L ++ a :: b :: c :: N))) = some (eraseZeros (L ++ (a + b + c) :: N)) :=
    fun N => by simpa using wordAct_mergeLeft (n := n) L a b c N h
  have sD' : ∀ N, wordAct (webAct n) (mergeLeft L a b c ++ splitLeft L a b c)
      (some (eraseZeros (L ++ (a + b + c) :: N))) = some (eraseZeros (L ++ (a + b + c) :: N)) :=
    fun N => by rw [wordAct_append, sSL, sML]
  have aR := fun N => isWebAdjoint_mergeRight (k := k) (n := n) L a b c N h
  have aL := fun N => isWebAdjoint_mergeLeft (k := k) (n := n) L a b c N h
  have uR : ∀ N, mergeRightUnit L a b c N k ∈ foamCells k n
      (some (eraseZeros (L ++ a :: b :: c :: N))) [] (splitRight L a b c ++ mergeRight L a b c) :=
    fun N => by simpa using (aR N).unit_mem
  have eL : ∀ N, mergeLeftCounit L a b c N k ∈ foamCells k n
      (some (eraseZeros (L ++ (a + b + c) :: N))) (mergeLeft L a b c ++ splitLeft L a b c) [] :=
    fun N => by simpa using (aL N).counit_mem
  have mXη : whisk k [] (mergeRight L a b c) (splitRightSwapUp L M a b c w R k) *
      whisk k (splitRight L a b c) [] (mergeRightSwapUp L M a b c w R k) ∈
      foamCells k n (some (eraseZeros (L ++ a :: b :: c :: (M ++ (w.input ++ R)))))
      (w.word (L ++ a :: b :: c :: M) ++ (splitRight L a b c ++ mergeRight L a b c))
      (splitRight L a b c ++ mergeRight L a b c ++ w.word (L ++ a :: b :: c :: M)) :=
    mul_mem_cells (y := splitRight L a b c ++ w.word (L ++ (a + b + c) :: M) ++ mergeRight L a b c)
      (whisk_mem _ _ mν₁ (sMR _) (by simp) (by simp))
      (whisk_mem _ _ mR rfl (by simp) (by simp))
  have mXε : whisk k [] (splitLeft L a b c) (mergeLeftSwapUp L M a b c w R k) *
      whisk k (mergeLeft L a b c) [] (splitLeftSwapUp L M a b c w R k) ∈
      foamCells k n (some (eraseZeros (L ++ (a + b + c) :: (M ++ (w.input ++ R)))))
      (w.word (L ++ (a + b + c) :: M) ++ (mergeLeft L a b c ++ splitLeft L a b c))
      (mergeLeft L a b c ++ splitLeft L a b c ++ w.word (L ++ (a + b + c) :: M)) :=
    mul_mem_cells (y := mergeLeft L a b c ++ w.word (L ++ a :: b :: c :: M) ++ splitLeft L a b c)
      (whisk_mem _ _ mL (sSL _) (by simp) (by simp))
      (whisk_mem _ _ mν₂ rfl (by simp) (by simp))
  have η' := FoamPasses.whisk (u := mergeLeft L a b c) (v := []) (u' := mergeLeft L a b c)
    (v' := []) (x := []) (x' := []) (y := splitRight L a b c ++ mergeRight L a b c)
    (y' := splitRight L a b c ++ mergeRight L a b c)
    (cx := 1) (cy := whisk k [] (mergeRight L a b c) (splitRightSwapUp L M a b c w R k) *
      whisk k (splitRight L a b c) [] (mergeRightSwapUp L M a b c w R k))
    (Z := mergeRightUnit L a b c (M ++ (w.input ++ R)) k)
    (Z' := mergeRightUnit L a b c (M ++ (w.output ++ R)) k)
    (o₁ := some (eraseZeros (L ++ a :: b :: c :: (M ++ (w.input ++ R)))))
    (o₂ := some (eraseZeros (L ++ a :: b :: c :: (M ++ (w.input ++ R)))))
    (W := w.word (L ++ a :: b :: c :: M)) (W' := w.word (L ++ a :: b :: c :: M))
    (W₂ := w.word (L ++ (a + b + c) :: M)) (cv := 1) (W₀ := w.word (L ++ a :: b :: c :: M))
    (wordAct_nil _) (wordAct_nil _) sw₁ (uR _) (uR _) (one_mem_cells_of_eq _ (by simp)) mXη mL
    (one_mem_cells_of_eq _ (by simp))
    (by simpa [FoamPasses, mergeRightUnit, splitRightSwapUp, mergeRightSwapUp, splitRight,
      mergeRight, map_mul, whisk_whisk, mul_assoc] using η)
  have ν' := FoamPasses.whisk (u := mergeLeft L a b c) (v := mergeRight L a b c)
    (u' := mergeLeft L a b c) (v' := mergeRight L a b c) (x' := splitRight L a b c)
    (y := splitLeft L a b c)
    (o := some (eraseZeros (L ++ a :: b :: c :: (M ++ (w.input ++ R)))))
    (o₁ := some (eraseZeros (L ++ (a + b + c) :: (M ++ (w.input ++ R)))))
    (o₂ := some (eraseZeros (L ++ a :: b :: c :: (M ++ (w.input ++ R)))))
    (sMR _) (sSR _) sw₄ (pN _) (pN _) mν₁ mν₂ mL mR ν
  have ε' := FoamPasses.whisk (u := []) (v := mergeRight L a b c)
    (u' := []) (v' := mergeRight L a b c) (x := mergeLeft L a b c ++ splitLeft L a b c)
    (x' := mergeLeft L a b c ++ splitLeft L a b c) (y := []) (y' := [])
    (cx := whisk k [] (splitLeft L a b c) (mergeLeftSwapUp L M a b c w R k) *
      whisk k (mergeLeft L a b c) [] (splitLeftSwapUp L M a b c w R k)) (cy := 1) (cu := 1)
    (Z := mergeLeftCounit L a b c (M ++ (w.input ++ R)) k)
    (Z' := mergeLeftCounit L a b c (M ++ (w.output ++ R)) k)
    (o := some (eraseZeros (L ++ a :: b :: c :: (M ++ (w.input ++ R)))))
    (o₁ := some (eraseZeros (L ++ (a + b + c) :: (M ++ (w.input ++ R)))))
    (o₂ := some (eraseZeros (L ++ (a + b + c) :: (M ++ (w.input ++ R)))))
    (W := w.word (L ++ (a + b + c) :: M)) (W' := w.word (L ++ (a + b + c) :: M))
    (W₂ := w.word (L ++ (a + b + c) :: M))
    (sMR _) (sD' _) sw₄ (eL _) (eL _) mXε (one_mem_cells_of_eq _ (by simp))
    (one_mem_cells_of_eq _ (by simp)) mR
    (by simpa [FoamPasses, mergeLeftCounit, splitLeftSwapUp, mergeLeftSwapUp, splitLeft,
      mergeLeft, map_mul, whisk_whisk, mul_assoc] using ε)
  simp only [map_mul, map_one, whisk_whisk, one_mul, mul_one, List.nil_append, List.append_nil,
    List.append_assoc, mul_assoc] at η' ν' ε'
  have mη : ∀ N, whisk k (mergeLeft L a b c) [] (mergeRightUnit L a b c N k) ∈ foamCells k n
      (some (eraseZeros (L ++ a :: b :: c :: N))) (mergeLeft L a b c)
      (mergeLeft L a b c ++ (splitRight L a b c ++ mergeRight L a b c)) :=
    fun N => whisk_mem _ _ (uR N) rfl (by simp) (by simp)
  have mν : ∀ N, whisk k (mergeLeft L a b c) (mergeRight L a b c)
      (pieceCell k L (.coassoc a b c) N) ∈ foamCells k n
      (some (eraseZeros (L ++ a :: b :: c :: N)))
      (mergeLeft L a b c ++ (splitRight L a b c ++ mergeRight L a b c))
      (mergeLeft L a b c ++ (splitLeft L a b c ++ mergeRight L a b c)) :=
    fun N => whisk_mem _ _ (pN N) (sMR N) (by simp) (by simp)
  have mε : ∀ N, whisk k [] (mergeRight L a b c) (mergeLeftCounit L a b c N k) ∈ foamCells k n
      (some (eraseZeros (L ++ a :: b :: c :: N)))
      (mergeLeft L a b c ++ (splitLeft L a b c ++ mergeRight L a b c)) (mergeRight L a b c) :=
    fun N => whisk_mem _ _ (eL N) (sMR N) (by simp) (by simp)
  have P := (η'.mul (mη _) sw₁ (mν _) ν').mul (mul_mem_cells (mη _) (mν _)) sw₁ (mε _) ε'
  have hu := fun N => mergeCoassoc_eq_foamUnmate (k := k) (n := n) L a b c N h
  have e₁ := ((hu (M ++ (w.input ++ R))).whisk (o := some (eraseZeros (L ++ a :: b :: c ::
      (M ++ (w.input ++ R))))) (w.word (L ++ (a + b + c) :: M)) [] (by simp)
    (X := w.word (L ++ (a + b + c) :: M) ++ mergeLeft L a b c)
    (Y := w.word (L ++ (a + b + c) :: M) ++ mergeRight L a b c) (by simp) (by simp)).mul_right mR
  have e₂ := FoamEq.mul_left mL ((hu (M ++ (w.output ++ R))).whisk
    (o := some (eraseZeros (L ++ a :: b :: c :: (M ++ (w.input ++ R))))) [] (w.word (L ++ a :: b ::
      c :: M)) (sw₁.trans (by simp)) (X := mergeLeft L a b c ++ w.word (L ++ a :: b :: c :: M))
    (Y := mergeRight L a b c ++ w.word (L ++ a :: b :: c :: M)) (by simp) (by simp))
  simp only [FoamPasses, foamUnmate, map_mul, whisk_whisk, whisk_nil, List.nil_append,
    List.append_nil, mul_assoc] at P e₁ e₂ ⊢
  exact e₁.trans (P.trans e₂.symm)

end FoamCat
