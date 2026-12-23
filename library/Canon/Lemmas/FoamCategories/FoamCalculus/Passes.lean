/-
Foams pass distant vertices.
-/
import Canon.Lemmas.FoamCategories.FoamCalculus.Interchange
import Canon.Lemmas.FoamCategories.FoamCalculus.Dots

/-!
# Foams pass distant vertices

A foam `Z` from `x` to `y` under a web `W` passes it when carrying it below, by the crossings
`cx` and `cy` of `W` with `x` and `y`, gives a foam `Z'` above.

* `FoamCat.FoamPasses`, `FoamCat.FoamPasses.mul`, `FoamCat.FoamPasses.whisk`: the notion and
  its closure under the two compositions.
* `FoamCat.cap_passes_right`, `FoamCat.zip_passes_right`, `FoamCat.coassoc_passes_right`,
  `FoamCat.cap_passes_left`, `FoamCat.coassoc_passes_left`: single pieces pass a vertex.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable (k : Type u) [CommRing k] (n : ℕ)

/-- The foam `Z` below `W` passes it and becomes `Z'` above `W₀`. -/
def FoamPasses (o : Option (List ℕ)) (W W₀ x y' : List WebStep) (cx cy Z Z' : FoamCell k) :
    Prop :=
  FoamEq k n o (W ++ x) (y' ++ W₀) (whisk k W [] Z * cy) (cx * whisk k [] W₀ Z')

variable {k n} {o o₀ o₁ o₂ : Option (List ℕ)} {W W' W₀ W₂ x x' y y' z z' : List WebStep}
  {cx cy cz cu cv Z Z' T T' : FoamCell k}

/-- Foams that pass compose. -/
theorem FoamPasses.mul (hZ : Z ∈ foamCells k n o x y) (ho : wordAct (webAct n) W₀ o = o₀)
    (hT' : T' ∈ foamCells k n o₀ y' z') (h : FoamPasses k n o W W₀ x y' cx cy Z Z')
    (h' : FoamPasses k n o W W₀ y z' cy cz T T') :
    FoamPasses k n o W W₀ x z' cx cz (Z * T) (Z' * T') := by
  have s₁ := FoamEq.mul_left (whisk_mem (X := W ++ x) (Y := W ++ y) W [] hZ rfl (by simp)
    (by simp)) h'
  have s₂ := FoamEq.mul_right h (whisk_mem (X := y' ++ W₀) (Y := z' ++ W₀) [] W₀ hT' ho
    (by simp) (by simp))
  simp only [FoamPasses, map_mul, mul_assoc] at s₁ s₂ ⊢
  exact s₁.trans s₂

/-- A foam that passes still does so between words. -/
theorem FoamPasses.whisk {u v u' v' : List WebStep} (hv : wordAct (webAct n) v o = o₁)
    (hx : wordAct (webAct n) x o₁ = o₂) (hW : wordAct (webAct n) W' o₁ = o₀)
    (hZ : Z ∈ foamCells k n o₁ x y) (hZ' : Z' ∈ foamCells k n o₀ x' y')
    (hcx : cx ∈ foamCells k n o₁ (W ++ x) (x' ++ W'))
    (hcy : cy ∈ foamCells k n o₁ (W ++ y) (y' ++ W'))
    (hcu : cu ∈ foamCells k n o₂ (W₂ ++ u) (u' ++ W))
    (hcv : cv ∈ foamCells k n o (W' ++ v) (v' ++ W₀))
    (h : FoamPasses k n o₁ W W' x y' cx cy Z Z') :
    FoamPasses k n o W₂ W₀ (u ++ x ++ v) (u' ++ y' ++ v')
      (PresentedBicategory.whisk k [] (x ++ v) cu *
        (PresentedBicategory.whisk k u' v cx * PresentedBicategory.whisk k (u' ++ x') [] cv))
      (PresentedBicategory.whisk k [] (y ++ v) cu *
        (PresentedBicategory.whisk k u' v cy * PresentedBicategory.whisk k (u' ++ y') [] cv))
      (PresentedBicategory.whisk k u v Z) (PresentedBicategory.whisk k u' v' Z') := by
  subst hv hW
  have mZ : PresentedBicategory.whisk k [] v Z ∈ foamCells k n o (x ++ v) (y ++ v) :=
    whisk_mem _ _ hZ rfl (by simp) (by simp)
  have hoxv : wordAct (webAct n) (x ++ v) o = o₂ := by rw [wordAct_append, hx]
  have hoW : wordAct (webAct n) (W' ++ v) o = wordAct (webAct n) W' (wordAct (webAct n) v o) :=
    wordAct_append _ _ _
  have e₁ : FoamEq k n o (W₂ ++ u ++ (x ++ v)) (u' ++ W ++ (y ++ v))
      (PresentedBicategory.whisk k [] (x ++ v) cu *
        PresentedBicategory.whisk k (u' ++ W) [] (PresentedBicategory.whisk k [] v Z))
      (PresentedBicategory.whisk k (W₂ ++ u) [] (PresentedBicategory.whisk k [] v Z) *
        PresentedBicategory.whisk k [] (y ++ v) cu) :=
    FoamEq.exchange mZ hoxv hcu
  have e₂ := h.whisk (o := o) u' v rfl (X := u' ++ (W ++ x) ++ v) (Y := u' ++ (y' ++ W') ++ v)
    rfl rfl
  have e₃ := (FoamEq.exchange hcv hoW hZ').whisk u' [] rfl
    (X := u' ++ (x' ++ (W' ++ v))) (Y := u' ++ (y' ++ (v' ++ W₀))) (by simp) (by simp)
  have mcu : PresentedBicategory.whisk k [] (x ++ v) cu ∈
      foamCells k n o (W₂ ++ u ++ (x ++ v)) (u' ++ (W ++ x) ++ v) :=
    whisk_mem _ _ hcu hoxv (by simp) (by simp)
  have mcy : PresentedBicategory.whisk k u' v cy *
      PresentedBicategory.whisk k (u' ++ y') [] cv ∈
        foamCells k n o (u' ++ W ++ (y ++ v)) (u' ++ (y' ++ (v' ++ W₀))) :=
    mul_mem_cells (y := u' ++ y' ++ (W' ++ v))
      (whisk_mem _ _ hcy rfl (by simp) (by simp)) (whisk_mem _ _ hcv rfl (by simp) (by simp))
  have mcv : PresentedBicategory.whisk k (u' ++ y') [] cv ∈
      foamCells k n o (u' ++ (y' ++ W') ++ v) (u' ++ (y' ++ (v' ++ W₀))) :=
    whisk_mem _ _ hcv rfl (by simp) (by simp)
  have mcx : PresentedBicategory.whisk k u' v cx ∈
      foamCells k n o (u' ++ (W ++ x) ++ v) (u' ++ (x' ++ (W' ++ v))) :=
    whisk_mem _ _ hcx rfl (by simp) (by simp)
  have s₁ := e₁.symm.mul_right mcy
  have s₂ := FoamEq.mul_left mcu (e₂.mul_right mcv)
  have s₃ := FoamEq.mul_left mcu (FoamEq.mul_left mcx e₃)
  simp only [FoamPasses, map_mul, whisk_whisk, List.append_nil, List.nil_append,
    List.append_assoc, mul_assoc] at s₁ s₂ s₃ ⊢
  exact s₁.trans (s₂.trans s₃)

section Pieces

variable (L : List ℕ) (M : List ℕ) (a b c : ℕ) (w : Vertex) (R : List ℕ)

/-- The crossing of a vertex and the bottom of a cap to its left. -/
noncomputable def digonSwapUp (k : Type u) [CommRing k] : FoamCell k :=
  whisk k [] (splitWord L a b) (swapUp k L (.merge a b) M w R) *
    whisk k (mergeWord L a b) [] (swapUp k L (.split a b) M w R)

/-- The crossing of a vertex and the top of a zip to its left. -/
noncomputable def crossSwapUp (k : Type u) [CommRing k] : FoamCell k :=
  whisk k [] (mergeWord L a b) (swapUp k L (.split a b) M w R) *
    whisk k (splitWord L a b) [] (swapUp k L (.merge a b) M w R)

/-- The crossing of a vertex and the bottom of a cap to its right. -/
noncomputable def digonSwapDown (k : Type u) [CommRing k] : FoamCell k :=
  whisk k [] (splitWord (L ++ w.input ++ M) a b) (swapDown k L w M (.merge a b) R) *
    whisk k (mergeWord (L ++ w.output ++ M) a b) [] (swapDown k L w M (.split a b) R)

/-- The crossing of a vertex and two splits to its left, the right one last. -/
noncomputable def splitRightSwapUp (k : Type u) [CommRing k] : FoamCell k :=
  whisk k [] (splitWord L a (b + c)) (swapUp k (L ++ [a]) (.split b c) M w R) *
    whisk k (splitWord (L ++ [a]) b c) [] (swapUp k L (.split a (b + c)) M w R)

/-- The crossing of a vertex and two splits to its left, the left one last. -/
noncomputable def splitLeftSwapUp (k : Type u) [CommRing k] : FoamCell k :=
  whisk k [] (splitWord L (a + b) c) (swapUp k L (.split a b) (c :: M) w R) *
    whisk k (splitWord L a b) [] (swapUp k L (.split (a + b) c) M w R)

/-- The crossing of a vertex and two splits to its right, the right one last. -/
noncomputable def splitRightSwapDown (k : Type u) [CommRing k] : FoamCell k :=
  whisk k [] (splitWord (L ++ w.input ++ M) a (b + c)) (swapDown k L w (M ++ [a]) (.split b c) R) *
    whisk k (splitWord (L ++ w.output ++ M ++ [a]) b c) []
      (swapDown k L w M (.split a (b + c)) R)

/-- The crossing of a vertex and two splits to its right, the left one last. -/
noncomputable def splitLeftSwapDown (k : Type u) [CommRing k] : FoamCell k :=
  whisk k [] (splitWord (L ++ w.input ++ M) (a + b) c) (swapDown k L w M (.split a b) (c :: R)) *
    whisk k (splitWord (L ++ w.output ++ M) a b) [] (swapDown k L w M (.split (a + b) c) R)

variable {w}

/-- The crossing with the bottom of a cap on the left is a foam. -/
theorem digonSwapUp_mem (hab : a + b ≤ n) (hw : w.input.sum ≤ n) :
    digonSwapUp L M a b w R k ∈ foamCells k n
      (some (eraseZeros (L ++ [a + b] ++ M ++ w.input ++ R)))
      (w.word (L ++ [a + b] ++ M) ++ (mergeWord L a b ++ splitWord L a b))
      (mergeWord L a b ++ splitWord L a b ++ w.word (L ++ [a + b] ++ M)) := by
  refine mul_mem_cells (y := mergeWord L a b ++ w.word (L ++ [a, b] ++ M) ++ splitWord L a b)
    (whisk_mem _ _ (swapUp_mem L (.merge a b) M w R (by simpa [Vertex.input] using hab) hw) ?_
      (by simp [Vertex.output]) (by simp [Vertex.input]))
    (whisk_mem _ _ (swapUp_mem L (.split a b) M w R (by simpa [Vertex.input] using hab) hw) ?_
      (by simp [Vertex.output]) (by simp [Vertex.input]))
  · exact (wordAct_splitWord' L a b (M ++ w.input ++ R) (by simp)).trans (by simp [Vertex.input])
  · simp [Vertex.input]

/-- The crossing with the top of a zip is a foam. -/
theorem crossSwapUp_mem (hab : a + b ≤ n) (hw : w.input.sum ≤ n) :
    crossSwapUp L M a b w R k ∈ foamCells k n
      (some (eraseZeros (L ++ [a, b] ++ M ++ w.input ++ R)))
      (w.word (L ++ [a, b] ++ M) ++ (splitWord L a b ++ mergeWord L a b))
      (splitWord L a b ++ mergeWord L a b ++ w.word (L ++ [a, b] ++ M)) := by
  refine mul_mem_cells (y := splitWord L a b ++ w.word (L ++ [a + b] ++ M) ++ mergeWord L a b)
    (whisk_mem _ _ (swapUp_mem L (.split a b) M w R (by simpa [Vertex.input] using hab) hw) ?_
      (by simp [Vertex.output]) (by simp [Vertex.input]))
    (whisk_mem _ _ (swapUp_mem L (.merge a b) M w R (by simpa [Vertex.input] using hab) hw) ?_
      (by simp [Vertex.output]) (by simp [Vertex.input]))
  · exact (wordAct_mergeWord' L a b (M ++ w.input ++ R) (by simp) hab).trans
      (by simp [Vertex.input])
  · simp [Vertex.input]

/-- The crossing with the bottom of a cap on the right is a foam. -/
theorem digonSwapDown_mem (hab : a + b ≤ n) (hw : w.input.sum ≤ n) :
    digonSwapDown L M a b w R k ∈ foamCells k n
      (some (eraseZeros (L ++ w.input ++ M ++ [a + b] ++ R)))
      (w.word L ++ (mergeWord (L ++ w.input ++ M) a b ++ splitWord (L ++ w.input ++ M) a b))
      (mergeWord (L ++ w.output ++ M) a b ++ splitWord (L ++ w.output ++ M) a b ++ w.word L) := by
  refine mul_mem_cells
    (y := mergeWord (L ++ w.output ++ M) a b ++ w.word L ++ splitWord (L ++ w.input ++ M) a b)
    (whisk_mem _ _ (swapDown_mem L w M (.merge a b) R hw (by simpa [Vertex.input] using hab)) ?_
      (by simp) (by simp))
    (whisk_mem _ _ (swapDown_mem L w M (.split a b) R hw (by simpa [Vertex.input] using hab)) ?_
      (by simp) (by simp))
  · exact (wordAct_splitWord' (L ++ w.input ++ M) a b R rfl).trans (by simp [Vertex.input])
  · simp [Vertex.input]

/-- The crossing with two splits, the right one last, is a foam. -/
theorem splitRightSwapUp_mem (h : a + b + c ≤ n) (hw : w.input.sum ≤ n) :
    splitRightSwapUp L M a b c w R k ∈ foamCells k n
      (some (eraseZeros (L ++ [a + b + c] ++ M ++ w.input ++ R)))
      (w.word (L ++ [a, b, c] ++ M) ++ splitRight L a b c)
      (splitRight L a b c ++ w.word (L ++ [a + b + c] ++ M)) := by
  refine mul_mem_cells (y := splitWord (L ++ [a]) b c ++ w.word (L ++ [a, b + c] ++ M) ++
      splitWord L a (b + c))
    (whisk_mem _ _ (swapUp_mem (L ++ [a]) (.split b c) M w R (by simp [Vertex.input]; omega) hw)
      ?_ (by simp [splitRight, Vertex.output]) (by simp [Vertex.input]))
    (whisk_mem _ _ (swapUp_mem L (.split a (b + c)) M w R (by simp [Vertex.input]; omega) hw)
      ?_ (by simp [Vertex.output]) (by simp [splitRight, Vertex.input, add_assoc]))
  · exact (wordAct_splitWord' L a (b + c) (M ++ w.input ++ R) (by simp [add_assoc])).trans
      (by simp [Vertex.input])
  · simp [Vertex.input, add_assoc]

/-- The crossing with two splits, the left one last, is a foam. -/
theorem splitLeftSwapUp_mem (h : a + b + c ≤ n) (hw : w.input.sum ≤ n) :
    splitLeftSwapUp L M a b c w R k ∈ foamCells k n
      (some (eraseZeros (L ++ [a + b + c] ++ M ++ w.input ++ R)))
      (w.word (L ++ [a, b, c] ++ M) ++ splitLeft L a b c)
      (splitLeft L a b c ++ w.word (L ++ [a + b + c] ++ M)) := by
  refine mul_mem_cells (y := splitWord L a b ++ w.word (L ++ [a + b, c] ++ M) ++
      splitWord L (a + b) c)
    (whisk_mem _ _ (swapUp_mem L (.split a b) (c :: M) w R (by simp [Vertex.input]; omega) hw)
      ?_ (by simp [splitLeft, Vertex.output]) (by simp [Vertex.input]))
    (whisk_mem _ _ (swapUp_mem L (.split (a + b) c) M w R (by simp [Vertex.input]; omega) hw)
      ?_ (by simp [Vertex.output]) (by simp [splitLeft, Vertex.input]))
  · exact (wordAct_splitWord' L (a + b) c (M ++ w.input ++ R) (by simp)).trans
      (by simp [Vertex.input])
  · simp [Vertex.input]

/-- The crossing with two splits on the right, the right one last, is a foam. -/
theorem splitRightSwapDown_mem (h : a + b + c ≤ n) (hw : w.input.sum ≤ n) :
    splitRightSwapDown L M a b c w R k ∈ foamCells k n
      (some (eraseZeros (L ++ w.input ++ M ++ [a + b + c] ++ R)))
      (w.word L ++ splitRight (L ++ w.input ++ M) a b c)
      (splitRight (L ++ w.output ++ M) a b c ++ w.word L) := by
  refine mul_mem_cells (y := splitWord (L ++ w.output ++ M ++ [a]) b c ++ w.word L ++
      splitWord (L ++ w.input ++ M) a (b + c))
    (whisk_mem _ _ (swapDown_mem L w (M ++ [a]) (.split b c) R hw (by simp [Vertex.input]; omega))
      ?_ (by simp [splitRight]) (by simp))
    (whisk_mem _ _ (swapDown_mem L w M (.split a (b + c)) R hw (by simp [Vertex.input]; omega))
      ?_ (by simp) (by simp [splitRight]))
  · exact (wordAct_splitWord' (L ++ w.input ++ M) a (b + c) R (by simp [add_assoc])).trans
      (by simp [Vertex.input])
  · simp [Vertex.input, add_assoc]

/-- The crossing with two splits on the right, the left one last, is a foam. -/
theorem splitLeftSwapDown_mem (h : a + b + c ≤ n) (hw : w.input.sum ≤ n) :
    splitLeftSwapDown L M a b c w R k ∈ foamCells k n
      (some (eraseZeros (L ++ w.input ++ M ++ [a + b + c] ++ R)))
      (w.word L ++ splitLeft (L ++ w.input ++ M) a b c)
      (splitLeft (L ++ w.output ++ M) a b c ++ w.word L) := by
  refine mul_mem_cells (y := splitWord (L ++ w.output ++ M) a b ++ w.word L ++
      splitWord (L ++ w.input ++ M) (a + b) c)
    (whisk_mem _ _ (swapDown_mem L w M (.split a b) (c :: R) hw (by simp [Vertex.input]; omega))
      ?_ (by simp [splitLeft]) (by simp))
    (whisk_mem _ _ (swapDown_mem L w M (.split (a + b) c) R hw (by simp [Vertex.input]; omega))
      ?_ (by simp) (by simp [splitLeft]))
  · exact (wordAct_splitWord' (L ++ w.input ++ M) (a + b) c R (by simp)).trans
      (by simp [Vertex.input])
  · simp [Vertex.input]

/-- A cap passes a vertex to its right. -/
theorem cap_passes_right (hab : a + b ≤ n) (hw : w.input.sum ≤ n) :
    FoamPasses k n (some (eraseZeros (L ++ [a + b] ++ M ++ w.input ++ R)))
      (w.word (L ++ [a + b] ++ M)) (w.word (L ++ [a + b] ++ M))
      (mergeWord L a b ++ splitWord L a b) []
      (digonSwapUp L M a b w R k) 1 (pieceCell k L (.cap a b) (M ++ w.input ++ R))
      (pieceCell k L (.cap a b) (M ++ w.output ++ R)) := by
  by_cases hπ : a = 0 ∨ b = 0
  · have h1 : ∀ N, pieceCell k L (.cap a b) N = 1 := fun N =>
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
  refine FoamEq.of_rel_sub ?_ (mul_mem_cells (y := w.word (L ++ [a + b] ++ M))
    (whisk_mem _ _ (pieceCell_cap_mem L a b _ hab) (by simp) (by simp) (by simp))
    (one_mem_cells _ _))
    (mul_mem_cells (digonSwapUp_mem L M a b R hab hw) (whisk_mem _ _
      (pieceCell_cap_mem L a b (M ++ w.output ++ R) hab) ?_ (by simp) (by simp)))
  · simp only [foamRel, Set.mem_union]
    refine .inl (.inl (.inl (.inl (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨eraseZeros L, .cap a b, eraseZeros M, w, eraseZeros R, ?_, ?_, ?_, ?_⟩)))))))))
    all_goals
      cases w <;> rename_i p q <;>
        obtain ⟨hp, hq⟩ : p ≠ 0 ∧ q ≠ 0 := by simp [Vertex.labels] at hw₀; omega
    all_goals
      simp [digonSwapUp, swapUp, slideRightVertex, pieceCell, FoamPiece.labels, Vertex.labels,
        stateAfter, WebStep.vertex, FoamPiece.top, FoamPiece.bottom, FoamPiece.source, Vertex.step,
        Vertex.input, Vertex.output, mergeWord, splitWord, eraseZeros_cons, WebStep.shift,
        WebStep.pos, webAct, WebStep.apply, WebStep.mergeLabels, WebStep.splitLabels, whisk_ι,
        Nat.add_comm, Nat.add_left_comm, hp, hq, Ne.symm hp, Ne.symm hq, ha, hb, Ne.symm ha,
        Ne.symm hb, Nat.pos_of_ne_zero ha, Nat.pos_of_ne_zero hb, hab]
  · simpa [List.append_assoc] using Vertex.wordAct_word (n := n) w (L ++ [a + b] ++ M) R hw

/-- A zip passes a vertex to its right. -/
theorem zip_passes_right (hab : a + b ≤ n) (hw : w.input.sum ≤ n) :
    FoamPasses k n (some (eraseZeros (L ++ [a, b] ++ M ++ w.input ++ R)))
      (w.word (L ++ [a, b] ++ M)) (w.word (L ++ [a, b] ++ M))
      [] (splitWord L a b ++ mergeWord L a b)
      1 (crossSwapUp L M a b w R k) (pieceCell k L (.zip a b) (M ++ w.input ++ R))
      (pieceCell k L (.zip a b) (M ++ w.output ++ R)) := by
  by_cases hπ : a = 0 ∨ b = 0
  · have h1 : ∀ N, pieceCell k L (.zip a b) N = 1 := fun N =>
      pieceCell_eq_one L N (by simpa [FoamPiece.labels, eq_comm] using hπ)
    rw [h1, h1, crossSwapUp, (swap_eq_one L (.merge a b) M w R (by
      simp [Vertex.labels]; omega)).2, (swap_eq_one L (.split a b) M w R (by
      simp [Vertex.labels]; omega)).2]
    simp [FoamPasses, FoamEq.refl]
  by_cases hw₀ : 0 ∈ w.labels
  · obtain ⟨e, he⟩ := w.word_of_zero hw₀ (L ++ [a, b] ++ M)
    rw [crossSwapUp, (swap_eq_one L (.merge a b) M w R (by simp [hw₀])).2,
      (swap_eq_one L (.split a b) M w R (by simp [hw₀])).2, e]
    simp only [FoamPasses, map_one, mul_one, one_mul, whisk_nil]
    exact FoamEq.of_eq (pieceCell_congr _ rfl (by simp [he]))
  obtain ⟨ha, hb⟩ := not_or.1 hπ
  refine FoamEq.of_rel_sub ?_ (mul_mem_cells (whisk_mem _ _ (pieceCell_zip_mem L a b _ hab)
      (by simp) (by simp) (by simp)) (crossSwapUp_mem L M a b R hab hw))
    (mul_mem_cells (one_mem_cells _ _) (whisk_mem _ _
      (pieceCell_zip_mem L a b (M ++ w.output ++ R) hab) ?_ (by simp) (by simp)))
  · simp only [foamRel, Set.mem_union]
    refine .inl (.inl (.inl (.inl (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨eraseZeros L, .zip a b, eraseZeros M, w, eraseZeros R, ?_, ?_, ?_, ?_⟩)))))))))
    all_goals
      cases w <;> rename_i p q <;>
        obtain ⟨hp, hq⟩ : p ≠ 0 ∧ q ≠ 0 := by simp [Vertex.labels] at hw₀; omega
    all_goals
      simp [crossSwapUp, swapUp, slideRightVertex, pieceCell, FoamPiece.labels, Vertex.labels,
        stateAfter, WebStep.vertex, FoamPiece.top, FoamPiece.bottom, FoamPiece.source, Vertex.step,
        Vertex.input, Vertex.output, mergeWord, splitWord, eraseZeros_cons, WebStep.shift,
        WebStep.pos, webAct, WebStep.apply, WebStep.mergeLabels, whisk_ι, Nat.add_comm,
        Nat.add_left_comm, hp, hq, Ne.symm hp, Ne.symm hq, ha, hb, Ne.symm ha, Ne.symm hb,
        Nat.pos_of_ne_zero ha, Nat.pos_of_ne_zero hb, hab]
  · simpa [List.append_assoc] using Vertex.wordAct_word (n := n) w (L ++ [a, b] ++ M) R hw

/-- A seam crossing of splits passes a vertex to its right. -/
theorem coassoc_passes_right (h : a + b + c ≤ n) (hw : w.input.sum ≤ n) :
    FoamPasses k n (some (eraseZeros (L ++ [a + b + c] ++ M ++ w.input ++ R)))
      (w.word (L ++ [a, b, c] ++ M)) (w.word (L ++ [a + b + c] ++ M))
      (splitRight L a b c) (splitLeft L a b c)
      (splitRightSwapUp L M a b c w R k) (splitLeftSwapUp L M a b c w R k)
      (pieceCell k L (.coassoc a b c) (M ++ w.input ++ R))
      (pieceCell k L (.coassoc a b c) (M ++ w.output ++ R)) := by
  by_cases hπ : a = 0 ∨ b = 0 ∨ c = 0
  · have h1 : ∀ N, pieceCell k L (.coassoc a b c) N = 1 := fun N =>
      pieceCell_eq_one L N (by simpa [FoamPiece.labels, eq_comm] using hπ)
    rw [h1, h1]
    simp only [FoamPasses, map_one, one_mul, mul_one]
    refine FoamEq.of_eq ?_
    rcases hπ with rfl | rfl | rfl <;>
      simp [splitRightSwapUp, splitLeftSwapUp, swapUp, pieceCell, FoamPiece.labels, Vertex.labels,
        splitWord, eraseZeros]
  by_cases hw₀ : 0 ∈ w.labels
  · obtain ⟨e, he⟩ := w.word_of_zero hw₀ (L ++ [a, b, c] ++ M)
    rw [splitRightSwapUp, splitLeftSwapUp, e, (w.word_of_zero hw₀ (L ++ [a + b + c] ++ M)).1]
    simp only [(swap_eq_one _ _ _ w R (by simp [hw₀])).2, FoamPasses, map_one, mul_one, one_mul,
      whisk_nil]
    exact FoamEq.of_eq (pieceCell_congr _ rfl (by simp [he]))
  obtain ⟨ha, hb, hc⟩ : a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 := by omega
  refine FoamEq.of_rel_sub ?_ (mul_mem_cells (whisk_mem _ _ (pieceCell_coassoc_mem L a b c _)
      (by simp) (by simp) (by simp)) (splitLeftSwapUp_mem L M a b c R h hw))
    (mul_mem_cells (splitRightSwapUp_mem L M a b c R h hw) (whisk_mem _ _
      (pieceCell_coassoc_mem L a b c (M ++ w.output ++ R)) ?_ (by simp) (by simp)))
  · simp only [foamRel, Set.mem_union]
    refine .inl (.inl (.inl (.inl (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨eraseZeros L, .coassoc a b c, eraseZeros M, w, eraseZeros R, ?_, ?_, ?_, ?_⟩)))))))))
    all_goals
      cases w <;> rename_i p q <;>
        obtain ⟨hp, hq⟩ : p ≠ 0 ∧ q ≠ 0 := by simp [Vertex.labels] at hw₀; omega
    all_goals
      simp [splitRightSwapUp, splitLeftSwapUp, swapUp, slideRightVertex, pieceCell,
        FoamPiece.labels, Vertex.labels, stateAfter, WebStep.vertex, FoamPiece.top,
        FoamPiece.bottom, FoamPiece.source, Vertex.step, Vertex.input, Vertex.output, mergeWord,
        splitWord, splitLeft, splitRight, eraseZeros_cons, WebStep.shift, WebStep.pos, webAct,
        WebStep.apply, WebStep.splitLabels, whisk_ι, Nat.add_comm, Nat.add_left_comm, hp, hq,
        Ne.symm hp, Ne.symm hq, ha, hb, hc, Ne.symm ha, Ne.symm hb, Ne.symm hc,
        Nat.pos_of_ne_zero ha, Nat.pos_of_ne_zero hb, Nat.pos_of_ne_zero hc,
        show 0 ≠ a + b by omega, show 0 ≠ b + c by omega, Nat.add_sub_add_left]
  · simpa [List.append_assoc] using
      Vertex.wordAct_word (n := n) w (L ++ [a + b + c] ++ M) R hw

/-- A cap passes a vertex to its left. -/
theorem cap_passes_left (hab : a + b ≤ n) (hw : w.input.sum ≤ n) :
    FoamPasses k n (some (eraseZeros (L ++ w.input ++ M ++ [a + b] ++ R)))
      (w.word L) (w.word L)
      (mergeWord (L ++ w.input ++ M) a b ++ splitWord (L ++ w.input ++ M) a b) []
      (digonSwapDown L M a b w R k) 1 (pieceCell k (L ++ w.input ++ M) (.cap a b) R)
      (pieceCell k (L ++ w.output ++ M) (.cap a b) R) := by
  by_cases hπ : a = 0 ∨ b = 0
  · have h1 : ∀ N, pieceCell k N (.cap a b) R = 1 := fun N =>
      pieceCell_eq_one N R (by simpa [FoamPiece.labels, eq_comm] using hπ)
    rw [h1, h1, digonSwapDown, (swap_eq_one L w M (.merge a b) R (by
      simp [Vertex.labels]; omega)).1, (swap_eq_one L w M (.split a b) R (by
      simp [Vertex.labels]; omega)).1]
    simp [FoamPasses, FoamEq.refl]
  by_cases hw₀ : 0 ∈ w.labels
  · obtain ⟨e, he⟩ := w.word_of_zero hw₀ L
    rw [digonSwapDown, (swap_eq_one L w M (.merge a b) R (by simp [hw₀])).1,
      (swap_eq_one L w M (.split a b) R (by simp [hw₀])).1, e]
    simp only [FoamPasses, map_one, mul_one, one_mul, whisk_nil]
    exact FoamEq.of_eq (pieceCell_congr _ (by simp [he]) rfl)
  obtain ⟨ha, hb⟩ := not_or.1 hπ
  refine FoamEq.of_rel_sub ?_ (mul_mem_cells (y := w.word L)
    (whisk_mem _ _ (pieceCell_cap_mem (L ++ w.input ++ M) a b R hab) (by simp) (by simp) (by simp))
    (one_mem_cells _ _))
    (mul_mem_cells (digonSwapDown_mem L M a b R hab hw) (whisk_mem _ _
      (pieceCell_cap_mem (L ++ w.output ++ M) a b R hab) ?_ (by simp) (by simp)))
  · simp only [foamRel, Set.mem_union]
    refine .inl (.inl (.inl (.inl (.inr (.inr (.inr (.inr (.inl
      ⟨eraseZeros L, w, eraseZeros M, .cap a b, eraseZeros R, ?_, ?_, ?_, ?_⟩))))))))
    all_goals
      cases w <;> rename_i p q <;>
        obtain ⟨hp, hq⟩ : p ≠ 0 ∧ q ≠ 0 := by simp [Vertex.labels] at hw₀; omega
    all_goals
      simp [digonSwapDown, swapDown, slideLeftVertex, pieceCell, FoamPiece.labels, Vertex.labels,
        stateAfter, WebStep.vertex, FoamPiece.top, FoamPiece.bottom, FoamPiece.source, Vertex.step,
        Vertex.input, Vertex.output, mergeWord, splitWord, eraseZeros_cons, WebStep.shift,
        WebStep.pos, webAct, WebStep.apply, WebStep.splitLabels, whisk_ι, Nat.add_comm,
        Nat.add_left_comm, hp, hq, Ne.symm hp, Ne.symm hq, ha, hb, Ne.symm ha, Ne.symm hb,
        Nat.pos_of_ne_zero ha, Nat.pos_of_ne_zero hb]
  · simpa [List.append_assoc] using Vertex.wordAct_word (n := n) w L (M ++ [a + b] ++ R) hw

/-- A seam crossing of splits passes a vertex to its left. -/
theorem coassoc_passes_left (h : a + b + c ≤ n) (hw : w.input.sum ≤ n) :
    FoamPasses k n (some (eraseZeros (L ++ w.input ++ M ++ [a + b + c] ++ R)))
      (w.word L) (w.word L)
      (splitRight (L ++ w.input ++ M) a b c) (splitLeft (L ++ w.output ++ M) a b c)
      (splitRightSwapDown L M a b c w R k) (splitLeftSwapDown L M a b c w R k)
      (pieceCell k (L ++ w.input ++ M) (.coassoc a b c) R)
      (pieceCell k (L ++ w.output ++ M) (.coassoc a b c) R) := by
  by_cases hπ : a = 0 ∨ b = 0 ∨ c = 0
  · have h1 : ∀ N, pieceCell k N (.coassoc a b c) R = 1 := fun N =>
      pieceCell_eq_one N R (by simpa [FoamPiece.labels, eq_comm] using hπ)
    rw [h1, h1]
    simp only [FoamPasses, map_one, one_mul, mul_one]
    refine FoamEq.of_eq ?_
    rcases hπ with rfl | rfl | rfl <;>
      simp [splitRightSwapDown, splitLeftSwapDown, swapDown, pieceCell, FoamPiece.labels,
        Vertex.labels, splitWord, eraseZeros]
  by_cases hw₀ : 0 ∈ w.labels
  · obtain ⟨e, he⟩ := w.word_of_zero hw₀ L
    rw [splitRightSwapDown, splitLeftSwapDown, e]
    simp only [(swap_eq_one L w _ _ _ (by simp [hw₀])).1, FoamPasses, map_one, mul_one, one_mul,
      whisk_nil]
    exact FoamEq.of_eq (pieceCell_congr _ (by simp [he]) rfl)
  obtain ⟨ha, hb, hc⟩ : a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 := by omega
  refine FoamEq.of_rel_sub ?_ (mul_mem_cells (whisk_mem _ _
      (pieceCell_coassoc_mem (L ++ w.input ++ M) a b c R)
      (by simp) (by simp) (by simp)) (splitLeftSwapDown_mem L M a b c R h hw))
    (mul_mem_cells (splitRightSwapDown_mem L M a b c R h hw) (whisk_mem _ _
      (pieceCell_coassoc_mem (L ++ w.output ++ M) a b c R) ?_ (by simp) (by simp)))
  · simp only [foamRel, Set.mem_union]
    refine .inl (.inl (.inl (.inl (.inr (.inr (.inr (.inr (.inl
      ⟨eraseZeros L, w, eraseZeros M, .coassoc a b c, eraseZeros R, ?_, ?_, ?_, ?_⟩))))))))
    all_goals
      cases w <;> rename_i p q <;>
        obtain ⟨hp, hq⟩ : p ≠ 0 ∧ q ≠ 0 := by simp [Vertex.labels] at hw₀; omega
    all_goals
      simp [splitRightSwapDown, splitLeftSwapDown, swapDown, slideLeftVertex, pieceCell,
        FoamPiece.labels, Vertex.labels, stateAfter, WebStep.vertex, FoamPiece.top,
        FoamPiece.bottom, FoamPiece.source, Vertex.step, Vertex.input, Vertex.output, mergeWord,
        splitWord, splitLeft, splitRight, eraseZeros_cons, WebStep.shift, WebStep.pos, webAct,
        WebStep.apply, WebStep.splitLabels, whisk_ι, Nat.add_comm, Nat.add_left_comm, hp, hq,
        Ne.symm hp, Ne.symm hq, ha, hb, hc, Ne.symm ha, Ne.symm hb, Ne.symm hc,
        Nat.pos_of_ne_zero ha, Nat.pos_of_ne_zero hb, Nat.pos_of_ne_zero hc,
        show 0 ≠ a + b by omega, show 0 ≠ b + c by omega, Nat.add_sub_add_left]
  · simpa [List.append_assoc] using
      Vertex.wordAct_word (n := n) w L (M ++ [a + b + c] ++ R) hw

end Pieces

end FoamCat
