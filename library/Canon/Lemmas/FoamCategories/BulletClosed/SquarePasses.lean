/-
Thin squares pass merges and seam crossings to their left.
-/
import Canon.Lemmas.FoamCategories.Bending.DigonSeam
import Canon.Lemmas.FoamCategories.FoamKLR.Braid.SquarePastMerge

/-!
# Thin squares past merges and seam crossings

* `FoamCat.squares_slide_past_merge`: the slides of a merge commute with the thin squares.
* `FoamCat.squareToI_passes_merge`, `FoamCat.squareToN_passes_merge`: a thin square passes a
  merge to its left.
* `FoamCat.digonSeam_mul_squareToN`: a pitchfork relation.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The slides of a merge commute with the thin squares to its right. -/
theorem squares_slide_past_merge (L : List ℕ) (A r f : ℕ) (R : List ℕ) (hA : A + r ≤ n)
    (hf : f + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, r, 1 + f, 1] ++ R)))
        (mergeWord L A r ++ squareN (L ++ [A, r]) 1 1 f)
        (squareI (L ++ [A + r]) 1 1 f ++ mergeWord L A r)
        (whisk k (mergeWord L A r) [] (squareToI k (L ++ [A, r]) 1 1 f R) *
          (whisk k [] (mergeWord (L ++ [A, r]) (1 + f) 1)
              (swapDown k L (.merge A r) [] (.split 1 (1 + f)) R) *
            whisk k (splitWord (L ++ [A + r]) 1 (1 + f)) []
              (swapDown k L (.merge A r) [] (.merge (1 + f) 1) R)))
        (whisk k [] (splitWord (L ++ [A, r]) 1 f) (swapDown k L (.merge A r) [1] (.merge f 1) R) *
          whisk k (mergeWord (L ++ [A + r, 1]) f 1) []
            (swapDown k L (.merge A r) [] (.split 1 f) (1 :: R)) *
          whisk k [] (mergeWord L A r) (squareToI k (L ++ [A + r]) 1 1 f R)) ∧
      FoamEq k n (some (eraseZeros (L ++ [A, r, 1 + f, 1] ++ R)))
        (mergeWord L A r ++ squareI (L ++ [A, r]) 1 1 f)
        (squareN (L ++ [A + r]) 1 1 f ++ mergeWord L A r)
        (whisk k (mergeWord L A r) [] (squareToN k (L ++ [A, r]) 1 1 f R) *
          (whisk k [] (splitWord (L ++ [A, r]) 1 f)
              (swapDown k L (.merge A r) [1] (.merge f 1) R) *
            whisk k (mergeWord (L ++ [A + r, 1]) f 1) []
              (swapDown k L (.merge A r) [] (.split 1 f) (1 :: R))))
        (whisk k [] (mergeWord (L ++ [A, r]) (1 + f) 1)
            (swapDown k L (.merge A r) [] (.split 1 (1 + f)) R) *
          whisk k (splitWord (L ++ [A + r]) 1 (1 + f)) []
            (swapDown k L (.merge A r) [] (.merge (1 + f) 1) R) *
          whisk k [] (mergeWord L A r) (squareToN k (L ++ [A + r]) 1 1 f R)) := by
  set o := some (eraseZeros (L ++ [A, r, 1 + f, 1] ++ R)) with ho
  have hu' : Vertex.WeakFits n (.merge A r) := hA
  have au : wordAct (webAct n) (mergeWord [] A r) (some (eraseZeros [A, r])) =
      some (eraseZeros [A + r]) := by simpa using wordAct_mergeWord' [] A r [] rfl hA
  -- the vertices of the two squares on their own labels
  have av₁ : wordAct (webAct n) (mergeWord [] (1 + f) 1) (some (eraseZeros [1 + f, 1])) =
      some (eraseZeros [1 + f + 1]) := by
    simpa using wordAct_mergeWord' [] (1 + f) 1 [] rfl (show 1 + f + 1 ≤ n by omega)
  have av₂ : wordAct (webAct n) (splitWord [] 1 (1 + f)) (some (eraseZeros [1 + f + 1])) =
      some (eraseZeros [1, 1 + f]) := by
    simpa [add_comm 1 f, add_comm 1 (f + 1)] using wordAct_splitWord' (n := n) [] 1 (1 + f) [] rfl
  have aw₁ : wordAct (webAct n) (splitWord [] 1 f) (some (eraseZeros [1 + f, 1])) =
      some (eraseZeros [1, f, 1]) := by
    simpa using wordAct_splitWord' (n := n) [] 1 f [1] rfl
  have aw₂ : wordAct (webAct n) (mergeWord [1] f 1) (some (eraseZeros [1, f, 1])) =
      some (eraseZeros [1, f + 1]) := by
    simpa using wordAct_mergeWord' [1] f 1 [] rfl (show f + 1 ≤ n by omega)
  obtain ⟨ax, ay⟩ := wordAct_square_base (n := n) (f := f) hf
  -- the slide commutes with the square
  have e := slideWords_natural_right (k := k) (M := []) (R := eraseZeros R) (eraseZeros L) au ay ax
    (squareToI_mem (k := k) (n := n) [] 1 1 f [] (by omega))
  have e' := slideWords_natural_right (k := k) (M := []) (R := eraseZeros R) (eraseZeros L) au ax ay
    (squareToN_mem (k := k) (n := n) [] 1 1 f [] (by omega))
  have sI := slideWords_append_right (k := k) (M := []) (R := eraseZeros R) (eraseZeros L) au av₁
    av₂
  have sN := slideWords_append_right (k := k) (M := []) (R := eraseZeros R) (eraseZeros L) au aw₁
    aw₂
  have h₁ := slideWords_word (k := k) (n := n) (u := .merge A r) (v := .split 1 (1 + f)) hu'
    trivial L [] [] [] [] [] R rfl rfl
  have h₂ := slideWords_word (k := k) (n := n) (u := .merge A r) (v := .merge (1 + f) 1) hu'
    (show 1 + f + 1 ≤ n by omega) L [] [] [] [] [] R rfl rfl
  have h₃ := slideWords_word (k := k) (n := n) (u := .merge A r) (v := .merge f 1) hu'
    (show f + 1 ≤ n by omega) L [] [] [] [1] [] R rfl rfl
  have h₄ := slideWords_word (k := k) (n := n) (u := .merge A r) (v := .split 1 f) hu'
    trivial L [] [] [] [] [1] R rfl rfl
  simp only [Vertex.word, Vertex.input, List.append_nil, List.nil_append, eraseZeros_nil,
    List.cons_append, show 1 + (1 + f) = 1 + f + 1 by omega] at h₁ h₂ h₃ h₄
  rw [h₁, h₂] at sI
  rw [h₃, h₄] at sN
  simp only [squareI, squareN, List.map_append, List.length_nil, Nat.add_zero, List.append_nil,
    List.nil_append] at e e' sI sN
  simp only [← List.length_append, ← eraseZeros_append, map_shift_mergeWord, map_shift_splitWord,
    sheeted_squareToI, sheeted_squareToN, List.append_assoc, List.cons_append, List.nil_append,
    List.append_nil] at e e' sI sN
  have wQ : wordAct (webAct n) (mergeWord L A r) o =
      some (eraseZeros (L ++ [A + r, 1 + f, 1] ++ R)) :=
    (wordAct_mergeWord' L A r ((1 + f) :: 1 :: R) (by simp [ho]) hA).trans (by simp)
  have m₁ := whisk_mem (o := o) (mergeWord L A r) []
    (squareToI_mem (k := k) (n := n) (L ++ [A, r]) 1 1 f R (by omega)) (by simp [ho]) rfl rfl
  have m₂ := whisk_mem (o := o) [] (mergeWord L A r)
    (squareToI_mem (k := k) (n := n) (L ++ [A + r]) 1 1 f R (by omega)) (wQ.trans (by simp)) rfl rfl
  have m₃ := whisk_mem (o := o) (mergeWord L A r) []
    (squareToN_mem (k := k) (n := n) (L ++ [A, r]) 1 1 f R (by omega)) (by simp [ho]) rfl rfl
  have m₄ := whisk_mem (o := o) [] (mergeWord L A r)
    (squareToN_mem (k := k) (n := n) (L ++ [A + r]) 1 1 f R (by omega)) (wQ.trans (by simp)) rfl rfl
  simp only [swapDown, squareI, squareN, ho, eraseZeros_nil, List.append_assoc, List.cons_append,
    List.nil_append, List.append_nil] at m₁ m₂ m₃ m₄ ⊢
  exact ⟨((FoamEq.mul_left m₁ sI.symm).trans e).trans (sN.mul_right m₂),
    ((FoamEq.mul_left m₃ sN.symm).trans e').trans (sI.mul_right m₄)⟩

/-- A thin square passes a merge to its left. -/
theorem squareToI_passes_merge (L : List ℕ) (A r f : ℕ) (R : List ℕ) (hA : A + r ≤ n)
    (hf : f + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, r, 1 + f, 1] ++ R)))
      (squareN (L ++ [A + r]) 1 1 f ++ mergeWord L A r)
      (mergeWord L A r ++ squareI (L ++ [A, r]) 1 1 f)
      (whisk k [] (mergeWord L A r) (squareToI k (L ++ [A + r]) 1 1 f R) *
        (whisk k (splitWord (L ++ [A + r]) 1 (1 + f)) []
            (swapUp k L (.merge A r) [] (.merge (1 + f) 1) R) *
          whisk k [] (mergeWord (L ++ [A, r]) (1 + f) 1)
            (swapUp k L (.merge A r) [] (.split 1 (1 + f)) R)))
      (whisk k (mergeWord (L ++ [A + r, 1]) f 1) []
            (swapUp k L (.merge A r) [] (.split 1 f) (1 :: R)) *
          whisk k [] (splitWord (L ++ [A, r]) 1 f) (swapUp k L (.merge A r) [1] (.merge f 1) R) *
        whisk k (mergeWord L A r) [] (squareToI k (L ++ [A, r]) 1 1 f R)) := by
  set o := some (eraseZeros (L ++ [A, r, 1 + f, 1] ++ R)) with ho
  have hu : (Vertex.merge A r).input.sum ≤ n := by simpa [Vertex.input] using hA
  have hp : (Vertex.merge (1 + f) 1).input.sum ≤ n := by simp [Vertex.input]; omega
  have hq : (Vertex.merge f 1).input.sum ≤ n := by simp [Vertex.input]; omega
  have hs : (Vertex.split 1 f).input.sum ≤ n := by simp [Vertex.input]; omega
  have hs' : (Vertex.split 1 (1 + f)).input.sum ≤ n := by simp [Vertex.input]; omega
  have nat := (squares_slide_past_merge (k := k) (n := n) L A r f R hA hf).1
  -- the slides and their inverses
  have wI : wordAct (webAct n) (mergeWord (L ++ [A, r]) (1 + f) 1) o =
      some (eraseZeros (L ++ [A, r, 1 + (1 + f)] ++ R)) := by
    rw [ho, wordAct_mergeWord' (L ++ [A, r]) (1 + f) 1 R (by simp) (by omega)]
    simp [add_comm, add_left_comm]
  have wN : wordAct (webAct n) (splitWord (L ++ [A, r]) 1 f) o =
      some (eraseZeros (L ++ [A, r, 1, f, 1] ++ R)) := by
    rw [ho, wordAct_splitWord' (L ++ [A, r]) 1 f (1 :: R) (by simp)]
    simp
  have cI := swapUp_mem (k := k) (n := n) L (.merge A r) [] (.split 1 (1 + f)) R hu hs'
  have dI := swapDown_mem (k := k) (n := n) L (.merge A r) [] (.split 1 (1 + f)) R hu hs'
  have cI' := swapUp_mem (k := k) (n := n) L (.merge A r) [] (.merge (1 + f) 1) R hu hp
  have dI' := swapDown_mem (k := k) (n := n) L (.merge A r) [] (.merge (1 + f) 1) R hu hp
  have cN := swapUp_mem (k := k) (n := n) L (.merge A r) [1] (.merge f 1) R hu hq
  have dN := swapDown_mem (k := k) (n := n) L (.merge A r) [1] (.merge f 1) R hu hq
  have cN' := swapUp_mem (k := k) (n := n) L (.merge A r) [] (.split 1 f) (1 :: R) hu hs
  have dN' := swapDown_mem (k := k) (n := n) L (.merge A r) [] (.split 1 f) (1 :: R) hu hs
  have iI := (swapDown_mul_swapUp (k := k) L (.merge A r) [] (.split 1 (1 + f)) R hu hs').whisk
    (o := o) [] (mergeWord (L ++ [A, r]) (1 + f) 1) (wI.trans (by simp [Vertex.input]))
    (X := mergeWord L A r ++ squareI (L ++ [A, r]) 1 1 f)
    (Y := mergeWord L A r ++ squareI (L ++ [A, r]) 1 1 f)
    (by simp [Vertex.input, squareI]) (by simp [Vertex.input, squareI])
  have iI' := (swapDown_mul_swapUp (k := k) L (.merge A r) [] (.merge (1 + f) 1) R hu hp).whisk
    (o := o) (splitWord (L ++ [A + r]) 1 (1 + f)) [] (by simp [ho, Vertex.input]) rfl rfl
  have iN := (swapUp_mul_swapDown (k := k) L (.merge A r) [1] (.merge f 1) R hu hq).whisk
    (o := o) [] (splitWord (L ++ [A, r]) 1 f) (wN.trans (by simp [Vertex.input])) rfl rfl
  have iN' := (swapUp_mul_swapDown (k := k) L (.merge A r) [] (.split 1 f) (1 :: R) hu hs).whisk
    (o := o) (mergeWord (L ++ [A + r, 1]) f 1) [] (by simp [ho, Vertex.input])
    (X := squareN (L ++ [A + r]) 1 1 f ++ mergeWord L A r)
    (Y := squareN (L ++ [A + r]) 1 1 f ++ mergeWord L A r)
    (by simp [Vertex.output, squareN]) (by simp [Vertex.output, squareN])
  have mA : whisk k [] (mergeWord L A r) (squareToI k (L ++ [A + r]) 1 1 f R) ∈ foamCells k n o
      (squareN (L ++ [A + r]) 1 1 f ++ mergeWord L A r)
      (squareI (L ++ [A + r]) 1 1 f ++ mergeWord L A r) :=
    whisk_mem _ _ (squareToI_mem (L ++ [A + r]) 1 1 f R (by omega))
      ((wordAct_mergeWord' L A r ((1 + f) :: 1 :: R) (by simp [ho]) hA).trans (by simp))
      (by simp) (by simp)
  have mB : whisk k (mergeWord L A r) [] (squareToI k (L ++ [A, r]) 1 1 f R) ∈ foamCells k n o
      (mergeWord L A r ++ squareN (L ++ [A, r]) 1 1 f)
      (mergeWord L A r ++ squareI (L ++ [A, r]) 1 1 f) :=
    whisk_mem _ _ (squareToI_mem (L ++ [A, r]) 1 1 f R (by omega)) (by simp [ho]) (by simp)
      (by simp)
  have mI₁ := whisk_mem (o := o) [] (mergeWord (L ++ [A, r]) (1 + f) 1) dI
    (wI.trans (by simp [Vertex.input]))
    (X := mergeWord L A r ++ squareI (L ++ [A, r]) 1 1 f)
    (Y := splitWord (L ++ [A + r]) 1 (1 + f) ++ mergeWord L A r ++
      mergeWord (L ++ [A, r]) (1 + f) 1)
    (by simp [Vertex.input, squareI]) (by simp [Vertex.output])
  have mI₂ := whisk_mem (o := o) (splitWord (L ++ [A + r]) 1 (1 + f)) [] cI'
    (by simp [ho, Vertex.input])
    (X := squareI (L ++ [A + r]) 1 1 f ++ mergeWord L A r)
    (Y := splitWord (L ++ [A + r]) 1 (1 + f) ++ mergeWord L A r ++
      mergeWord (L ++ [A, r]) (1 + f) 1)
    (by simp [Vertex.output, squareI]) (by simp [Vertex.input])
  have mI₃ := whisk_mem (o := o) [] (mergeWord (L ++ [A, r]) (1 + f) 1) cI
    (wI.trans (by simp [Vertex.input]))
    (X := splitWord (L ++ [A + r]) 1 (1 + f) ++ mergeWord L A r ++
      mergeWord (L ++ [A, r]) (1 + f) 1)
    (Y := mergeWord L A r ++ squareI (L ++ [A, r]) 1 1 f)
    (by simp [Vertex.output]) (by simp [Vertex.input, squareI])
  have mN₁ := whisk_mem (o := o) (mergeWord (L ++ [A + r, 1]) f 1) [] cN'
    (by simp [ho, Vertex.input])
    (X := squareN (L ++ [A + r]) 1 1 f ++ mergeWord L A r)
    (Y := mergeWord (L ++ [A + r, 1]) f 1 ++ mergeWord L A r ++ splitWord (L ++ [A, r]) 1 f)
    (by simp [Vertex.output, squareN]) (by simp [Vertex.input])
  have mN₂ := whisk_mem (o := o) [] (splitWord (L ++ [A, r]) 1 f) cN
    (wN.trans (by simp [Vertex.input]))
    (X := mergeWord (L ++ [A + r, 1]) f 1 ++ mergeWord L A r ++ splitWord (L ++ [A, r]) 1 f)
    (Y := mergeWord L A r ++ squareN (L ++ [A, r]) 1 1 f)
    (by simp [Vertex.output]) (by simp [Vertex.input, squareN])
  have mN₃ := whisk_mem (o := o) (mergeWord (L ++ [A + r, 1]) f 1) [] dN'
    (by simp [ho, Vertex.input])
    (X := mergeWord (L ++ [A + r, 1]) f 1 ++ mergeWord L A r ++ splitWord (L ++ [A, r]) 1 f)
    (Y := squareN (L ++ [A + r]) 1 1 f ++ mergeWord L A r)
    (by simp [Vertex.input]) (by simp [Vertex.output, squareN])
  simp only [swapUp, swapDown, squareI, squareN, Vertex.word, Vertex.input, Vertex.output, ho,
    eraseZeros_nil, map_mul, map_one, List.append_assoc, List.cons_append, List.nil_append,
    List.append_nil] at nat iI iI' iN iN' mA mB mI₁ mI₂ mI₃ mN₁ mN₂ mN₃ ⊢
  have jI := FoamEq.mul_nested mI₁ mI₃ iI iI'
  have jN := FoamEq.mul_nested mN₁ mN₃ iN' iN
  exact FoamEq.turn_square (mul_mem_cells mN₁ mN₂) mA mB (mul_mem_cells mI₂ mI₃) jN jI
    nat

/-- The thin square back passes a merge to its left. -/
theorem squareToN_passes_merge (L : List ℕ) (A r f : ℕ) (R : List ℕ) (hA : A + r ≤ n)
    (hf : f + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, r, 1 + f, 1] ++ R)))
      (splitWord (L ++ [A + r]) 1 (1 + f) ++ mergeWord L A r ++
        mergeWord (L ++ [A, r]) (1 + f) 1)
      (mergeWord (L ++ [A + r, 1]) f 1 ++ mergeWord L A r ++ splitWord (L ++ [A, r]) 1 f)
      (whisk k [] (mergeWord (L ++ [A, r]) (1 + f) 1)
          (swapUp k L (.merge A r) [] (.split 1 (1 + f)) R) *
        whisk k (mergeWord L A r) [] (squareToN k (L ++ [A, r]) 1 1 f R) *
        whisk k [] (splitWord (L ++ [A, r]) 1 f) (swapDown k L (.merge A r) [1] (.merge f 1) R))
      (whisk k (splitWord (L ++ [A + r]) 1 (1 + f)) []
          (swapDown k L (.merge A r) [] (.merge (1 + f) 1) R) *
        whisk k [] (mergeWord L A r) (squareToN k (L ++ [A + r]) 1 1 f R) *
        whisk k (mergeWord (L ++ [A + r, 1]) f 1) []
          (swapUp k L (.merge A r) [] (.split 1 f) (1 :: R))) := by
  set o := some (eraseZeros (L ++ [A, r, 1 + f, 1] ++ R)) with ho
  have hu : (Vertex.merge A r).input.sum ≤ n := by simpa [Vertex.input] using hA
  have hp : (Vertex.merge (1 + f) 1).input.sum ≤ n := by simp [Vertex.input]; omega
  have hq : (Vertex.merge f 1).input.sum ≤ n := by simp [Vertex.input]; omega
  have hs : (Vertex.split 1 f).input.sum ≤ n := by simp [Vertex.input]; omega
  have hs' : (Vertex.split 1 (1 + f)).input.sum ≤ n := by simp [Vertex.input]; omega
  have nat := (squares_slide_past_merge (k := k) (n := n) L A r f R hA hf).2
  have wI : wordAct (webAct n) (mergeWord (L ++ [A, r]) (1 + f) 1) o =
      some (eraseZeros (L ++ [A, r, 1 + (1 + f)] ++ R)) := by
    rw [ho, wordAct_mergeWord' (L ++ [A, r]) (1 + f) 1 R (by simp) (by omega)]
    simp [add_comm, add_left_comm]
  have wN : wordAct (webAct n) (splitWord (L ++ [A, r]) 1 f) o =
      some (eraseZeros (L ++ [A, r, 1, f, 1] ++ R)) := by
    rw [ho, wordAct_splitWord' (L ++ [A, r]) 1 f (1 :: R) (by simp)]
    simp
  have wQ : wordAct (webAct n) (mergeWord L A r) o =
      some (eraseZeros (L ++ [A + r, 1 + f, 1] ++ R)) :=
    (wordAct_mergeWord' L A r ((1 + f) :: 1 :: R) (by simp [ho]) hA).trans (by simp)
  have i₁ := (swapUp_mul_swapDown (k := k) L (.merge A r) [] (.split 1 (1 + f)) R hu hs').whisk
    (o := o) [] (mergeWord (L ++ [A, r]) (1 + f) 1) (wI.trans (by simp [Vertex.input])) rfl rfl
  have i₂ := (swapDown_mul_swapUp (k := k) L (.merge A r) [] (.split 1 f) (1 :: R) hu hs).whisk
    (o := o) (mergeWord (L ++ [A + r, 1]) f 1) [] (by simp [ho, Vertex.input]) rfl rfl
  have m₁ : whisk k [] (mergeWord (L ++ [A, r]) (1 + f) 1)
      (swapUp k L (.merge A r) [] (.split 1 (1 + f)) R) ∈ foamCells k n o
        (splitWord (L ++ [A + r]) 1 (1 + f) ++ mergeWord L A r ++
          mergeWord (L ++ [A, r]) (1 + f) 1)
        (mergeWord L A r ++ squareI (L ++ [A, r]) 1 1 f) :=
    whisk_mem _ _ (swapUp_mem L (.merge A r) [] (.split 1 (1 + f)) R hu hs')
      (wI.trans (by simp [Vertex.input])) (by simp [Vertex.output])
      (by simp [Vertex.input, squareI])
  have m₂ : whisk k (mergeWord L A r) [] (squareToN k (L ++ [A, r]) 1 1 f R) ∈ foamCells k n o
      (mergeWord L A r ++ squareI (L ++ [A, r]) 1 1 f)
      (mergeWord L A r ++ squareN (L ++ [A, r]) 1 1 f) :=
    whisk_mem _ _ (squareToN_mem (L ++ [A, r]) 1 1 f R (by omega)) (by simp [ho]) (by simp)
      (by simp)
  have m₃ : whisk k [] (splitWord (L ++ [A, r]) 1 f)
      (swapDown k L (.merge A r) [1] (.merge f 1) R) ∈ foamCells k n o
        (mergeWord L A r ++ squareN (L ++ [A, r]) 1 1 f)
        (mergeWord (L ++ [A + r, 1]) f 1 ++ mergeWord L A r ++ splitWord (L ++ [A, r]) 1 f) :=
    whisk_mem _ _ (swapDown_mem L (.merge A r) [1] (.merge f 1) R hu hq)
      (wN.trans (by simp [Vertex.input])) (by simp [Vertex.input, squareN])
      (by simp [Vertex.output])
  have m₄ : whisk k (mergeWord (L ++ [A + r, 1]) f 1) []
      (swapUp k L (.merge A r) [] (.split 1 f) (1 :: R)) ∈ foamCells k n o
        (squareN (L ++ [A + r]) 1 1 f ++ mergeWord L A r)
        (mergeWord (L ++ [A + r, 1]) f 1 ++ mergeWord L A r ++ splitWord (L ++ [A, r]) 1 f) :=
    whisk_mem _ _ (swapUp_mem L (.merge A r) [] (.split 1 f) (1 :: R) hu hs)
      (by simp [ho, Vertex.input]) (by simp [Vertex.output, squareN]) (by simp [Vertex.input])
  have m₅ : whisk k (splitWord (L ++ [A + r]) 1 (1 + f)) []
      (swapDown k L (.merge A r) [] (.merge (1 + f) 1) R) *
      whisk k [] (mergeWord L A r) (squareToN k (L ++ [A + r]) 1 1 f R) ∈ foamCells k n o
        (splitWord (L ++ [A + r]) 1 (1 + f) ++ mergeWord L A r ++
          mergeWord (L ++ [A, r]) (1 + f) 1)
        (squareN (L ++ [A + r]) 1 1 f ++ mergeWord L A r) :=
    mul_mem_cells (y := squareI (L ++ [A + r]) 1 1 f ++ mergeWord L A r)
      (whisk_mem _ _ (swapDown_mem L (.merge A r) [] (.merge (1 + f) 1) R hu hp)
        (by simp [ho, Vertex.input]) (by simp [Vertex.input]) (by simp [Vertex.output, squareI]))
      (whisk_mem _ _ (squareToN_mem (L ++ [A + r]) 1 1 f R (by omega)) (wQ.trans (by simp))
        (by simp) (by simp))
  simp only [swapUp, swapDown, squareI, squareN, Vertex.word, Vertex.input, Vertex.output, ho,
    eraseZeros_nil, map_mul, map_one, List.append_assoc, List.cons_append, List.nil_append,
    List.append_nil] at nat i₁ i₂ m₁ m₂ m₃ m₄ m₅ ⊢
  have e₁ := FoamEq.mul_left (mul_mem_cells (mul_mem_cells m₁ m₂) m₃) i₂.symm
  have e₂ := FoamEq.mul_left m₁ (nat.mul_right m₄)
  have e₃ := (i₁.mul_right m₅).mul_right m₄
  simp only [one_mul, mul_one, mul_assoc] at e₁ e₂ e₃ ⊢
  exact e₁.trans (e₂.trans e₃)

/-- A seam crossing and a cap below a square back slide below a larger one: a pitchfork. -/
theorem digonSeam_mul_squareToN (L : List ℕ) (r q : ℕ) (R : List ℕ) (h : r + q + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [r + 1 + q, 1] ++ R)))
      (mergeWord L r 1 ++ splitRight L r 1 (1 + q) ++ mergeWord L (r + 1 + q) 1)
      (squareN L 1 (r + 1) q)
      (whisk k [] (mergeWord L (r + 1 + q) 1) (digonSeam k L r 1 (1 + q) R) *
        squareToN k L 1 (r + 1) q R)
      (whisk k (mergeWord L r 1 ++ splitWord (L ++ [r]) 1 (1 + q)) []
          (squareToN k L 1 r (1 + q) R) *
        whisk k (mergeWord L r 1) (splitWord L r (1 + q)) (squareToN k (L ++ [r]) 1 1 q R) *
        whisk k [] (splitRight L r 1 q) (swapDown k L (.merge r 1) [] (.merge q 1) R) *
        whisk k (mergeWord (L ++ [r + 1]) q 1) [] (digonSeam k L r 1 q (1 :: R))) := by
  set o := some (eraseZeros (L ++ [r + 1 + q, 1] ++ R)) with ho
  set Mr := mergeWord L r 1 with hMr
  set Mq := mergeWord (L ++ [r + 1]) q 1 with hMq
  set Mqi := mergeWord (L ++ [r, 1]) q 1 with hMqi
  set Sr := splitWord L r 1 with hSr
  set T := splitWord L (r + 1) q with hT
  set B := mergeWord L (r + 1 + q) 1 with hB
  set U := splitWord (L ++ [r]) 1 (q + 1) ++ splitWord L r (1 + q + 1) ++ B with hU
  have hM : (Vertex.merge r 1).input.sum ≤ n := by simp [Vertex.input]; omega
  have hS : (Vertex.split r 1).input.sum ≤ n := by simp [Vertex.input]; omega
  have hw : (Vertex.merge q 1).input.sum ≤ n := by simp [Vertex.input]; omega
  have hb : wordAct (webAct n) B o = some (eraseZeros (L ++ [r + (1 + q) + 1] ++ R)) := by
    simpa [ho, hB, add_assoc] using wordAct_mergeWord (n := n) L (r + 1 + q) 1 R (by omega)
  have hT' : wordAct (webAct n) T o = some (eraseZeros (L ++ [r + 1, q, 1] ++ R)) := by
    simpa [ho, hT] using wordAct_splitWord (n := n) L (r + 1) q (1 :: R)
  have hS' : wordAct (webAct n) (splitWord L r (1 + q)) o =
      some (eraseZeros (L ++ [r, 1 + q, 1] ++ R)) := by
    simpa [ho, add_assoc] using wordAct_splitWord (n := n) L r (1 + q) (1 :: R)
  have hTr : wordAct (webAct n) (Sr ++ T) o = some (eraseZeros (L ++ [r, 1, q, 1] ++ R)) := by
    rw [wordAct_append, hT', hSr, wordAct_splitWord' L r 1 (q :: 1 :: R) (by simp)]
    simp
  have hSR : wordAct (webAct n) (splitRight L r 1 q) o =
      some (eraseZeros (L ++ [r, 1, q, 1] ++ R)) := by
    simpa [ho] using wordAct_splitRight (n := n) L r 1 q (1 :: R)
  have hI : wordAct (webAct n) (squareI L 1 (r + 1) q) o =
      some (eraseZeros (L ++ [r + 1, 1 + q] ++ R)) := by
    rw [squareI, wordAct_append, ← hB, hb,
      wordAct_splitWord' L (r + 1) (1 + q) R (by simp [add_assoc, add_comm q 1])]
  -- the pitchfork relation
  have a₁ : whisk k (splitWord (L ++ [r]) 1 (q + 1)) [] (squareToN k L 1 r (1 + q) R) ∈
      foamCells k n o U (squareI (L ++ [r]) 1 1 q ++ splitWord L r (1 + q)) :=
    whisk_mem _ _ (squareToN_mem L 1 r (1 + q) R (by omega)) (by simp [ho, add_assoc])
      (by simp [hU, hB, squareI, add_assoc, add_comm q 1])
      (by simp [squareI, squareN, add_comm q 1])
  have a₂ : whisk k [] (splitWord L r (1 + q)) (squareToN k (L ++ [r]) 1 1 q R) ∈
      foamCells k n o (squareI (L ++ [r]) 1 1 q ++ splitWord L r (1 + q))
        (Mqi ++ splitRight L r 1 q) :=
    whisk_mem _ _ (squareToN_mem (L ++ [r]) 1 1 q R (by omega)) (hS'.trans (by simp))
      (by simp) (by simp [hMqi, squareN, splitRight])
  have a₃ : placed k Mqi L (.coassoc r 1 q) (1 :: R) [] ∈ foamCells k n o
      (Mqi ++ splitRight L r 1 q) (Mqi ++ Sr ++ T) :=
    placed_mem _ _ (pieceCell_coassoc_mem L r 1 q (1 :: R)) (by simp [ho]) (by simp)
      (by simp [hSr, hT, splitLeft])
  have b₁ : placed k [] L (.coassoc r 1 (q + 1)) R B ∈
      foamCells k n o U (Sr ++ squareI L 1 (r + 1) q) :=
    placed_mem _ _ (pieceCell_coassoc_mem L r 1 (q + 1) R)
      (hb.trans (by simp [add_assoc, add_comm q 1]))
      (by simp [hU, splitRight, add_assoc])
      (by simp [hSr, hB, splitLeft, squareI, add_comm q 1])
  have b₂ : whisk k Sr [] (squareToN k L 1 (r + 1) q R) ∈
      foamCells k n o (Sr ++ squareI L 1 (r + 1) q) (Sr ++ squareN L 1 (r + 1) q) :=
    whisk_mem _ _ (squareToN_mem L 1 (r + 1) q R (by omega)) (by simp [ho]) (by simp) (by simp)
  have b₃ : placed k [] L (.interchange (.split r 1) [] (.merge q 1)) R T ∈
      foamCells k n o (Sr ++ squareN L 1 (r + 1) q) (Mqi ++ Sr ++ T) :=
    whisk_mem _ _ (swapDown_mem (k := k) (n := n) L (.split r 1) [] (.merge q 1) R hS hw)
      (hT'.trans (by simp [Vertex.input])) (by simp [hSr, hT, squareN, Vertex.input])
      (by simp [hMqi, hSr, Vertex.output])
  have P : FoamEq k n o U (Mqi ++ Sr ++ T)
      (whisk k (splitWord (L ++ [r]) 1 (q + 1)) [] (squareToN k L 1 r (1 + q) R) *
        whisk k [] (splitWord L r (1 + q)) (squareToN k (L ++ [r]) 1 1 q R) *
        placed k Mqi L (.coassoc r 1 q) (1 :: R) [])
      (placed k [] L (.coassoc r 1 (q + 1)) R B *
        whisk k Sr [] (squareToN k L 1 (r + 1) q R) *
        placed k [] L (.interchange (.split r 1) [] (.merge q 1)) R T) :=
    FoamEq.of_rel_sub (.inr (.inr ⟨L, r, 1, q, 1, R, rfl, .inr ⟨rfl, rfl, rfl⟩⟩))
      (mul_mem_cells (mul_mem_cells a₁ a₂) a₃) (mul_mem_cells (mul_mem_cells b₁ b₂) b₃)
  -- the cap passes downwards
  have mM : swapDown k L (.merge r 1) [] (.merge q 1) R ∈
      foamCells k n (some (eraseZeros (L ++ [r, 1, q, 1] ++ R))) (Mr ++ Mqi) (Mq ++ Mr) := by
    simpa [hMq, hMr, hMqi, Vertex.input, Vertex.output] using
      swapDown_mem (k := k) (n := n) L (.merge r 1) [] (.merge q 1) R hM hw
  have mS : whisk k Mr T (swapDown k L (.split r 1) [] (.merge q 1) R) ∈ foamCells k n o
      (Mr ++ (Sr ++ squareN L 1 (r + 1) q)) (Mr ++ (Mqi ++ Sr ++ T)) :=
    whisk_mem _ _ (swapDown_mem (k := k) (n := n) L (.split r 1) [] (.merge q 1) R hS hw)
      (hT'.trans (by simp [Vertex.input])) (by simp [hSr, hT, squareN, Vertex.input])
      (by simp [hMqi, hSr, Vertex.output])
  have mS' : whisk k Mr T (swapUp k L (.split r 1) [] (.merge q 1) R) ∈ foamCells k n o
      (Mr ++ (Mqi ++ Sr ++ T)) (Mr ++ (Sr ++ squareN L 1 (r + 1) q)) :=
    whisk_mem _ _ (swapUp_mem (k := k) (n := n) L (.split r 1) [] (.merge q 1) R hS hw)
      (hT'.trans (by simp [Vertex.input])) (by simp [hMqi, hSr, Vertex.output])
      (by simp [hSr, hT, squareN, Vertex.input])
  have mM₀ : whisk k [] (Sr ++ T) (swapDown k L (.merge r 1) [] (.merge q 1) R) ∈
      foamCells k n o (Mr ++ (Mqi ++ Sr ++ T)) (Mq ++ Mr ++ splitLeft L r 1 q) :=
    whisk_mem _ _ mM hTr (by simp) (by simp [hSr, hT, splitLeft])
  have i₁ := (swapDown_mul_swapUp (k := k) L (.split r 1) [] (.merge q 1) R hS hw).whisk (o := o)
    Mr T (hT'.trans (by simp [Vertex.input]))
    (X := Mr ++ (Sr ++ squareN L 1 (r + 1) q)) (Y := Mr ++ (Sr ++ squareN L 1 (r + 1) q))
    (by simp [hSr, hT, squareN, Vertex.input]) (by simp [hSr, hT, squareN, Vertex.input])
  have i₂ := (swapDown_mul_swapUp (k := k) L (.merge r 1) [] (.merge q 1) R hM hw).whisk (o := o)
    [] (Sr ++ T) (hTr.trans (by simp [Vertex.input]))
    (X := Mr ++ (Mqi ++ Sr ++ T)) (Y := Mr ++ (Mqi ++ Sr ++ T))
    (by simp [hMr, hMqi, Vertex.input]) (by simp [hMr, hMqi, Vertex.input])
  have cp := FoamEq.whisk (o := o) [] T
    (cap_passes_right (k := k) (n := n) L [] r 1 R (w := .merge q 1) (by omega) hw)
    (hT'.trans (by simp [Vertex.input]))
    (X := Mq ++ Mr ++ splitLeft L r 1 q) (Y := squareN L 1 (r + 1) q)
    (by simp [hMq, hMr, hT, splitLeft]) (by simp [hT, squareN])
  have mZ' : whisk k [] (squareN L 1 (r + 1) q) (pieceCell k L (.cap r 1) ((1 + q) :: R)) ∈
      foamCells k n o (Mr ++ (Sr ++ squareN L 1 (r + 1) q)) (squareN L 1 (r + 1) q) := by
    refine whisk_mem _ _ (pieceCell_cap_mem L r 1 ((1 + q) :: R) (by omega)) ?_
      (by simp [hMr, hSr]) (by simp)
    rw [squareN, wordAct_append, ← hT, hT',
      wordAct_mergeWord' (L ++ [r + 1]) q 1 R (by simp) (by omega)]
    simp [add_comm q 1]
  have mcap : pieceCell k L (.cap r 1) ((1 + q) :: R) ∈
      foamCells k n (some (eraseZeros (L ++ [r + 1, 1 + q] ++ R))) (Mr ++ Sr) [] := by
    simpa [hMr, hSr] using pieceCell_cap_mem (k := k) (n := n) L r 1 ((1 + q) :: R) (by omega)
  have mco : pieceCell k L (.coassoc r 1 q) (1 :: R) ∈
      foamCells k n o (splitRight L r 1 q) (splitLeft L r 1 q) := by
    simpa [ho] using pieceCell_coassoc_mem (k := k) (n := n) L r 1 q (1 :: R)
  have y₁ : FoamEq k n o (Mr ++ Mqi ++ splitRight L r 1 q) (Mq ++ Mr ++ splitLeft L r 1 q)
      (whisk k [] (splitRight L r 1 q) (swapDown k L (.merge r 1) [] (.merge q 1) R) *
        whisk k (Mq ++ Mr) [] (pieceCell k L (.coassoc r 1 q) (1 :: R)))
      (whisk k (Mr ++ Mqi) [] (pieceCell k L (.coassoc r 1 q) (1 :: R)) *
        whisk k [] (splitLeft L r 1 q) (swapDown k L (.merge r 1) [] (.merge q 1) R)) :=
    FoamEq.exchange mco hSR mM
  have y₃ : FoamEq k n o (Mr ++ Sr ++ squareI L 1 (r + 1) q) ([] ++ squareN L 1 (r + 1) q)
      (whisk k [] (squareI L 1 (r + 1) q) (pieceCell k L (.cap r 1) ((1 + q) :: R)) *
        whisk k [] [] (squareToN k L 1 (r + 1) q R))
      (whisk k (Mr ++ Sr) [] (squareToN k L 1 (r + 1) q R) *
        whisk k [] (squareN L 1 (r + 1) q) (pieceCell k L (.cap r 1) ((1 + q) :: R))) :=
    FoamEq.exchange (squareToN_mem L 1 (r + 1) q R (by omega)) hI mcap
  have mb₁ := whisk_mem (o := o) (X := Mr ++ U) (Y := Mr ++ Sr ++ squareI L 1 (r + 1) q)
    Mr [] b₁ rfl (by simp) (by simp)
  have mb₂ := whisk_mem (o := o) (X := Mr ++ Sr ++ squareI L 1 (r + 1) q)
    (Y := Mr ++ (Sr ++ squareN L 1 (r + 1) q)) Mr [] b₂ rfl (by simp) (by simp)
  have ma : whisk k Mr [] (whisk k (splitWord (L ++ [r]) 1 (q + 1)) []
        (squareToN k L 1 r (1 + q) R) *
      whisk k [] (splitWord L r (1 + q)) (squareToN k (L ++ [r]) 1 1 q R)) ∈
      foamCells k n o (Mr ++ U) (Mr ++ Mqi ++ splitRight L r 1 q) :=
    whisk_mem _ _ (mul_mem_cells a₁ a₂) rfl (by simp) (by simp)
  have mC : whisk k Mq T (pieceCell k L (.cap r 1) (q :: 1 :: R)) ∈
      foamCells k n o (Mq ++ Mr ++ splitLeft L r 1 q) (squareN L 1 (r + 1) q) :=
    whisk_mem _ _ (pieceCell_cap_mem L r 1 (q :: 1 :: R) (by omega)) (hT'.trans (by simp))
      (by simp [hMr, hT, splitLeft]) (by simp [hMq, hT, squareN])
  have Pw := P.whisk Mr [] rfl (X := Mr ++ U) (Y := Mr ++ (Mqi ++ Sr ++ T)) (by simp) (by simp)
  have e₁ := FoamEq.mul_left mb₁ y₃
  have s₁ := (FoamEq.mul_left ma y₁).mul_right mC
  have s₂ := Pw.mul_right (mul_mem_cells mM₀ mC)
  have s₃ := FoamEq.mul_left (mul_mem_cells mb₁ mb₂)
    (FoamEq.mul_left (mul_mem_cells mS mM₀) cp)
  simp only [digonSeam, digonSwapUp, placed, swapUp, swapDown, eraseZeros_nil, Vertex.word_merge,
    Vertex.input, Vertex.output, splitLeft, splitRight, squareI, squareN, hMr, hMq, hMqi, hSr, hT,
    hB, hU, ho, map_mul, map_one, whisk_whisk, whisk_nil, List.append_nil, List.nil_append,
    List.append_assoc, List.cons_append, add_comm q 1,
    show 1 + q + 1 = 1 + (1 + q) by omega, mul_assoc, mul_one]
    at i₁ i₂ mS mS' mZ' mb₁ mb₂ e₁ s₁ s₂ s₃ ⊢
  have id := FoamEq.mul_nested mS mS' i₁ i₂
  have s₄ := FoamEq.mul_left (mul_mem_cells mb₁ mb₂) (id.mul_right mZ')
  simp only [mul_assoc, one_mul] at s₄
  exact e₁.trans ((s₁.trans (s₂.trans (s₃.trans s₄))).symm)

end FoamCat
