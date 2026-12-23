/-
The sideways crossing of E_i and F_j for a distant j to the right is invertible.
-/
import Canon.Lemmas.FoamCategories.Sideways.DistantVertices
import Canon.Lemmas.FoamCategories.Sideways.FoamIso
import Canon.Lemmas.FoamCategories.Sideways.RungAdjoint

/-!
# The sideways crossing of `E_i` and `F_j` for `i + 1 < j`

The crossing of two distant rungs is made of four exchanges of heights, whose mates are four
exchanges as well.

* `FoamCat.isFoamIso_sideways_farRight`: the sideways composite of this crossing is invertible.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The sideways crossing from `E_i F_j` to `F_j E_i` is invertible for `i + 1 < j`. -/
theorem isFoamIso_sideways_farRight (L : List ℕ) (a b : ℕ) (K : List ℕ) (c d : ℕ) (R : List ℕ)
    (ha : a + 1 ≤ n) (hc : c + 1 ≤ n) (hd : d + 1 ≤ n) :
    IsFoamIso k n (some (eraseZeros (L ++ [a, b + 1] ++ K ++ [c + 1, d] ++ R)))
      (eRung L a b 1 ++ fRung (L ++ [a, b + 1] ++ K) c d 1)
      (fRung (L ++ [a + 1, b] ++ K) c d 1 ++ eRung L a b 1)
      (whisk k [] (eRung L a b 1 ++ fRung (L ++ [a, b + 1] ++ K) c d 1)
          (placed k [] (L ++ [a + 1, b] ++ K ++ [c]) (.cup 1 d) R [] *
            placed k (mergeWord (L ++ [a + 1, b] ++ K ++ [c]) 1 d) (L ++ [a + 1, b] ++ K)
              (.zip c 1) (d :: R) (splitWord (L ++ [a + 1, b] ++ K ++ [c]) 1 d)) *
        whisk k (fRung (L ++ [a + 1, b] ++ K) c d 1) (fRung (L ++ [a, b + 1] ++ K) c d 1)
          (placed k (mergeWord (L ++ [a + 1, b] ++ K) c 1) L
              (.interchangeInv (.merge a 1) (eraseZeros (b :: K ++ [c])) (.split 1 d)) R
              (splitWord (L ++ [a]) 1 b) *
            placed k [] L (.interchangeInv (.merge a 1) (eraseZeros (b :: K)) (.merge c 1))
              (d :: R) (splitWord (L ++ [a, 1, b] ++ K ++ [c]) 1 d ++ splitWord (L ++ [a]) 1 b) *
            placed k (mergeWord L a 1 ++ mergeWord (L ++ [a, 1, b] ++ K) c 1) (L ++ [a])
              (.interchangeInv (.split 1 b) (eraseZeros (K ++ [c])) (.split 1 d)) R [] *
            placed k (mergeWord L a 1) (L ++ [a])
              (.interchangeInv (.split 1 b) (eraseZeros K) (.merge c 1))
              (d :: R) (splitWord (L ++ [a, b + 1] ++ K ++ [c]) 1 d)) *
        whisk k (fRung (L ++ [a + 1, b] ++ K) c d 1 ++ eRung L a b 1) []
          (placed k (mergeWord (L ++ [a, b + 1] ++ K) c 1) (L ++ [a, b + 1] ++ K ++ [c])
              (.unzip 1 d) R (splitWord (L ++ [a, b + 1] ++ K) c 1) *
            placed k [] (L ++ [a, b + 1] ++ K) (.cap c 1) (d :: R) [])) := by
  have wM : (Vertex.merge a 1).WeakFits n := ha
  have wS : (Vertex.split 1 b).WeakFits n := trivial
  -- the adjunctions at the three columns
  have s₁ := isWebAdjoint_split (k := k) (n := n) (L ++ [a, b + 1] ++ K ++ [c]) 1 d R (by omega)
  have t₁ := isWebAdjoint_merge (k := k) (n := n) (L ++ [a, b + 1] ++ K) c 1 (d :: R) hc
  have s₀ := isWebAdjoint_split (k := k) (n := n) (L ++ [a, 1, b] ++ K ++ [c]) 1 d R (by omega)
  have t₀ := isWebAdjoint_merge (k := k) (n := n) (L ++ [a, 1, b] ++ K) c 1 (d :: R) hc
  have s₂ := isWebAdjoint_split (k := k) (n := n) (L ++ [a + 1, b] ++ K ++ [c]) 1 d R (by omega)
  have t₂ := isWebAdjoint_merge (k := k) (n := n) (L ++ [a + 1, b] ++ K) c 1 (d :: R) hc
  -- the four elementary squares
  have q₁ := isSquareMate_interchange_left (k := k) (n := n) (isClosingPiece_unzip 1 d)
    (L ++ [a]) (K ++ [c]) R wS trivial (show 1 + d ≤ n by omega)
  have i₁ := isFoamIso_interchange (k := k) (n := n) (L ++ [a]) (.split 1 b) (K ++ [c])
    (.merge 1 d) R wS (show 1 + d ≤ n by omega)
  have α₁ := (pieceCell_interchange_mem (k := k) (n := n) (L ++ [a]) (.split 1 b) (K ++ [c])
    (.split 1 d) R wS trivial).2
  have q₂ := isSquareMate_interchange_left (k := k) (n := n) (isClosingPiece_cap c 1)
    (L ++ [a]) K (d :: R) wS hc trivial
  have i₂ := isFoamIso_interchange (k := k) (n := n) (L ++ [a]) (.split 1 b) K (.split c 1)
    (d :: R) wS trivial
  have α₂ := (pieceCell_interchange_mem (k := k) (n := n) (L ++ [a]) (.split 1 b) K
    (.merge c 1) (d :: R) wS hc).2
  have q₃ := isSquareMate_interchange_left (k := k) (n := n) (isClosingPiece_unzip 1 d)
    L (b :: (K ++ [c])) R wM trivial (show 1 + d ≤ n by omega)
  have i₃ := isFoamIso_interchange (k := k) (n := n) L (.merge a 1) (b :: (K ++ [c])) (.merge 1 d)
    R wM (show 1 + d ≤ n by omega)
  have α₃ := (pieceCell_interchange_mem (k := k) (n := n) L (.merge a 1) (b :: (K ++ [c]))
    (.split 1 d) R wM trivial).2
  have q₄ := isSquareMate_interchange_left (k := k) (n := n) (isClosingPiece_cap c 1)
    L (b :: K) (d :: R) wM hc trivial
  have i₄ := isFoamIso_interchange (k := k) (n := n) L (.merge a 1) (b :: K) (.split c 1) (d :: R)
    wM trivial
  have α₄ := (pieceCell_interchange_mem (k := k) (n := n) L (.merge a 1) (b :: K) (.merge c 1)
    (d :: R) wM hc).2
  simp only [Vertex.word, Vertex.input, Vertex.output, List.append_assoc, List.cons_append,
    List.nil_append, Nat.add_comm 1 b, Nat.add_comm 1 d]
    at s₁ t₁ s₀ t₀ s₂ t₂ q₁ i₁ α₁ q₂ i₂ α₂ q₃ i₃ α₃ q₄ i₄ α₄ ⊢
  set o₁ := some (eraseZeros (L ++ a :: (b + 1) :: (K ++ c :: (d + 1) :: R)))
  set o := some (eraseZeros (L ++ a :: (b + 1) :: (K ++ (c + 1) :: d :: R)))
  have gA : wordAct (webAct n) (splitWord (L ++ [a]) 1 b) o₁ =
      some (eraseZeros (L ++ a :: 1 :: b :: (K ++ c :: (d + 1) :: R))) := by
    simpa [o₁, Nat.add_comm 1 b] using
      wordAct_splitWord (n := n) (L ++ [a]) 1 b (K ++ c :: (d + 1) :: R)
  have gB : wordAct (webAct n) (splitWord (L ++ [a]) 1 b)
      (some (eraseZeros (L ++ a :: (b + 1) :: (K ++ c :: 1 :: d :: R)))) =
      some (eraseZeros (L ++ a :: 1 :: b :: (K ++ c :: 1 :: d :: R))) := by
    simpa [Nat.add_comm 1 b] using
      wordAct_splitWord (n := n) (L ++ [a]) 1 b (K ++ c :: 1 :: d :: R)
  have gC : wordAct (webAct n) (splitWord (L ++ [a]) 1 b) o =
      some (eraseZeros (L ++ a :: 1 :: b :: (K ++ (c + 1) :: d :: R))) := by
    simpa [o, Nat.add_comm 1 b] using
      wordAct_splitWord (n := n) (L ++ [a]) 1 b (K ++ (c + 1) :: d :: R)
  have hA : wordAct (webAct n) (mergeWord L a 1)
      (some (eraseZeros (L ++ a :: 1 :: b :: (K ++ c :: (d + 1) :: R)))) =
      some (eraseZeros (L ++ (a + 1) :: b :: (K ++ c :: (d + 1) :: R))) := by
    simpa using wordAct_mergeWord (n := n) L a 1 (b :: (K ++ c :: (d + 1) :: R)) ha
  have hB : wordAct (webAct n) (mergeWord L a 1)
      (some (eraseZeros (L ++ a :: 1 :: b :: (K ++ c :: 1 :: d :: R)))) =
      some (eraseZeros (L ++ (a + 1) :: b :: (K ++ c :: 1 :: d :: R))) := by
    simpa using wordAct_mergeWord (n := n) L a 1 (b :: (K ++ c :: 1 :: d :: R)) ha
  have hC : wordAct (webAct n) (mergeWord L a 1)
      (some (eraseZeros (L ++ a :: 1 :: b :: (K ++ (c + 1) :: d :: R)))) =
      some (eraseZeros (L ++ (a + 1) :: b :: (K ++ (c + 1) :: d :: R))) := by
    simpa using wordAct_mergeWord (n := n) L a 1 (b :: (K ++ (c + 1) :: d :: R)) ha
  have low := IsSquareMate.comp_adjoint s₁ t₁ s₀ t₀ gB gC α₁ α₂ i₁.mem i₂.mem q₁ q₂
  have high := IsSquareMate.comp_adjoint s₀ t₀ s₂ t₂ hB hC α₃ α₄ i₃.mem i₄.mem q₃ q₄
  have S₁ := s₁.comp t₁
  have S₀ := s₀.comp t₀
  have S₂ := s₂.comp t₂
  have n₁ := (i₁.whisk [] _ t₁.act_right rfl rfl).mul
    (i₂.whisk (mergeWord (L ++ a :: 1 :: b :: (K ++ [c])) 1 d) [] rfl (by simp) rfl)
  have n₂ := (i₃.whisk [] _ t₀.act_right rfl rfl).mul
    (i₄.whisk (mergeWord (L ++ (a + 1) :: b :: (K ++ [c])) 1 d) [] rfl (by simp) rfl)
  have β : _ ∈ foamCells k n (some (eraseZeros (L ++ a :: 1 :: b :: (K ++ c :: (d + 1) :: R))))
      _ _ :=
    mul_mem_cells (whisk_mem (mergeWord (L ++ (a + 1) :: b :: K) c 1) [] α₃ rfl rfl rfl)
    (whisk_mem [] (splitWord (L ++ a :: 1 :: b :: (K ++ [c])) 1 d) α₄ s₀.act_left (by simp) rfl)
  have γ : _ ∈ foamCells k n o₁ _ _ :=
    mul_mem_cells (whisk_mem (mergeWord (L ++ a :: 1 :: b :: K) c 1) [] α₁ rfl rfl rfl)
    (whisk_mem [] (splitWord (L ++ a :: (b + 1) :: (K ++ [c])) 1 d) α₂ s₁.act_left (by simp) rfl)
  simp only [List.append_assoc, List.nil_append, List.append_nil]
    at low high S₁ S₀ S₂ n₁ n₂ β γ
  have whole := IsSquareMate.comp S₁ S₀ gA gC
    (S₃ := mergeWord (L ++ (a + 1) :: b :: K) c 1 ++
      splitWord (L ++ (a + 1) :: b :: (K ++ [c])) 1 d)
    (g' := mergeWord L a 1) (h' := mergeWord L a 1)
    (by simpa only [List.append_assoc] using β) (by simpa only [List.append_assoc] using n₁.mem)
    low high
  have iso := (n₁.whisk (mergeWord L a 1) [] rfl rfl rfl).mul
    (n₂.whisk [] _ gC (by simp) rfl)
  have α : _ ∈ foamCells k n o₁ _ _ :=
    mul_mem_cells (whisk_mem [] _ β gA rfl rfl)
    (whisk_mem (mergeWord L a 1) [] γ rfl (by simp) rfl)
  simp only [List.append_assoc, List.nil_append, List.append_nil] at whole iso α
  have res := whole.isFoamIso_untranspose S₁ S₂ (wordAct_append_of_eq gA hA)
    (wordAct_append_of_eq gC hC) (by simpa only [List.append_assoc] using α)
    (by simpa only [List.append_assoc] using iso)
  simpa [eRung, fRung, placed, whisk_whisk, mul_assoc] using res

end FoamCat
