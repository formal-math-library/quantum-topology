/-
The sideways crossing of E_i and F_j for a distant j to the left is invertible.
-/
import Canon.Lemmas.FoamCategories.Sideways.DistantVertices
import Canon.Lemmas.FoamCategories.Sideways.FoamIso
import Canon.Lemmas.FoamCategories.Sideways.RungAdjoint

/-!
# The sideways crossing of `E_i` and `F_j` for `j + 1 < i`

The crossing of two distant rungs is made of four exchanges of heights, whose mates are four
exchanges as well.

* `FoamCat.isFoamIso_sideways_farLeft`: the sideways composite of this crossing is invertible.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The sideways crossing from `E_i F_j` to `F_j E_i` is invertible for `j + 1 < i`. -/
theorem isFoamIso_sideways_farLeft (L : List ℕ) (a b : ℕ) (K : List ℕ) (c d : ℕ) (R : List ℕ)
    (ha : a + 1 ≤ n) (hb : b + 1 ≤ n) (hc : c + 1 ≤ n) :
    IsFoamIso k n (some (eraseZeros (L ++ [a + 1, b] ++ K ++ [c, d + 1] ++ R)))
      (eRung (L ++ [a, b + 1] ++ K) c d 1 ++ fRung L a b 1)
      (fRung L a b 1 ++ eRung (L ++ [a + 1, b] ++ K) c d 1)
      (whisk k [] (eRung (L ++ [a, b + 1] ++ K) c d 1 ++ fRung L a b 1)
          (placed k [] (L ++ [a]) (.cup 1 b) (K ++ [c + 1, d] ++ R) [] *
            placed k (mergeWord (L ++ [a]) 1 b) L (.zip a 1) (b :: (K ++ [c + 1, d] ++ R))
              (splitWord (L ++ [a]) 1 b)) *
        whisk k (fRung L a b 1) (fRung L a b 1)
          (placed k (mergeWord L a 1) (L ++ [a])
              (.interchange (.split 1 b) (eraseZeros K) (.merge c 1))
              (d :: R) (splitWord (L ++ [a, b + 1] ++ K ++ [c]) 1 d) *
            placed k (mergeWord L a 1 ++ mergeWord (L ++ [a, 1, b] ++ K) c 1) (L ++ [a])
              (.interchange (.split 1 b) (eraseZeros (K ++ [c])) (.split 1 d)) R [] *
            placed k [] L (.interchange (.merge a 1) (eraseZeros (b :: K)) (.merge c 1))
              (d :: R) (splitWord (L ++ [a, 1, b] ++ K ++ [c]) 1 d ++ splitWord (L ++ [a]) 1 b) *
            placed k (mergeWord (L ++ [a + 1, b] ++ K) c 1) L
              (.interchange (.merge a 1) (eraseZeros (b :: K ++ [c])) (.split 1 d)) R
              (splitWord (L ++ [a]) 1 b)) *
        whisk k (fRung L a b 1 ++ eRung (L ++ [a + 1, b] ++ K) c d 1) []
          (placed k (mergeWord L a 1) (L ++ [a]) (.unzip 1 b) (K ++ [c, d + 1] ++ R)
              (splitWord L a 1) *
            placed k [] L (.cap a 1) (b :: (K ++ [c, d + 1] ++ R)) [])) := by
  -- the adjunctions at the three columns
  have s₁ := isWebAdjoint_split (k := k) (n := n) (L ++ [a]) 1 b (K ++ [c, d + 1] ++ R) (by omega)
  have t₁ := isWebAdjoint_merge (k := k) (n := n) L a 1 (b :: (K ++ [c, d + 1] ++ R)) ha
  have s₀ := isWebAdjoint_split (k := k) (n := n) (L ++ [a]) 1 b (K ++ [c, 1, d] ++ R) (by omega)
  have t₀ := isWebAdjoint_merge (k := k) (n := n) L a 1 (b :: (K ++ [c, 1, d] ++ R)) ha
  have s₂ := isWebAdjoint_split (k := k) (n := n) (L ++ [a]) 1 b (K ++ [c + 1, d] ++ R) (by omega)
  have t₂ := isWebAdjoint_merge (k := k) (n := n) L a 1 (b :: (K ++ [c + 1, d] ++ R)) ha
  -- the four elementary squares
  have q₁ := isSquareMate_interchange_right (k := k) (n := n) (isClosingPiece_unzip 1 b)
    (L ++ [a]) K (d :: R) (u := .merge c 1) hc trivial (show 1 + b ≤ n by omega)
  have i₁ := isFoamIso_interchangeInv (k := k) (n := n) (L ++ [a]) (.merge 1 b) K (.merge c 1)
    (d :: R) (show 1 + b ≤ n by omega) hc
  have α₁ := (pieceCell_interchange_mem (k := k) (n := n) (L ++ [a]) (.split 1 b) K
    (.merge c 1) (d :: R) trivial hc).1
  have q₂ := isSquareMate_interchange_right (k := k) (n := n) (isClosingPiece_unzip 1 b)
    (L ++ [a]) (K ++ [c]) R (u := .split 1 d) trivial trivial (show 1 + b ≤ n by omega)
  have i₂ := isFoamIso_interchangeInv (k := k) (n := n) (L ++ [a]) (.merge 1 b) (K ++ [c])
    (.split 1 d) R (show 1 + b ≤ n by omega) trivial
  have α₂ := (pieceCell_interchange_mem (k := k) (n := n) (L ++ [a]) (.split 1 b) (K ++ [c])
    (.split 1 d) R trivial trivial).1
  have q₃ := isSquareMate_interchange_right (k := k) (n := n) (isClosingPiece_cap a 1)
    L (b :: K) (d :: R) (u := .merge c 1) hc ha trivial
  have i₃ := isFoamIso_interchangeInv (k := k) (n := n) L (.split a 1) (b :: K) (.merge c 1)
    (d :: R) trivial hc
  have α₃ := (pieceCell_interchange_mem (k := k) (n := n) L (.merge a 1) (b :: K) (.merge c 1)
    (d :: R) ha hc).1
  have q₄ := isSquareMate_interchange_right (k := k) (n := n) (isClosingPiece_cap a 1)
    L (b :: (K ++ [c])) R (u := .split 1 d) trivial ha trivial
  have i₄ := isFoamIso_interchangeInv (k := k) (n := n) L (.split a 1) (b :: (K ++ [c]))
    (.split 1 d) R trivial trivial
  have α₄ := (pieceCell_interchange_mem (k := k) (n := n) L (.merge a 1) (b :: (K ++ [c]))
    (.split 1 d) R ha trivial).1
  simp only [Vertex.word, Vertex.input, Vertex.output, List.append_assoc, List.cons_append,
    List.nil_append, Nat.add_comm 1 b, Nat.add_comm 1 d]
    at s₁ t₁ s₀ t₀ s₂ t₂ q₁ i₁ α₁ q₂ i₂ α₂ q₃ i₃ α₃ q₄ i₄ α₄ ⊢
  set o₁ := some (eraseZeros (L ++ a :: (b + 1) :: (K ++ c :: (d + 1) :: R)))
  set o := some (eraseZeros (L ++ (a + 1) :: b :: (K ++ c :: (d + 1) :: R)))
  have gA : wordAct (webAct n) (splitWord (L ++ a :: (b + 1) :: (K ++ [c])) 1 d) o₁ =
      some (eraseZeros (L ++ a :: (b + 1) :: (K ++ c :: 1 :: d :: R))) := by
    simpa [o₁, Nat.add_comm 1 d] using
      wordAct_splitWord (n := n) (L ++ a :: (b + 1) :: (K ++ [c])) 1 d R
  have gB : wordAct (webAct n) (splitWord (L ++ a :: 1 :: b :: (K ++ [c])) 1 d)
      (some (eraseZeros (L ++ a :: 1 :: b :: (K ++ c :: (d + 1) :: R)))) =
      some (eraseZeros (L ++ a :: 1 :: b :: (K ++ c :: 1 :: d :: R))) := by
    simpa [Nat.add_comm 1 d] using
      wordAct_splitWord (n := n) (L ++ a :: 1 :: b :: (K ++ [c])) 1 d R
  have gC : wordAct (webAct n) (splitWord (L ++ (a + 1) :: b :: (K ++ [c])) 1 d) o =
      some (eraseZeros (L ++ (a + 1) :: b :: (K ++ c :: 1 :: d :: R))) := by
    simpa [o, Nat.add_comm 1 d] using
      wordAct_splitWord (n := n) (L ++ (a + 1) :: b :: (K ++ [c])) 1 d R
  have hA : wordAct (webAct n) (mergeWord (L ++ a :: (b + 1) :: K) c 1)
      (some (eraseZeros (L ++ a :: (b + 1) :: (K ++ c :: 1 :: d :: R)))) =
      some (eraseZeros (L ++ a :: (b + 1) :: (K ++ (c + 1) :: d :: R))) := by
    simpa using wordAct_mergeWord (n := n) (L ++ a :: (b + 1) :: K) c 1 (d :: R) hc
  have hB : wordAct (webAct n) (mergeWord (L ++ a :: 1 :: b :: K) c 1)
      (some (eraseZeros (L ++ a :: 1 :: b :: (K ++ c :: 1 :: d :: R)))) =
      some (eraseZeros (L ++ a :: 1 :: b :: (K ++ (c + 1) :: d :: R))) := by
    simpa using wordAct_mergeWord (n := n) (L ++ a :: 1 :: b :: K) c 1 (d :: R) hc
  have hC : wordAct (webAct n) (mergeWord (L ++ (a + 1) :: b :: K) c 1)
      (some (eraseZeros (L ++ (a + 1) :: b :: (K ++ c :: 1 :: d :: R)))) =
      some (eraseZeros (L ++ (a + 1) :: b :: (K ++ (c + 1) :: d :: R))) := by
    simpa using wordAct_mergeWord (n := n) (L ++ (a + 1) :: b :: K) c 1 (d :: R) hc
  have left := IsSquareMate.comp_adjoint s₀ t₀ s₂ t₂ hB hC α₁ α₃ i₁.mem i₃.mem q₁ q₃
  have right := IsSquareMate.comp_adjoint s₁ t₁ s₀ t₀ gB gC α₂ α₄ i₂.mem i₄.mem q₂ q₄
  have S₁ := s₁.comp t₁
  have S₀ := s₀.comp t₀
  have S₂ := s₂.comp t₂
  have n₁ := (i₂.whisk [] _ t₁.act_right rfl rfl).mul
    (i₄.whisk (mergeWord (L ++ [a]) 1 b) [] rfl (by simp) rfl)
  have n₂ := (i₁.whisk [] _ t₀.act_right rfl rfl).mul
    (i₃.whisk (mergeWord (L ++ [a]) 1 b) [] rfl (by simp) rfl)
  have β : _ ∈ foamCells k n (some (eraseZeros (L ++ a :: (b + 1) :: (K ++ c :: 1 :: d :: R))))
      _ _ :=
    mul_mem_cells (whisk_mem (mergeWord L a 1) [] α₁ rfl rfl rfl)
    (whisk_mem [] (splitWord (L ++ [a]) 1 b) α₃ s₀.act_left (by simp) rfl)
  have γ : _ ∈ foamCells k n o₁ _ _ :=
    mul_mem_cells (whisk_mem (mergeWord L a 1) [] α₂ rfl rfl rfl)
    (whisk_mem [] (splitWord (L ++ [a]) 1 b) α₄ s₁.act_left (by simp) rfl)
  simp only [List.append_assoc, List.nil_append, List.append_nil]
    at left right S₁ S₀ S₂ n₁ n₂ β γ
  have whole := IsSquareMate.comp S₁ S₀ gA gC
    (S₃ := mergeWord L a 1 ++ splitWord (L ++ [a]) 1 b)
    (g' := mergeWord (L ++ a :: (b + 1) :: K) c 1) (h' := mergeWord (L ++ (a + 1) :: b :: K) c 1)
    (by simpa only [List.append_assoc] using β) (by simpa only [List.append_assoc] using n₁.mem)
    right left
  have iso := (n₁.whisk (mergeWord (L ++ a :: (b + 1) :: K) c 1) [] rfl rfl rfl).mul
    (n₂.whisk [] _ gC (by simp) rfl)
  -- the exchanges of merges and of splits take place side by side
  have x₂ : FoamEq k n o₁ _ _ _ _ := FoamEq.exchange α₂
    (wordAct_append_of_eq gA s₀.act_left) α₃
  have m₁ : _ ∈ foamCells k n o₁ _ _ :=
    whisk_mem (mergeWord L a 1) (splitWord (L ++ a :: (b + 1) :: (K ++ [c])) 1 d) α₁ gA rfl rfl
  have m₄ : _ ∈ foamCells k n o₁ _ _ :=
    whisk_mem (mergeWord (L ++ (a + 1) :: b :: K) c 1) (splitWord (L ++ [a]) 1 b) α₄ s₁.act_left
      rfl rfl
  simp only [List.append_assoc, List.nil_append, List.append_nil] at whole iso x₂ m₁ m₄
  have e := (FoamEq.mul_left m₁ x₂).mul_right m₄
  have α : _ ∈ foamCells k n o₁ _ _ :=
    mul_mem_cells (whisk_mem [] _ β gA rfl rfl)
    (whisk_mem (mergeWord (L ++ (a + 1) :: b :: K) c 1) [] γ rfl (by simp) rfl)
  simp only [List.append_assoc, List.nil_append, List.append_nil, map_mul, whisk_whisk,
    mul_assoc] at whole e α
  have whole' := whole.congr S₁ (by simpa only [List.append_assoc] using e)
  have res := whole'.isFoamIso_untranspose S₁ S₂ (wordAct_append_of_eq gA hA)
    (wordAct_append_of_eq gC hC)
    (by simpa only [List.append_assoc] using e.mem_cells α)
    (by simpa only [List.append_assoc, map_mul, whisk_whisk, List.nil_append, List.append_nil,
      mul_assoc] using iso)
  simpa [eRung, fRung, placed, whisk_whisk, mul_assoc, Nat.add_comm 1 b] using res

end FoamCat
