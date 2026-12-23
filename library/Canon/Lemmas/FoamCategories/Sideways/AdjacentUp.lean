/-
The sideways crossing of E_i and F_(i+1) is invertible.
-/
import Canon.Lemmas.FoamCategories.Sideways.DistantVertices
import Canon.Lemmas.FoamCategories.Sideways.FoamIso
import Canon.Lemmas.FoamCategories.Sideways.RungAdjoint
import Canon.Lemmas.FoamCategories.Sideways.SquareMoves

/-!
# The sideways crossing of `E_i` and `F_{i+1}`

On three uprights `a`, `b + 1`, `c + 1` the crossing from `E_{i+1} E_i` to `E_i E_{i+1}` is made
of three exchanges and a square, whose mates are three exchanges and a seam crossing of splits.
Its mate for the adjunction of `E_{i+1}` and `F_{i+1}` is therefore invertible.

* `FoamCat.isFoamIso_sideways_up`: the sideways composite of this crossing is invertible.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The sideways crossing from `E_i F_{i+1}` to `F_{i+1} E_i` is invertible. -/
theorem isFoamIso_sideways_up (L : List ℕ) (a b c : ℕ) (R : List ℕ) (ha : a + 1 ≤ n)
    (hb : b + 2 ≤ n) (hc : c + 1 ≤ n) :
    IsFoamIso k n (some (eraseZeros (L ++ [a, b + 1 + 1, c] ++ R)))
      (eRung L a b 1 ++ fRung (L ++ [a]) (b + 1) c 1)
      (fRung (L ++ [a + 1]) b c 1 ++ eRung L a (b + 1) 1)
      (whisk k [] (eRung L a b 1 ++ fRung (L ++ [a]) (b + 1) c 1)
          (placed k [] (L ++ [a + 1] ++ [b]) (.cup 1 c) R [] *
            placed k (mergeWord (L ++ [a + 1] ++ [b]) 1 c) (L ++ [a + 1]) (.zip b 1) (c :: R)
              (splitWord (L ++ [a + 1] ++ [b]) 1 c)) *
        whisk k (fRung (L ++ [a + 1]) b c 1) (fRung (L ++ [a]) (b + 1) c 1)
          (placed k (mergeWord (L ++ [a + 1]) b 1) L
              (.interchangeInv (.merge a 1) (eraseZeros [b]) (.split 1 c)) R
              (splitWord (L ++ [a]) 1 b) *
            placed k [] L (.interchangeInv (.merge a 1) [] (.merge b 1)) (c :: R)
              (splitWord (L ++ [a, 1, b]) 1 c ++ splitWord (L ++ [a]) 1 b) *
            placed k (mergeWord L a 1 ++ mergeWord (L ++ [a, 1]) b 1) (L ++ [a])
              (.interchangeInv (.split 1 b) [] (.split 1 c)) R [] *
            whisk k (mergeWord L a 1) (splitWord (L ++ [a, b + 1]) 1 c)
              (squareToI k (L ++ [a]) 1 1 b (c :: R))) *
        whisk k (fRung (L ++ [a + 1]) b c 1 ++ eRung L a (b + 1) 1) []
          (placed k (mergeWord (L ++ [a]) (b + 1) 1) (L ++ [a] ++ [b + 1]) (.unzip 1 c) R
              (splitWord (L ++ [a]) (b + 1) 1) *
            placed k [] (L ++ [a]) (.cap (b + 1) 1) (c :: R) [])) := by
  have wM : (Vertex.merge a 1).WeakFits n := ha
  have wS : (Vertex.split 1 b).WeakFits n := trivial
  -- the adjunctions at the three columns
  have s₁ := isWebAdjoint_split (k := k) (n := n) (L ++ [a, b + 1]) 1 c R (by omega)
  have t₁ := isWebAdjoint_merge (k := k) (n := n) (L ++ [a]) (b + 1) 1 (c :: R) (by omega)
  have s₀ := isWebAdjoint_split (k := k) (n := n) (L ++ [a, 1, b]) 1 c R (by omega)
  have t₀ := isWebAdjoint_merge (k := k) (n := n) (L ++ [a, 1]) b 1 (c :: R) (by omega)
  have s₂ := isWebAdjoint_split (k := k) (n := n) (L ++ [a + 1, b]) 1 c R (by omega)
  have t₂ := isWebAdjoint_merge (k := k) (n := n) (L ++ [a + 1]) b 1 (c :: R) (by omega)
  -- the four elementary squares
  have q₁ := isSquareMate_interchange_left (k := k) (n := n) (isClosingPiece_unzip 1 c)
    (L ++ [a]) [] R wS trivial (show 1 + c ≤ n by omega)
  have i₁ := isFoamIso_interchange (k := k) (n := n) (L ++ [a]) (.split 1 b) []
    (.merge 1 c) R wS (show 1 + c ≤ n by omega)
  have α₁ := (pieceCell_interchange_mem (k := k) (n := n) (L ++ [a]) (.split 1 b) []
    (.split 1 c) R wS trivial).2
  have q₂ := isSquareMate_squareToI (k := k) (n := n) (L := L ++ [a]) (a := 1) (c := 1) (e := b)
    (R := c :: R) (by omega)
  have i₂ := isFoamIso_assoc (k := k) (n := n) (L ++ [a]) (c :: R) 1 b 1 (by omega)
  have α₂ := squareToI_mem (k := k) (n := n) (L ++ [a]) 1 1 b (c :: R) (by omega)
  have q₃ := isSquareMate_interchange_left (k := k) (n := n) (isClosingPiece_unzip 1 c)
    L [b] R wM trivial (show 1 + c ≤ n by omega)
  have i₃ := isFoamIso_interchange (k := k) (n := n) L (.merge a 1) [b] (.merge 1 c) R wM
    (show 1 + c ≤ n by omega)
  have α₃ := (pieceCell_interchange_mem (k := k) (n := n) L (.merge a 1) [b] (.split 1 c) R wM
    trivial).2
  have q₄ := isSquareMate_interchange_left (k := k) (n := n) (isClosingPiece_cap b 1)
    L [] (c :: R) wM (show b + 1 ≤ n by omega) trivial
  have i₄ := isFoamIso_interchange (k := k) (n := n) L (.merge a 1) [] (.split b 1) (c :: R) wM
    trivial
  have α₄ := (pieceCell_interchange_mem (k := k) (n := n) L (.merge a 1) [] (.merge b 1) (c :: R)
    wM (show b + 1 ≤ n by omega)).2
  simp only [Vertex.word, Vertex.input, Vertex.output, splitLeft, splitRight, squareI, squareN,
    eraseZeros_nil, List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
    Nat.add_comm 1 b, Nat.add_comm 1 c, Nat.add_comm 1 (b + 1)]
    at s₁ t₁ s₀ t₀ s₂ t₂ q₁ i₁ α₁ q₂ i₂ α₂ q₃ i₃ α₃ q₄ i₄ α₄ ⊢
  rw [show b + 1 + 1 = b + 2 from rfl] at *
  set o₁ := some (eraseZeros (L ++ a :: (b + 1) :: (c + 1) :: R))
  set o := some (eraseZeros (L ++ a :: (b + 2) :: c :: R))
  -- the column of the split and that of the merge
  have gA : wordAct (webAct n) (splitWord (L ++ [a]) 1 b) o₁ =
      some (eraseZeros (L ++ a :: 1 :: b :: (c + 1) :: R)) := by
    simpa [o₁, Nat.add_comm 1 b] using
      wordAct_splitWord (n := n) (L ++ [a]) 1 b ((c + 1) :: R)
  have gB : wordAct (webAct n) (splitWord (L ++ [a]) 1 b)
      (some (eraseZeros (L ++ a :: (b + 1) :: 1 :: c :: R))) =
      some (eraseZeros (L ++ a :: 1 :: b :: 1 :: c :: R)) := by
    simpa [Nat.add_comm 1 b] using wordAct_splitWord (n := n) (L ++ [a]) 1 b (1 :: c :: R)
  have gC : wordAct (webAct n) (splitWord (L ++ [a]) 1 (b + 1)) o =
      some (eraseZeros (L ++ a :: 1 :: (b + 1) :: c :: R)) := by
    simpa [o, show 1 + (b + 1) = b + 2 by omega] using
      wordAct_splitWord (n := n) (L ++ [a]) 1 (b + 1) (c :: R)
  have hA : wordAct (webAct n) (mergeWord L a 1)
      (some (eraseZeros (L ++ a :: 1 :: b :: (c + 1) :: R))) =
      some (eraseZeros (L ++ (a + 1) :: b :: (c + 1) :: R)) := by
    simpa using wordAct_mergeWord (n := n) L a 1 (b :: (c + 1) :: R) ha
  have hB : wordAct (webAct n) (mergeWord L a 1)
      (some (eraseZeros (L ++ a :: 1 :: b :: 1 :: c :: R))) =
      some (eraseZeros (L ++ (a + 1) :: b :: 1 :: c :: R)) := by
    simpa using wordAct_mergeWord (n := n) L a 1 (b :: 1 :: c :: R) ha
  have hC : wordAct (webAct n) (mergeWord L a 1)
      (some (eraseZeros (L ++ a :: 1 :: (b + 1) :: c :: R))) =
      some (eraseZeros (L ++ (a + 1) :: (b + 1) :: c :: R)) := by
    simpa using wordAct_mergeWord (n := n) L a 1 ((b + 1) :: c :: R) ha
  -- rungs beside the split, beside the merge, and beside both
  have low := IsSquareMate.comp_adjoint s₁ t₁ s₀ t₀ gB gC α₁ α₂ i₁.mem i₂.mem q₁ q₂
  have high := IsSquareMate.comp_adjoint s₀ t₀ s₂ t₂ hB hC α₃ α₄ i₃.mem i₄.mem q₃ q₄
  have S₁ := s₁.comp t₁
  have S₀ := s₀.comp t₀
  have S₂ := s₂.comp t₂
  have n₁ := (i₁.whisk [] _ t₁.act_right rfl rfl).mul
    (i₂.whisk (mergeWord (L ++ [a, 1, b]) 1 c) [] rfl (by simp) rfl)
  have n₂ := (i₃.whisk [] _ t₀.act_right rfl rfl).mul
    (i₄.whisk (mergeWord (L ++ [a + 1, b]) 1 c) [] rfl (by simp) rfl)
  have β : _ ∈ foamCells k n (some (eraseZeros (L ++ a :: 1 :: b :: (c + 1) :: R))) _ _ :=
    mul_mem_cells (whisk_mem (mergeWord (L ++ [a + 1]) b 1) [] α₃ rfl rfl rfl)
    (whisk_mem [] (splitWord (L ++ [a, 1, b]) 1 c) α₄ s₀.act_left (by simp) rfl)
  have γ : _ ∈ foamCells k n o₁ _ _ :=
    mul_mem_cells (whisk_mem (mergeWord (L ++ [a, 1]) b 1) [] α₁ rfl rfl rfl)
    (whisk_mem [] (splitWord (L ++ [a, b + 1]) 1 c) α₂ s₁.act_left (by simp) rfl)
  simp only [List.append_assoc, List.nil_append, List.append_nil]
    at low high S₁ S₀ S₂ n₁ n₂ β γ
  have whole := IsSquareMate.comp S₁ S₀ gA gC
    (S₃ := mergeWord (L ++ [a + 1]) b 1 ++ splitWord (L ++ [a + 1, b]) 1 c)
    (g' := mergeWord L a 1) (h' := mergeWord L a 1)
    (by simpa only [List.append_assoc] using β) (by simpa only [List.append_assoc] using n₁.mem)
    low high
  have iso := (n₁.whisk (mergeWord L a 1) [] rfl rfl rfl).mul
    (n₂.whisk [] _ gC (by simp) rfl)
  have α : _ ∈ foamCells k n o₁ _ _ :=
    mul_mem_cells (whisk_mem [] _ β gA rfl rfl)
    (whisk_mem (mergeWord L a 1) [] γ rfl (by simp) rfl)
  simp only [List.append_assoc, List.nil_append, List.append_nil]
    at whole iso α
  have res := whole.isFoamIso_untranspose S₁ S₂ (wordAct_append_of_eq gA hA)
    (wordAct_append_of_eq gC hC) (by simpa only [List.append_assoc] using α)
    (by simpa only [List.append_assoc] using iso)
  simpa [eRung, fRung, placed, whisk_whisk, mul_assoc] using res

end FoamCat
