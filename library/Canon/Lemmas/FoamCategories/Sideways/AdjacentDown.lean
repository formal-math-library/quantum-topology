/-
The sideways crossing of E_(i+1) and F_i is invertible.
-/
import Canon.Lemmas.FoamCategories.Sideways.DistantVertices
import Canon.Lemmas.FoamCategories.Sideways.FoamIso
import Canon.Lemmas.FoamCategories.Sideways.RungAdjoint
import Canon.Lemmas.FoamCategories.Sideways.SquareMoves

/-!
# The sideways crossing of `E_{i+1}` and `F_i`

On three uprights `a`, `b + 1`, `c + 1` the crossing from `E_i E_{i+1}` to `E_{i+1} E_i` is made
of a square and three exchanges, whose mates are a seam crossing of merges and three exchanges.
Its mate for the adjunction of `E_i` and `F_i` is therefore invertible.

* `FoamCat.isFoamIso_sideways_down`: the sideways composite of this crossing is invertible.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The sideways crossing from `E_{i+1} F_i` to `F_i E_{i+1}` is invertible. -/
theorem isFoamIso_sideways_down (L : List ℕ) (a b c : ℕ) (R : List ℕ) (ha : a + 1 ≤ n)
    (hb : b + 2 ≤ n) :
    IsFoamIso k n (some (eraseZeros (L ++ [a + 1, b, c + 1] ++ R)))
      (eRung (L ++ [a]) (b + 1) c 1 ++ fRung L a b 1)
      (fRung L a (b + 1) 1 ++ eRung (L ++ [a + 1]) b c 1)
      (whisk k [] (eRung (L ++ [a]) (b + 1) c 1 ++ fRung L a b 1)
          (placed k [] (L ++ [a]) (.cup 1 (b + 1)) (c :: R) [] *
            placed k (mergeWord (L ++ [a]) 1 (b + 1)) L (.zip a 1) ((b + 1) :: c :: R)
              (splitWord (L ++ [a]) 1 (b + 1))) *
        whisk k (fRung L a (b + 1) 1) (fRung L a b 1)
          (whisk k (mergeWord L a 1) (splitWord (L ++ [a, b + 1]) 1 c)
              (squareToN k (L ++ [a]) 1 1 b (c :: R)) *
            placed k (mergeWord L a 1 ++ mergeWord (L ++ [a, 1]) b 1) (L ++ [a])
              (.interchange (.split 1 b) [] (.split 1 c)) R [] *
            placed k [] L (.interchange (.merge a 1) [] (.merge b 1)) (c :: R)
              (splitWord (L ++ [a, 1, b]) 1 c ++ splitWord (L ++ [a]) 1 b) *
            placed k (mergeWord (L ++ [a + 1]) b 1) L
              (.interchange (.merge a 1) (eraseZeros [b]) (.split 1 c)) R
              (splitWord (L ++ [a]) 1 b)) *
        whisk k (fRung L a (b + 1) 1 ++ eRung (L ++ [a + 1]) b c 1) []
          (placed k (mergeWord L a 1) (L ++ [a]) (.unzip 1 b) ((c + 1) :: R) (splitWord L a 1) *
            placed k [] L (.cap a 1) (b :: (c + 1) :: R) [])) := by
  -- the adjunctions at the three columns
  have s₁ := isWebAdjoint_split (k := k) (n := n) (L ++ [a]) 1 b ((c + 1) :: R) (by omega)
  have t₁ := isWebAdjoint_merge (k := k) (n := n) L a 1 (b :: (c + 1) :: R) ha
  have s₀ := isWebAdjoint_split (k := k) (n := n) (L ++ [a]) 1 b (1 :: c :: R) (by omega)
  have t₀ := isWebAdjoint_merge (k := k) (n := n) L a 1 (b :: 1 :: c :: R) ha
  have s₂ := isWebAdjoint_split (k := k) (n := n) (L ++ [a]) 1 (b + 1) (c :: R) (by omega)
  have t₂ := isWebAdjoint_merge (k := k) (n := n) L a 1 ((b + 1) :: c :: R) ha
  -- the four elementary squares
  have q₁ := isSquareMate_squareToN (k := k) (n := n) (L := L ++ [a]) (a := 1) (c := 1) (e := b)
    (R := c :: R) (by omega)
  have i₁ := isFoamIso_mergeCoassoc (k := k) (n := n) (L ++ [a]) (c :: R) 1 b 1 (by omega)
  have α₁ := squareToN_mem (k := k) (n := n) (L ++ [a]) 1 1 b (c :: R) (by omega)
  have q₂ := isSquareMate_interchange_right (k := k) (n := n) (isClosingPiece_unzip 1 b)
    (L ++ [a]) [] R (u := .split 1 c) trivial trivial (show 1 + b ≤ n by omega)
  have i₂ := isFoamIso_interchangeInv (k := k) (n := n) (L ++ [a]) (.merge 1 b) []
    (.split 1 c) R (show 1 + b ≤ n by omega) trivial
  have α₂ := (pieceCell_interchange_mem (k := k) (n := n) (L ++ [a]) (.split 1 b) []
    (.split 1 c) R trivial trivial).1
  have q₃ := isSquareMate_interchange_right (k := k) (n := n) (isClosingPiece_cap a 1)
    L [] (c :: R) (u := .merge b 1) (show b + 1 ≤ n by omega) ha trivial
  have i₃ := isFoamIso_interchangeInv (k := k) (n := n) L (.split a 1) [] (.merge b 1) (c :: R)
    trivial (show b + 1 ≤ n by omega)
  have α₃ := (pieceCell_interchange_mem (k := k) (n := n) L (.merge a 1) [] (.merge b 1) (c :: R)
    ha (show b + 1 ≤ n by omega)).1
  have q₄ := isSquareMate_interchange_right (k := k) (n := n) (isClosingPiece_cap a 1)
    L [b] R (u := .split 1 c) trivial ha trivial
  have i₄ := isFoamIso_interchangeInv (k := k) (n := n) L (.split a 1) [b] (.split 1 c) R
    trivial trivial
  have α₄ := (pieceCell_interchange_mem (k := k) (n := n) L (.merge a 1) [b] (.split 1 c) R ha
    trivial).1
  simp only [Vertex.word, Vertex.input, Vertex.output, mergeLeft, mergeRight, squareI, squareN,
    eraseZeros_nil, List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
    Nat.add_comm 1 b, Nat.add_comm 1 c, Nat.add_comm 1 (b + 1)]
    at s₁ t₁ s₀ t₀ s₂ t₂ q₁ i₁ α₁ q₂ i₂ α₂ q₃ i₃ α₃ q₄ i₄ α₄ ⊢
  rw [show b + 1 + 1 = b + 2 from rfl] at *
  set o₁ := some (eraseZeros (L ++ a :: (b + 1) :: (c + 1) :: R))
  set o := some (eraseZeros (L ++ (a + 1) :: b :: (c + 1) :: R))
  have gA : wordAct (webAct n) (splitWord (L ++ [a, b + 1]) 1 c) o₁ =
      some (eraseZeros (L ++ a :: (b + 1) :: 1 :: c :: R)) := by
    simpa [o₁, Nat.add_comm 1 c] using wordAct_splitWord (n := n) (L ++ [a, b + 1]) 1 c R
  have gB : wordAct (webAct n) (splitWord (L ++ [a, 1, b]) 1 c)
      (some (eraseZeros (L ++ a :: 1 :: b :: (c + 1) :: R))) =
      some (eraseZeros (L ++ a :: 1 :: b :: 1 :: c :: R)) := by
    simpa [Nat.add_comm 1 c] using wordAct_splitWord (n := n) (L ++ [a, 1, b]) 1 c R
  have gC : wordAct (webAct n) (splitWord (L ++ [a + 1, b]) 1 c) o =
      some (eraseZeros (L ++ (a + 1) :: b :: 1 :: c :: R)) := by
    simpa [o, Nat.add_comm 1 c] using wordAct_splitWord (n := n) (L ++ [a + 1, b]) 1 c R
  have hA : wordAct (webAct n) (mergeWord (L ++ [a]) (b + 1) 1)
      (some (eraseZeros (L ++ a :: (b + 1) :: 1 :: c :: R))) =
      some (eraseZeros (L ++ a :: (b + 2) :: c :: R)) := by
    simpa using wordAct_mergeWord (n := n) (L ++ [a]) (b + 1) 1 (c :: R) (by omega)
  have hB : wordAct (webAct n) (mergeWord (L ++ [a, 1]) b 1)
      (some (eraseZeros (L ++ a :: 1 :: b :: 1 :: c :: R))) =
      some (eraseZeros (L ++ a :: 1 :: (b + 1) :: c :: R)) := by
    simpa using wordAct_mergeWord (n := n) (L ++ [a, 1]) b 1 (c :: R) (by omega)
  have hC : wordAct (webAct n) (mergeWord (L ++ [a + 1]) b 1)
      (some (eraseZeros (L ++ (a + 1) :: b :: 1 :: c :: R))) =
      some (eraseZeros (L ++ (a + 1) :: (b + 1) :: c :: R)) := by
    simpa using wordAct_mergeWord (n := n) (L ++ [a + 1]) b 1 (c :: R) (by omega)
  have left := IsSquareMate.comp_adjoint s₀ t₀ s₂ t₂ hB hC α₁ α₃ i₁.mem i₃.mem q₁ q₃
  have right := IsSquareMate.comp_adjoint s₁ t₁ s₀ t₀ gB gC α₂ α₄ i₂.mem i₄.mem q₂ q₄
  have S₁ := s₁.comp t₁
  have S₀ := s₀.comp t₀
  have S₂ := s₂.comp t₂
  have n₁ := (i₂.whisk [] _ t₁.act_right rfl rfl).mul
    (i₄.whisk (mergeWord (L ++ [a]) 1 b) [] rfl (by simp) rfl)
  have n₂ := (i₁.whisk [] _ t₀.act_right rfl rfl).mul
    (i₃.whisk (mergeWord (L ++ [a]) 1 (b + 1)) [] rfl (by simp) rfl)
  have β : _ ∈ foamCells k n (some (eraseZeros (L ++ a :: (b + 1) :: 1 :: c :: R))) _ _ :=
    mul_mem_cells (whisk_mem (mergeWord L a 1) [] α₁ rfl rfl rfl)
    (whisk_mem [] (splitWord (L ++ [a]) 1 b) α₃ s₀.act_left (by simp) rfl)
  have γ : _ ∈ foamCells k n o₁ _ _ :=
    mul_mem_cells (whisk_mem (mergeWord L a 1) [] α₂ rfl rfl rfl)
    (whisk_mem [] (splitWord (L ++ [a]) 1 b) α₄ s₁.act_left (by simp) rfl)
  simp only [List.append_assoc, List.nil_append, List.append_nil]
    at left right S₁ S₀ S₂ n₁ n₂ β γ
  have whole := IsSquareMate.comp S₁ S₀ gA gC
    (S₃ := mergeWord L a 1 ++ splitWord (L ++ [a]) 1 (b + 1))
    (g' := mergeWord (L ++ [a]) (b + 1) 1) (h' := mergeWord (L ++ [a + 1]) b 1)
    (by simpa only [List.append_assoc] using β) (by simpa only [List.append_assoc] using n₁.mem)
    right left
  have iso := (n₁.whisk (mergeWord (L ++ [a]) (b + 1) 1) [] rfl rfl rfl).mul
    (n₂.whisk [] _ gC (by simp) rfl)
  -- the exchanges of merges and of splits take place side by side
  have x₂ : FoamEq k n o₁ _ _ _ _ := FoamEq.exchange α₂
    (wordAct_append_of_eq gA s₀.act_left) α₃
  have m₁ : _ ∈ foamCells k n o₁ _ _ :=
    whisk_mem (mergeWord L a 1) (splitWord (L ++ [a, b + 1]) 1 c) α₁ gA rfl rfl
  have m₄ : _ ∈ foamCells k n o₁ _ _ :=
    whisk_mem (mergeWord (L ++ [a + 1]) b 1) (splitWord (L ++ [a]) 1 b) α₄ s₁.act_left rfl rfl
  simp only [List.append_assoc, List.nil_append, List.append_nil] at whole iso x₂ m₁ m₄
  have e := (FoamEq.mul_left m₁ x₂).mul_right m₄
  have α : _ ∈ foamCells k n o₁ _ _ :=
    mul_mem_cells (whisk_mem [] _ β gA rfl rfl)
    (whisk_mem (mergeWord (L ++ [a + 1]) b 1) [] γ rfl (by simp) rfl)
  simp only [List.append_assoc, List.nil_append, List.append_nil, map_mul, whisk_whisk,
    mul_assoc] at whole e α
  have whole' := whole.congr S₁ (by simpa only [List.append_assoc] using e)
  have res := whole'.isFoamIso_untranspose S₁ S₂ (wordAct_append_of_eq gA hA)
    (wordAct_append_of_eq gC hC)
    (by simpa only [List.append_assoc] using e.mem_cells α)
    (by simpa only [List.append_assoc, map_mul, whisk_whisk, List.nil_append, List.append_nil,
      mul_assoc] using iso)
  simpa [eRung, fRung, placed, whisk_whisk, mul_assoc, Nat.add_comm 1 b,
    Nat.add_comm 1 (b + 1)] using res

end FoamCat
