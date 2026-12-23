/-
The square and the exchanges of heights of the mixed crossings: dots and the double crossing.
-/
import Canon.Lemmas.FoamCategories.FoamCalculus.Blister
import Canon.Lemmas.FoamCategories.FoamCalculus.Passing
import Canon.Lemmas.FoamCategories.FoamKLR.Braid.Crossings

/-!
# Dots and the double crossing of two rungs of neighbouring colours

The uprights carry `a`, `b + 1` and `c + 1`; the rung `i` joins the first two and the rung
`i + 1` the last two. A crossing is a square on the middle upright and exchanges of heights.

* `FoamCat.squareDotI_mul_upExchanges`, `FoamCat.upDot_mul_upSquare` and their reverses: dots
  slide through both parts.
* `FoamCat.upSquare_exchanges_mul`, `FoamCat.downExchanges_square_mul`: the double crossings are
  the difference of the two dots.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

section Webs

variable (L : List ℕ) (a b c : ℕ) (R : List ℕ)

/-- The webs of `E_i E_{i+1}` around the square on the middle upright. -/
theorem upWeb_eq :
    upWeb L a b c =
      mergeWord L a 1 ++ squareI (L ++ [a]) 1 1 b ++ splitWord (L ++ [a, b + 1]) 1 c := by
  simp [upWeb, eRung, squareI, Nat.add_comm 1 b]

/-- The labels after the split on the right upright. -/
theorem wordAct_split_c :
    wordAct (webAct n) (splitWord (L ++ [a, b + 1]) 1 c)
        (some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R))) =
      some (eraseZeros (L ++ [a, b + 1, 1, c] ++ R)) :=
  wordAct_squareBase.trans (by simp [Nat.add_comm 1 b])

end Webs

variable {L : List ℕ} {a b c : ℕ} {R : List ℕ}

/-- The exchanges after and before the square are inverse on the square web. -/
theorem upExchanges_mul_downExchanges (ha : a + 1 ≤ n) (hb : b + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R))) (upSquareWeb L a b c)
      (upSquareWeb L a b c) (upExchanges k L a b c R * downExchanges k L a b c R) 1 := by
  obtain ⟨f₁, g₁⟩ := exchangeSplits_mem (k := k) (n := n) (L := L) (a := a) (b := b) (c := c)
    (R := R)
  obtain ⟨f₂, g₂⟩ := exchangeMerges_mem (k := k) (L := L) (c := c) (R := R) ha hb
  have i₁ := ((pieceCell_interchange_mul (k := k) (n := n) (L ++ [a]) (.split 1 b) [] (.split 1 c) R
    trivial trivial).1).whisk (mergeWord L a 1 ++ mergeWord (L ++ [a, 1]) b 1) []
    (o := some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R)))
    (by simp [Vertex.input, Nat.add_comm 1 b, Nat.add_comm 1 c])
    (X := upSquareWeb L a b c) (Y := upSquareWeb L a b c)
    (by simp [Vertex.word, Vertex.input, upSquareWeb, squareN, Nat.add_comm 1 b])
    (by simp [Vertex.word, Vertex.input, upSquareWeb, squareN, Nat.add_comm 1 b])
  have i₂ := ((pieceCell_interchange_mul (k := k) (n := n) L (.merge a 1) [] (.merge b 1) (c :: R)
    ha hb).1).whisk [] (splitWord (L ++ [a, 1, b]) 1 c ++ splitWord (L ++ [a]) 1 b)
    (o := some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R)))
    (wordAct_exchangedSplits.trans (by simp [Vertex.input]))
    (X := splitsExchangedWeb L a b c) (Y := splitsExchangedWeb L a b c)
    (by simp [Vertex.word, Vertex.input, splitsExchangedWeb])
    (by simp [Vertex.word, Vertex.input, splitsExchangedWeb])
  have i₃ := ((pieceCell_interchange_mul (k := k) (n := n) L (.merge a 1) [b] (.split 1 c) R
    ha trivial).1).whisk (mergeWord (L ++ [a + 1]) b 1) (splitWord (L ++ [a]) 1 b)
    (o := some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R)))
    (wordAct_lowerSplit.trans (by simp [Vertex.input, Nat.add_comm 1 c]))
    (X := mergesExchangedWeb L a b c) (Y := mergesExchangedWeb L a b c)
    (by simp [Vertex.word, Vertex.input, mergesExchangedWeb])
    (by simp [Vertex.word, Vertex.input, mergesExchangedWeb])
  simp only [map_mul, map_one, eraseZeros_nil] at i₁ i₂ i₃
  have h := FoamEq.mul_nested (mul_mem_cells f₁ f₂) (mul_mem_cells g₂ g₁)
    (FoamEq.mul_nested f₁ g₁ i₁ i₂) i₃
  simpa [upExchanges, downExchanges, placed, mul_assoc] using h

section Dots

variable (k) (L a b c R)

/-- The dot on the rung `i` of `E_i E_{i+1}`. -/
noncomputable def upDotI : FoamCell k :=
  whisk k (mergeWord L a 1) (squareI (L ++ [a]) 1 1 b ++ splitWord (L ++ [a, b + 1]) 1 c)
    (pieceCell k (L ++ [a]) (.dot 1 0) ((b + 1) :: c :: R))

/-- The dot on the rung `i + 1` of `E_i E_{i+1}`. -/
noncomputable def upDotJ : FoamCell k :=
  whisk k (mergeWord L a 1 ++ squareI (L ++ [a]) 1 1 b) (splitWord (L ++ [a, b + 1]) 1 c)
    (pieceCell k (L ++ [a, b + 1]) (.dot 1 0) (c :: R))

/-- The dot on the rung `i` of `E_{i+1} E_i`. -/
noncomputable def downDotI : FoamCell k :=
  whisk k (eRung (L ++ [a + 1]) b c 1 ++ mergeWord L a 1) (splitWord (L ++ [a]) 1 b)
    (pieceCell k (L ++ [a]) (.dot 1 0) (b :: (c + 1) :: R))

/-- The dot on the rung `i + 1` of `E_{i+1} E_i`. -/
noncomputable def downDotJ : FoamCell k :=
  whisk k (mergeWord (L ++ [a + 1]) b 1) (splitWord (L ++ [a + 1, b]) 1 c ++ eRung L a b 1)
    (pieceCell k (L ++ [a + 1, b]) (.dot 1 0) (c :: R))

/-- The dot on the rung `i` on the square web. -/
noncomputable def squareDotI : FoamCell k :=
  whisk k (mergeWord L a 1) (squareN (L ++ [a]) 1 1 b ++ splitWord (L ++ [a, b + 1]) 1 c)
    (pieceCell k (L ++ [a]) (.dot 1 0) ((b + 1) :: c :: R))

/-- The dot on the rung `i + 1` on the square web. -/
noncomputable def squareDotJ : FoamCell k :=
  whisk k (mergeWord L a 1 ++ squareN (L ++ [a]) 1 1 b) (splitWord (L ++ [a, b + 1]) 1 c)
    (pieceCell k (L ++ [a, b + 1]) (.dot 1 0) (c :: R))

variable {k L a b c R}

/-- The dots slide through the seam crossing. -/
theorem upDot_mul_upSquare (h : b + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R))) (upWeb L a b c)
        (upSquareWeb L a b c)
        (upDotI k L a b c R * whisk k (mergeWord L a 1) (splitWord (L ++ [a, b + 1]) 1 c)
          (squareToN k (L ++ [a]) 1 1 b (c :: R)))
        (whisk k (mergeWord L a 1) (splitWord (L ++ [a, b + 1]) 1 c)
          (squareToN k (L ++ [a]) 1 1 b (c :: R)) * squareDotI k L a b c R) ∧
      FoamEq k n (some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R))) (upWeb L a b c)
        (upSquareWeb L a b c)
        (upDotJ k L a b c R * whisk k (mergeWord L a 1) (splitWord (L ++ [a, b + 1]) 1 c)
          (squareToN k (L ++ [a]) 1 1 b (c :: R)))
        (whisk k (mergeWord L a 1) (splitWord (L ++ [a, b + 1]) 1 c)
          (squareToN k (L ++ [a]) 1 1 b (c :: R)) * squareDotJ k L a b c R) := by
  have hsq := squareToN_mem (k := k) (n := n) (L ++ [a]) 1 1 b (c :: R) (by omega)
  have hS : wordAct (webAct n) (splitWord (L ++ [a, b + 1]) 1 c)
      (some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R))) =
      some (eraseZeros ((L ++ [a]) ++ [1 + b, 1] ++ c :: R)) :=
    (wordAct_split_c L a b c R).trans (by simp [Nat.add_comm 1 b])
  have hI : wordAct (webAct n) (squareI (L ++ [a]) 1 1 b)
      (some (eraseZeros ((L ++ [a]) ++ [1 + b, 1] ++ c :: R))) =
      some (eraseZeros ((L ++ [a]) ++ [1] ++ (b + 1) :: c :: R)) := by
    rw [squareI, wordAct_append, wordAct_mergeWord' (L ++ [a]) (1 + b) 1 (c :: R) rfl (by omega),
      wordAct_splitWord' (L ++ [a]) 1 (1 + b) (c :: R) (by simp [Nat.add_comm, Nat.add_left_comm])]
    simp [Nat.add_comm 1 b]
  simp only [upDotI, upDotJ]
  exact ⟨FoamEq.pass_above _ _ hsq (pieceCell_dot_mem (L ++ [a]) 1 0 ((b + 1) :: c :: R)) hI hS
      (upWeb_eq L a b c).symm rfl,
    FoamEq.pass_below _ _ hsq
      (by simpa [Nat.add_comm 1 b] using
        pieceCell_dot_mem (k := k) (n := n) (L ++ [a, b + 1]) 1 0 (c :: R))
      hS (upWeb_eq L a b c).symm rfl⟩

/-- The dot on the rung `i + 1` slides through the exchanges. -/
theorem squareDotJ_mul_upExchanges (ha : a + 1 ≤ n) (hb : b + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R))) (upSquareWeb L a b c)
      (downWeb L a b c) (squareDotJ k L a b c R * upExchanges k L a b c R)
      (upExchanges k L a b c R * downDotJ k L a b c R) := by
  have f₁ := (exchangeSplits_mem (k := k) (n := n) (L := L) (a := a) (b := b) (c := c) (R := R)).1
  have f₂ := (exchangeMerges_mem (k := k) (L := L) (c := c) (R := R) ha hb).1
  have f₃ := (exchangeMergeSplit_mem (k := k) (L := L) (b := b) (c := c) (R := R) ha).1
  have hsplit := wordAct_exchangedSplits (n := n) (L := L) (a := a) (b := b) (c := c) (R := R)
  -- the first exchange
  have s₁ := (dot_past_vertexWord (k := k) (L ++ [a]) (.split 1 b) [] 1 0 (c :: R)
    (n := n) trivial).whisk (o := some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R)))
    (mergeWord L a 1 ++ mergeWord (L ++ [a, 1]) b 1) (splitWord (L ++ [a, b + 1]) 1 c)
    (X := upSquareWeb L a b c) (Y := upSquareWeb L a b c)
    ((wordAct_split_c L a b c R).trans (by simp [Vertex.input, Nat.add_comm]))
    (by simp [upSquareWeb, squareN, Vertex.word]) (by simp [upSquareWeb, squareN, Vertex.word])
  have p₁ := FoamEq.pass_above (k := k) (o := some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R)))
    (mergeWord L a 1 ++ mergeWord (L ++ [a, 1]) b 1) []
    (pieceCell_interchange_mem (k := k) (n := n) (L ++ [a]) (.split 1 b) [] (.split 1 c) R
      trivial trivial).1 (pieceCell_dot_mem (L ++ [a, 1, b]) 1 0 (c :: R))
    (x := upSquareWeb L a b c) (y := splitsExchangedWeb L a b c)
    ((wordAct_append_of_eq (b := some (eraseZeros (L ++ [a, b + 1, 1, c] ++ R)))
      ((Vertex.WeakFits.act (v := .split 1 c) trivial (L ++ [a] ++ [1 + b] ++ []) R).trans
        (by simp [Vertex.output, Nat.add_comm]))
      (wordAct_splitWord' (L ++ [a]) 1 b (1 :: c :: R) (by simp [Nat.add_comm]))).trans
      (by simp)) (by simp [Vertex.input, Nat.add_comm])
    (by simp [upSquareWeb, squareN, Vertex.word, Vertex.input, Nat.add_comm 1 b])
    (by simp [splitsExchangedWeb, Vertex.word, Vertex.output])
  -- the second exchange
  have p₂ := FoamEq.pass_below (k := k) (o := some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R))) []
    (splitWord (L ++ [a, 1, b]) 1 c ++ splitWord (L ++ [a]) 1 b)
    (pieceCell_interchange_mem (k := k) (n := n) L (.merge a 1) [] (.merge b 1) (c :: R) ha hb).1
    (D := pieceCell k (L ++ [a, 1, b]) (.dot 1 0) (c :: R))
    (by simpa [Vertex.input] using
      pieceCell_dot_mem (k := k) (n := n) (L ++ [a, 1, b]) 1 0 (c :: R))
    (x := splitsExchangedWeb L a b c) (y := mergesExchangedWeb L a b c)
    (hsplit.trans (by simp [Vertex.input]))
    (by simp [splitsExchangedWeb, Vertex.word, Vertex.input])
    (by simp [mergesExchangedWeb, Vertex.word, Vertex.output])
  -- the third exchange
  have s₃ := (dot_past_vertexWord (k := k) L (.merge a 1) [b] 1 0 (c :: R) (n := n) ha).whisk
    (o := some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R)))
    (mergeWord (L ++ [a + 1]) b 1) (splitWord (L ++ [a, 1, b]) 1 c ++ splitWord (L ++ [a]) 1 b)
    (X := mergesExchangedWeb L a b c) (Y := mergesExchangedWeb L a b c)
    (hsplit.trans (by simp [Vertex.input])) (by simp [mergesExchangedWeb, Vertex.word])
    (by simp [mergesExchangedWeb, Vertex.word])
  have p₃ := FoamEq.pass_above (k := k) (o := some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R)))
    (mergeWord (L ++ [a + 1]) b 1) (splitWord (L ++ [a]) 1 b)
    (pieceCell_interchange_mem (k := k) (n := n) L (.merge a 1) [b] (.split 1 c) R ha trivial).1
    (pieceCell_dot_mem (L ++ [a + 1, b]) 1 0 (c :: R))
    (x := mergesExchangedWeb L a b c) (y := downWeb L a b c)
    ((wordAct_append_of_eq (Vertex.WeakFits.act (v := .split 1 c) trivial
      (L ++ [a, 1] ++ [b]) R)
      (wordAct_mergeWord' L a 1 (b :: 1 :: c :: R) (by simp [Vertex.output]) ha)).trans (by simp))
    (wordAct_lowerSplit.trans (by simp [Vertex.input, Nat.add_comm]))
    (by simp [mergesExchangedWeb, Vertex.word, Vertex.input])
    (by simp [downWeb, eRung, Vertex.word, Vertex.output])
  simp only [squareDotJ, downDotJ, upExchanges, placed, eraseZeros_nil, squareN, eRung, whisk_whisk,
    Vertex.word, Vertex.input, Vertex.output, List.append_nil, List.nil_append, List.append_assoc,
    List.cons_append, Nat.add_comm 1 b] at s₁ p₁ p₂ s₃ p₃ f₁ f₂ f₃ ⊢
  exact FoamEq.pass_mul (mul_mem_cells f₁ f₂) f₃
    (FoamEq.pass_mul f₁ f₂ ((s₁.mul_right f₁).trans p₁) p₂) ((s₃.mul_right f₃).trans p₃)

/-- The dot on the rung `i` slides through the exchanges. -/
theorem squareDotI_mul_upExchanges (ha : a + 1 ≤ n) (hb : b + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R))) (upSquareWeb L a b c)
      (downWeb L a b c) (squareDotI k L a b c R * upExchanges k L a b c R)
      (upExchanges k L a b c R * downDotI k L a b c R) := by
  have f₁ := (exchangeSplits_mem (k := k) (n := n) (L := L) (a := a) (b := b) (c := c) (R := R)).1
  have f₂ := (exchangeMerges_mem (k := k) (L := L) (c := c) (R := R) ha hb).1
  have f₃ := (exchangeMergeSplit_mem (k := k) (L := L) (b := b) (c := c) (R := R) ha).1
  have hsplit := wordAct_exchangedSplits (n := n) (L := L) (a := a) (b := b) (c := c) (R := R)
  have hsq : wordAct (webAct n) (splitWord (L ++ [a]) 1 b ++ splitWord (L ++ [a, b + 1]) 1 c)
      (some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R))) =
      some (eraseZeros (L ++ [a, 1, b, 1, c] ++ R)) :=
    wordAct_append_of_eq (wordAct_split_c L a b c R)
      ((wordAct_splitWord' (L ++ [a]) 1 b (1 :: c :: R) (by simp [Nat.add_comm])).trans (by simp))
  -- the first exchange
  have s₁ := (dot_past_vertexWord_right (k := k) (L ++ [a]) (.merge b 1) [] 1 0 (c :: R)
    (n := n) hb).symm.whisk (o := some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R)))
    (mergeWord L a 1) (splitWord (L ++ [a]) 1 b ++ splitWord (L ++ [a, b + 1]) 1 c)
    (X := upSquareWeb L a b c) (Y := upSquareWeb L a b c)
    (hsq.trans (by simp [Vertex.input]))
    (by simp [upSquareWeb, squareN, Vertex.word]) (by simp [upSquareWeb, squareN, Vertex.word])
  have p₁ := FoamEq.pass_above (k := k) (o := some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R)))
    (mergeWord L a 1 ++ mergeWord (L ++ [a, 1]) b 1) []
    (pieceCell_interchange_mem (k := k) (n := n) (L ++ [a]) (.split 1 b) [] (.split 1 c) R
      trivial trivial).1 (pieceCell_dot_mem (L ++ [a]) 1 0 (b :: 1 :: c :: R))
    (x := upSquareWeb L a b c) (y := splitsExchangedWeb L a b c)
    ((wordAct_append_of_eq (b := some (eraseZeros (L ++ [a, b + 1, 1, c] ++ R)))
      ((Vertex.WeakFits.act (v := .split 1 c) trivial (L ++ [a] ++ [1 + b] ++ []) R).trans
        (by simp [Vertex.output, Nat.add_comm]))
      (wordAct_splitWord' (L ++ [a]) 1 b (1 :: c :: R) (by simp [Nat.add_comm]))).trans
      (by simp)) (by simp [Vertex.input, Nat.add_comm])
    (by simp [upSquareWeb, squareN, Vertex.word, Vertex.input, Nat.add_comm 1 b])
    (by simp [splitsExchangedWeb, Vertex.word, Vertex.output])
  -- the second exchange
  have p₂ := FoamEq.pass_below (k := k) (o := some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R))) []
    (splitWord (L ++ [a, 1, b]) 1 c ++ splitWord (L ++ [a]) 1 b)
    (pieceCell_interchange_mem (k := k) (n := n) L (.merge a 1) [] (.merge b 1) (c :: R) ha hb).1
    (D := pieceCell k (L ++ [a]) (.dot 1 0) (b :: 1 :: c :: R))
    (by simpa [Vertex.input] using
      pieceCell_dot_mem (k := k) (n := n) (L ++ [a]) 1 0 (b :: 1 :: c :: R))
    (x := splitsExchangedWeb L a b c) (y := mergesExchangedWeb L a b c)
    (hsplit.trans (by simp [Vertex.input]))
    (by simp [splitsExchangedWeb, Vertex.word, Vertex.input])
    (by simp [mergesExchangedWeb, Vertex.word, Vertex.output])
  -- the third exchange
  have s₃ := (dot_past_vertexWord_right (k := k) (L ++ [a]) (.split 1 c) [b] 1 0 R
    (n := n) trivial).symm.whisk (o := some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R)))
    (mergeWord (L ++ [a + 1]) b 1 ++ mergeWord L a 1) (splitWord (L ++ [a]) 1 b)
    (X := mergesExchangedWeb L a b c) (Y := mergesExchangedWeb L a b c)
    (wordAct_lowerSplit.trans (by simp [Vertex.input, Nat.add_comm]))
    (by simp [mergesExchangedWeb, Vertex.word]) (by simp [mergesExchangedWeb, Vertex.word])
  have p₃ := FoamEq.pass_below (k := k) (o := some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R)))
    (mergeWord (L ++ [a + 1]) b 1) (splitWord (L ++ [a]) 1 b)
    (pieceCell_interchange_mem (k := k) (n := n) L (.merge a 1) [b] (.split 1 c) R ha trivial).1
    (D := pieceCell k (L ++ [a]) (.dot 1 0) (b :: (c + 1) :: R))
    (by simpa [Vertex.input, Nat.add_comm 1 c] using
      pieceCell_dot_mem (k := k) (n := n) (L ++ [a]) 1 0 (b :: (c + 1) :: R))
    (x := mergesExchangedWeb L a b c) (y := downWeb L a b c)
    (wordAct_lowerSplit.trans (by simp [Vertex.input, Nat.add_comm]))
    (by simp [mergesExchangedWeb, Vertex.word, Vertex.input])
    (by simp [downWeb, eRung, Vertex.word, Vertex.output])
  simp only [squareDotI, downDotI, upExchanges, placed, eraseZeros_nil, squareN, eRung, whisk_whisk,
    Vertex.word, Vertex.input, Vertex.output, List.append_nil, List.nil_append, List.append_assoc,
    List.cons_append, Nat.add_comm 1 b, Nat.add_comm 1 c]
    at s₁ p₁ p₂ s₃ p₃ f₁ f₂ f₃ ⊢
  exact FoamEq.pass_mul (mul_mem_cells f₁ f₂) f₃
    (FoamEq.pass_mul f₁ f₂ ((s₁.mul_right f₁).trans p₁) p₂) ((s₃.mul_right f₃).trans p₃)

/-- The four dots are foams from a web to itself. -/
theorem dots_mem (ha : a + 1 ≤ n) (hb : b + 1 ≤ n) :
    squareDotI k L a b c R ∈ foamCells k n (some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R)))
        (upSquareWeb L a b c) (upSquareWeb L a b c) ∧
      squareDotJ k L a b c R ∈ foamCells k n (some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R)))
        (upSquareWeb L a b c) (upSquareWeb L a b c) ∧
      downDotI k L a b c R ∈ foamCells k n (some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R)))
        (downWeb L a b c) (downWeb L a b c) ∧
      downDotJ k L a b c R ∈ foamCells k n (some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R)))
        (downWeb L a b c) (downWeb L a b c) := by
  have hN : wordAct (webAct n) (squareN (L ++ [a]) 1 1 b)
      (some (eraseZeros (L ++ [a, b + 1, 1, c] ++ R))) =
      some (eraseZeros ((L ++ [a]) ++ [1] ++ (b + 1) :: c :: R)) := by
    rw [squareN, wordAct_append, wordAct_splitWord' (L ++ [a]) 1 b (1 :: c :: R)
      (by simp [Nat.add_comm]), wordAct_mergeWord' ((L ++ [a]) ++ [1]) b 1 (c :: R) (by simp) hb]
    simp
  refine ⟨whisk_mem _ _ (pieceCell_dot_mem (L ++ [a]) 1 0 ((b + 1) :: c :: R))
      (wordAct_append_of_eq (wordAct_split_c L a b c R) hN)
      (by simp [upSquareWeb]) (by simp [upSquareWeb]),
    whisk_mem _ _ (pieceCell_dot_mem (L ++ [a, b + 1]) 1 0 (c :: R))
      ((wordAct_split_c L a b c R).trans (by simp)) (by simp [upSquareWeb]) (by simp [upSquareWeb]),
    ?_, ?_⟩
  · exact whisk_mem _ _ (pieceCell_dot_mem (L ++ [a]) 1 0 (b :: (c + 1) :: R))
      (wordAct_lowerSplit.trans (by simp)) (by simp [downWeb, eRung]) (by simp [downWeb, eRung])
  · refine whisk_mem _ _ (pieceCell_dot_mem (L ++ [a + 1, b]) 1 0 (c :: R)) ?_
      (by simp [downWeb, eRung]) (by simp [downWeb, eRung])
    refine wordAct_append_of_eq (b := some (eraseZeros (L ++ [a + 1, b, c + 1] ++ R))) ?_ ?_
    · simpa [Nat.add_comm 1 b] using wordAct_eRung L a b 1 ((c + 1) :: R) ha
    · exact (wordAct_splitWord' (L ++ [a + 1, b]) 1 c R (by simp [Nat.add_comm])).trans (by simp)

/-- The dots slide back through the exchanges. -/
theorem downDot_mul_downExchanges (ha : a + 1 ≤ n) (hb : b + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R))) (downWeb L a b c)
        (upSquareWeb L a b c) (downDotI k L a b c R * downExchanges k L a b c R)
        (downExchanges k L a b c R * squareDotI k L a b c R) ∧
      FoamEq k n (some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R))) (downWeb L a b c)
        (upSquareWeb L a b c) (downDotJ k L a b c R * downExchanges k L a b c R)
        (downExchanges k L a b c R * squareDotJ k L a b c R) := by
  have hT := upExchanges_mem (k := k) (L := L) (c := c) (R := R) ha hb
  have hT' := downExchanges_mem (k := k) (L := L) (c := c) (R := R) ha hb
  have i₁ := upExchanges_mul_downExchanges (k := k) (L := L) (c := c) (R := R) ha hb
  have i₂ := downExchanges_mul_upExchanges (k := k) (L := L) (c := c) (R := R) ha hb
  obtain ⟨mI, mJ, mI', mJ'⟩ := dots_mem (k := k) (L := L) (c := c) (R := R) ha hb
  exact ⟨FoamEq.turn_square hT' mI' mI hT' i₂ i₁ (squareDotI_mul_upExchanges ha hb),
    FoamEq.turn_square hT' mJ' mJ hT' i₂ i₁ (squareDotJ_mul_upExchanges ha hb)⟩

/-- The dots slide back through the seam crossing. -/
theorem squareDot_mul_downSquare (h : b + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R))) (upSquareWeb L a b c)
        (upWeb L a b c)
        (squareDotI k L a b c R * whisk k (mergeWord L a 1) (splitWord (L ++ [a, b + 1]) 1 c)
          (squareToI k (L ++ [a]) 1 1 b (c :: R)))
        (whisk k (mergeWord L a 1) (splitWord (L ++ [a, b + 1]) 1 c)
          (squareToI k (L ++ [a]) 1 1 b (c :: R)) * upDotI k L a b c R) ∧
      FoamEq k n (some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R))) (upSquareWeb L a b c)
        (upWeb L a b c)
        (squareDotJ k L a b c R * whisk k (mergeWord L a 1) (splitWord (L ++ [a, b + 1]) 1 c)
          (squareToI k (L ++ [a]) 1 1 b (c :: R)))
        (whisk k (mergeWord L a 1) (splitWord (L ++ [a, b + 1]) 1 c)
          (squareToI k (L ++ [a]) 1 1 b (c :: R)) * upDotJ k L a b c R) := by
  have hsq := squareToI_mem (k := k) (n := n) (L ++ [a]) 1 1 b (c :: R) (by omega)
  have hS : wordAct (webAct n) (splitWord (L ++ [a, b + 1]) 1 c)
      (some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R))) =
      some (eraseZeros ((L ++ [a]) ++ [1 + b, 1] ++ c :: R)) :=
    (wordAct_split_c L a b c R).trans (by simp [Nat.add_comm 1 b])
  have hN : wordAct (webAct n) (squareN (L ++ [a]) 1 1 b)
      (some (eraseZeros ((L ++ [a]) ++ [1 + b, 1] ++ c :: R))) =
      some (eraseZeros ((L ++ [a]) ++ [1] ++ (b + 1) :: c :: R)) := by
    rw [squareN, wordAct_append, wordAct_splitWord' (L ++ [a]) 1 b (1 :: c :: R)
      (by simp [Nat.add_comm]), wordAct_mergeWord' ((L ++ [a]) ++ [1]) b 1 (c :: R) (by simp)
      (Nat.le_of_succ_le h)]
    simp
  simp only [upDotI, upDotJ]
  exact ⟨FoamEq.pass_above _ _ hsq (pieceCell_dot_mem (L ++ [a]) 1 0 ((b + 1) :: c :: R)) hN hS
      rfl (upWeb_eq L a b c).symm,
    FoamEq.pass_below _ _ hsq
      (by simpa [Nat.add_comm 1 b] using
        pieceCell_dot_mem (k := k) (n := n) (L ++ [a, b + 1]) 1 0 (c :: R))
      hS rfl (upWeb_eq L a b c).symm⟩

/-- The sum on the right of `R2KLR` for two edges of label `1`. -/
theorem squareSum_one (L' : List ℕ) (R' : List ℕ) (b' : ℕ) (W : List WebStep) :
    squareSum k L' 1 b' 1 b' R' W = whisk k W [] (pieceCell k (L' ++ [b']) (.dot 1 0) R') -
      whisk k [] W (pieceCell k L' (.dot 1 0) (b' :: R')) := by
  simp [squareSum, boxSum_one, facetDecor_X_zero]

/-- The double crossing on `E_i E_{i+1}` is the difference of the dots. -/
theorem upSquare_exchanges_mul (ha : a + 1 ≤ n) (hb : b + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R))) (upWeb L a b c)
      (upWeb L a b c) ((whisk k (mergeWord L a 1) (splitWord (L ++ [a, b + 1]) 1 c)
          (squareToN k (L ++ [a]) 1 1 b (c :: R)) * upExchanges k L a b c R) *
        (downExchanges k L a b c R * whisk k (mergeWord L a 1) (splitWord (L ++ [a, b + 1]) 1 c)
          (squareToI k (L ++ [a]) 1 1 b (c :: R))))
      (upDotJ k L a b c R - upDotI k L a b c R) := by
  have i₁ := upExchanges_mul_downExchanges (k := k) (L := L) (c := c) (R := R) ha
    (Nat.le_of_succ_le hb)
  have e₁ := (FoamEq.mul_left (upSquare_mem (k := k) (L := L) (a := a) (c := c) (R := R) hb).1
    i₁).mul_right (upSquare_mem (k := k) (L := L) (a := a) (c := c) (R := R) hb).2
  have hI : wordAct (webAct n) (squareI (L ++ [a]) 1 1 b)
      (some (eraseZeros ((L ++ [a]) ++ [1 + b, 1] ++ c :: R))) =
      some (eraseZeros ((L ++ [a]) ++ [1] ++ (1 + b) :: c :: R)) := by
    rw [squareI, wordAct_append, wordAct_mergeWord' (L ++ [a]) (1 + b) 1 (c :: R) rfl (by omega),
      wordAct_splitWord' (L ++ [a]) 1 (1 + b) (c :: R) (by simp [Nat.add_comm, Nat.add_left_comm])]
    simp
  have r : FoamEq k n (some (eraseZeros ((L ++ [a]) ++ [1 + b, 1] ++ c :: R)))
      (squareI (L ++ [a]) 1 1 b) (squareI (L ++ [a]) 1 1 b)
      (squareToN k (L ++ [a]) 1 1 b (c :: R) * squareToI k (L ++ [a]) 1 1 b (c :: R))
      (squareSum k (L ++ [a]) 1 (1 + b) 1 (1 + b) (c :: R) (squareI (L ++ [a]) 1 1 b)) := by
    refine FoamEq.of_rel_sub ?_ (mul_mem_cells (squareToN_mem _ _ _ _ _ (by omega))
      (squareToI_mem _ _ _ _ _ (by omega))) ?_
    · simp only [foamRel, Set.mem_union]
      exact .inl (.inr ⟨fun h0 => Option.some_ne_none _ (hI.symm.trans h0),
        .inl ⟨L ++ [a], 1, 1, b, c :: R, one_pos, one_pos, rfl, rfl, rfl, rfl⟩⟩)
    · rw [squareSum_one]
      exact sub_mem (whisk_mem _ _
        (by simpa [List.append_assoc] using
          pieceCell_dot_mem (k := k) (n := n) ((L ++ [a]) ++ [1 + b]) 1 0 (c :: R))
        rfl (by simp) (by simp))
        (whisk_mem _ _ (pieceCell_dot_mem (L ++ [a]) 1 0 ((1 + b) :: c :: R)) hI (by simp)
          (by simp))
  have e₂ := r.whisk (o := some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R)))
    (mergeWord L a 1) (splitWord (L ++ [a, b + 1]) 1 c)
    ((wordAct_split_c L a b c R).trans (by simp [Nat.add_comm 1 b])) (upWeb_eq L a b c).symm
    (upWeb_eq L a b c).symm
  simp only [squareSum_one, map_sub, map_mul, whisk_whisk, mul_one, mul_assoc,
    upDotI, upDotJ, List.append_nil, List.nil_append, List.append_assoc, List.cons_append,
    Nat.add_comm 1 b] at e₁ e₂ ⊢
  exact e₁.trans e₂

/-- The relation `R2KLR` on the square web. -/
theorem squareI_mul_squareN (hb : b + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R))) (upSquareWeb L a b c)
      (upSquareWeb L a b c)
      (if b + 2 ≤ n then whisk k (mergeWord L a 1) (splitWord (L ++ [a, b + 1]) 1 c)
        (squareToI k (L ++ [a]) 1 1 b (c :: R) * squareToN k (L ++ [a]) 1 1 b (c :: R)) else 0)
      (squareDotJ k L a b c R - squareDotI k L a b c R) := by
  have hN : wordAct (webAct n) (squareN (L ++ [a]) 1 1 b)
      (some (eraseZeros ((L ++ [a]) ++ [1 + b, 1] ++ c :: R))) =
      some (eraseZeros ((L ++ [a]) ++ [1] ++ (1 + b) :: c :: R)) := by
    rw [squareN, wordAct_append, wordAct_splitWord' (L ++ [a]) 1 b (1 :: c :: R)
      (by simp), wordAct_mergeWord' ((L ++ [a]) ++ [1]) b 1 (c :: R) (by simp) hb]
    simp [Nat.add_comm 1 b]
  have r : FoamEq k n (some (eraseZeros ((L ++ [a]) ++ [1 + b, 1] ++ c :: R)))
      (squareN (L ++ [a]) 1 1 b) (squareN (L ++ [a]) 1 1 b)
      (if 1 + 1 + b ≤ n then squareToI k (L ++ [a]) 1 1 b (c :: R) *
        squareToN k (L ++ [a]) 1 1 b (c :: R) else 0)
      (squareSum k (L ++ [a]) 1 (1 + b) 1 (1 + b) (c :: R) (squareN (L ++ [a]) 1 1 b)) := by
    refine FoamEq.of_rel_sub ?_ ?_ ?_
    · simp only [foamRel, Set.mem_union]
      exact .inl (.inr ⟨fun h0 => Option.some_ne_none _ (hN.symm.trans h0),
        .inr (.inr (.inl
        ⟨L ++ [a], 1, 1, b, c :: R, one_pos, one_pos, rfl, rfl, rfl, rfl⟩))⟩)
    · split_ifs with h
      · exact mul_mem_cells (squareToI_mem _ _ _ _ _ h) (squareToN_mem _ _ _ _ _ h)
      · exact zero_mem _
    · rw [squareSum_one]
      exact sub_mem (whisk_mem _ _
        (by simpa [List.append_assoc] using
          pieceCell_dot_mem (k := k) (n := n) ((L ++ [a]) ++ [1 + b]) 1 0 (c :: R))
        rfl (by simp) (by simp))
        (whisk_mem _ _ (pieceCell_dot_mem (L ++ [a]) 1 0 ((1 + b) :: c :: R)) hN (by simp)
          (by simp))
  have e := r.whisk (o := some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R)))
    (mergeWord L a 1) (splitWord (L ++ [a, b + 1]) 1 c)
    ((wordAct_split_c L a b c R).trans (by simp [Nat.add_comm 1 b])) (X := upSquareWeb L a b c)
    (Y := upSquareWeb L a b c) rfl rfl
  simp only [squareSum_one, apply_ite (whisk k _ _), map_sub, map_zero, whisk_whisk,
    squareDotI, squareDotJ, List.append_nil, List.nil_append, List.append_assoc,
    List.cons_append, show 1 + 1 + b = b + 2 by omega, Nat.add_comm 1 b] at e ⊢
  exact e

/-- The double crossing on `E_{i+1} E_i` is the difference of the dots; where the middle label
would be above `n` the difference vanishes. -/
theorem downExchanges_square_mul (ha : a + 1 ≤ n) (hb : b + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R))) (downWeb L a b c)
      (downWeb L a b c)
      (if b + 2 ≤ n then (downExchanges k L a b c R *
          whisk k (mergeWord L a 1) (splitWord (L ++ [a, b + 1]) 1 c)
          (squareToI k (L ++ [a]) 1 1 b (c :: R))) *
          (whisk k (mergeWord L a 1) (splitWord (L ++ [a, b + 1]) 1 c)
          (squareToN k (L ++ [a]) 1 1 b (c :: R)) * upExchanges k L a b c R) else 0)
      (downDotJ k L a b c R - downDotI k L a b c R) := by
  have hT := upExchanges_mem (k := k) (L := L) (c := c) (R := R) ha hb
  have hT' := downExchanges_mem (k := k) (L := L) (c := c) (R := R) ha hb
  have i₂ := downExchanges_mul_upExchanges (k := k) (L := L) (c := c) (R := R) ha hb
  obtain ⟨-, -, mI', mJ'⟩ := dots_mem (k := k) (L := L) (c := c) (R := R) ha hb
  have e₁ := (FoamEq.mul_left hT' (squareI_mul_squareN (k := k) (L := L) (a := a) (c := c)
    (R := R) hb)).mul_right hT
  obtain ⟨dI, dJ⟩ := downDot_mul_downExchanges (k := k) (L := L) (c := c) (R := R) ha hb
  have e₂ := ((dJ.sub dI).symm).mul_right hT
  have e₃ := FoamEq.mul_left (sub_mem mJ' mI') i₂
  by_cases h : b + 2 ≤ n
  · simp only [if_pos h, map_mul, mul_assoc, sub_mul, mul_sub, mul_one] at e₁ e₂ e₃ ⊢
    exact e₁.trans (e₂.trans e₃)
  · simp only [if_neg h, mul_zero, zero_mul, mul_assoc, sub_mul, mul_sub, mul_one] at e₁ e₂ e₃ ⊢
    exact e₁.trans (e₂.trans e₃)

end Dots

end FoamCat
