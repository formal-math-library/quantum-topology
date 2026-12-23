/-
The square passes the isomorphism beside it.
-/
import Canon.Lemmas.FoamCategories.FoamKLR.Braid.DownConjugation

/-!
# The square passes the isomorphism beside it

* `FoamCat.toNormalDown_conj`, `FoamCat.fromNormalDown_conj`: beside the square `I` the
  isomorphism is `toNormalDown`.
* `FoamCat.squareToN_downConj`, `FoamCat.squareToI_downConj`: the square passes it.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ} {L : List ℕ} {A f c : ℕ} {R : List ℕ}

/-- The labels above the square `I` beside a merge. -/
theorem wordAct_squareILocal (hf : f + 2 ≤ n) :
    wordAct (webAct n) (squareI [A] 1 1 f) (some (eraseZeros [A, f + 1, 1])) =
      some (eraseZeros [A, 1, f + 1]) := by
  rw [squareI, wordAct_append,
    wordAct_mergeWord' [A] (1 + f) 1 [] (by simp [add_comm 1 f]) (by omega),
    wordAct_splitWord' [A] 1 (1 + f) [] (by simp [show 1 + (1 + f) = 1 + f + 1 by omega])]
  simp [add_comm 1 f]

/-- The labels above the square `N` beside a merge. -/
theorem wordAct_squareNLocal (hf : f + 2 ≤ n) :
    wordAct (webAct n) (squareN [A] 1 1 f) (some (eraseZeros [A, f + 1, 1])) =
      some (eraseZeros [A, 1, f + 1]) := by
  rw [squareN, wordAct_append, wordAct_splitWord' [A] 1 f [1] (by simp [add_comm 1 f]),
    wordAct_mergeWord' ([A] ++ [1]) f 1 [] (by simp) (by omega)]
  simp

/-- The slide back of a merge above a square `I` is a rung slide and a merge slide. -/
theorem slideBack_squareI_split (hA : A + 1 ≤ n) (hf : f + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, f + 1, 1, c + 1] ++ R)))
      (splitWord (L ++ [A + 1, f + 1]) 1 c ++ eRung L A (1 + f) 1 ++
        mergeWord (L ++ [A]) (1 + f) 1)
      (eRung L A (1 + f) 1 ++ mergeWord (L ++ [A]) (1 + f) 1 ++
        splitWord (L ++ [A, f + 1, 1]) 1 c)
      (slideBack k n (eraseZeros L) (mergeWord [] A 1 ++ squareI [A] 1 1 f)
        (eraseZeros [A, f + 1, 1]) [] (eraseZeros R) (splitWord [] 1 c) (eraseZeros [c + 1]))
      (whisk k [] (mergeWord (L ++ [A]) (1 + f) 1) (rungPastSplitBack k L A (1 + f) c R) *
        whisk k (eRung L A (1 + f) 1) []
          (pieceCell k (L ++ [A]) (.interchangeInv (.merge (1 + f) 1) [] (.split 1 c)) R)) := by
  have av := eRung_act (n := n) [] A (1 + f) [] hA
  have au : wordAct (webAct n) (mergeWord [A] (1 + f) 1) (some (eraseZeros [A, 1 + f, 1])) =
      some (eraseZeros [A, 1 + f + 1]) := by
    simpa using wordAct_mergeWord' [A] (1 + f) 1 [] rfl (show 1 + f + 1 ≤ n by omega)
  simp only [List.nil_append, List.append_nil] at av
  have hw : wordAct (webAct n) (eRung [] A (1 + f) 1 ++ mergeWord [A] (1 + f) 1)
      (some (eraseZeros [A, 1 + f, 1])) = some (eraseZeros [A + 1, 1 + f]) :=
    wordAct_append_of_eq au av
  have hz : wordAct (webAct n) (splitWord [] 1 c) (some (eraseZeros [c + 1])) =
      some (eraseZeros [1, c]) := by
    simpa using wordAct_splitWord' (n := n) [] 1 c [] (by simp [add_comm 1 c])
  have is := (slideWords_mul_slideBack (k := k) (M := []) (R := eraseZeros R) (eraseZeros L) hw
    hz).1
  have hb := slideBack_mem (k := k) (M := []) (R := eraseZeros R) (eraseZeros L) hw hz
  have hs := slideWords_squareI_split (k := k) (n := n) (L := L) (c := c) (R := R) hA hf
  rw [hs] at is
  obtain ⟨hr, hr'⟩ := rungPastSplit_mem (k := k) (n := n) (L := L) (a := A) (b := 1 + f) (c := c)
    (R := R) hA
  have ir := (rungPastSplit_mul_back (k := k) (n := n) (L := L) (a := A) (b := 1 + f) (c := c)
    (R := R) hA).2
  have he := pieceCell_interchange_mem (k := k) (n := n) (L ++ [A]) (.merge (1 + f) 1) []
    (.split 1 c) R (show 1 + f + 1 ≤ n by omega) trivial
  have ie := (pieceCell_interchange_mul (k := k) (n := n) (L ++ [A]) (.merge (1 + f) 1) []
    (.split 1 c) R (show 1 + f + 1 ≤ n by omega) trivial).2
  simp only [Vertex.word, Vertex.input, Vertex.output, eraseZeros_nil, List.append_assoc,
    List.cons_append, List.nil_append, List.append_nil] at he ie
  have wM : wordAct (webAct n) (mergeWord (L ++ [A]) (1 + f) 1)
      (some (eraseZeros (L ++ [A, f + 1, 1, c + 1] ++ R))) =
      some (eraseZeros (L ++ [A, 1 + f + 1, c + 1] ++ R)) := by
    rw [wordAct_mergeWord' (L ++ [A]) (1 + f) 1 ((c + 1) :: R) (by simp [add_comm 1 f]) (by omega)]
    simp
  have m₁ := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, 1, c + 1] ++ R))) []
    (mergeWord (L ++ [A]) (1 + f) 1) hr' wM rfl rfl
  have m₁' := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, 1, c + 1] ++ R))) []
    (mergeWord (L ++ [A]) (1 + f) 1) hr wM rfl rfl
  have m₂ := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, 1, c + 1] ++ R)))
    (eRung L A (1 + f) 1) [] he.2 (by simp [add_comm 1 f, add_comm 1 c]) rfl rfl
  have m₂' := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, 1, c + 1] ++ R)))
    (eRung L A (1 + f) 1) [] he.1 (by simp [add_comm 1 f, add_comm 1 c]) rfl rfl
  have e₁ := ir.whisk [] (mergeWord (L ++ [A]) (1 + f) 1)
    (o := some (eraseZeros (L ++ [A, f + 1, 1, c + 1] ++ R))) wM rfl rfl
  have e₂ := ie.whisk (eRung L A (1 + f) 1) []
    (o := some (eraseZeros (L ++ [A, f + 1, 1, c + 1] ++ R)))
    (by simp [add_comm 1 f, add_comm 1 c]) rfl rfl
  simp only [List.map_append, List.length_nil, Nat.add_zero, List.append_nil] at is hb
  simp only [← List.length_append, ← eraseZeros_append, eRung, squareI, map_mul, map_one,
    List.map_append, map_shift_mergeWord, map_shift_splitWord, List.append_assoc,
    List.cons_append, List.nil_append, List.append_nil, add_comm 1 f]
    at is hb m₁ m₁' m₂ m₂' e₁ e₂ ⊢
  have s := (FoamEq.mul_left m₁ e₂).mul_right m₁'
  simp only [mul_assoc, one_mul] at s
  exact FoamEq.inverse_congr hb (mul_mem_cells m₁ m₂) (FoamEq.refl _) is
    (by simpa only [mul_assoc] using s.trans e₁)

/-- Beside the square `I` the isomorphism is `toNormalDown`. -/
theorem toNormalDown_conj (hA : A + 1 ≤ n) (hf : f + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))) (braidWebDown L A (f + 1) c)
      (normalWebDown L A (f + 1) c) (toNormalDown k L A (f + 1) c R)
      (downConj k n L A f c R (squareI [A] 1 1 f)) := by
  have hwb := wordAct_downBase (n := n) (L := L) (A := A) (e := f + 1) (c := c) (R := R) (by omega)
  have e₁ := (downExchanges_slide (k := k) (n := n) (L := L) (a := A) (b := f + 1) (c := c)
    (R := R) hA (by omega)).whisk [] (eRung (L ++ [A]) (f + 1) (1 + c) 1)
    (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))) hwb rfl rfl
  obtain ⟨hl, hl'⟩ := rungLift_mem (k := k) (n := n) (L := L ++ [A]) (e := f + 1) (c := c) (R := R)
    (by omega)
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hl hl'
  have mL := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
    (mergeWord L A 1 ++ squareN (L ++ [A]) 1 1 (f + 1)) [] hl (by simp) rfl rfl
  have hm := pieceCell_interchange_mem (k := k) (n := n) L (.merge A 1) [] (.merge (f + 1) 1)
    (c :: R) hA (show f + 1 + 1 ≤ n by omega)
  simp only [Vertex.word, Vertex.input, Vertex.output, eraseZeros_nil, List.append_assoc,
    List.cons_append, List.nil_append, List.append_nil] at hm
  have hp := whisk_mem (o := some (eraseZeros (L ++ [A, 1 + (f + 1), 1] ++ c :: R))) []
    (splitWord (L ++ [A]) 1 (f + 1)) hm.2
    (by
      rw [wordAct_splitWord' (L ++ [A]) 1 (f + 1) (1 :: c :: R) (by simp)]
      simp) rfl rfl
  have hx : wordAct (webAct n)
      (splitWord (L ++ [A, f + 1 + 1]) 1 c ++ eRung (L ++ [A]) (f + 1) (1 + c) 1)
      (some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))) =
      some (eraseZeros (L ++ [A, 1 + (f + 1), 1] ++ c :: R)) := by
    rw [wordAct_append, hwb, wordAct_squareBase]
    simp
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hx hp
  have ex := FoamEq.exchange hl (by simpa using hx) hp
  have mr := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
    (mergeWord (L ++ [A + 1]) (f + 1) 1) (eRung (L ++ [A]) (f + 1) (1 + c) 1)
    (rungPastSplit_mem (k := k) (n := n) (L := L) (a := A) (b := f + 1) (c := c) (R := R) hA).2
    hwb rfl rfl
  have eb := (slideBack_squareI_split (k := k) (L := L) (c := c) (R := R) hA hf).whisk
    (mergeWord (L ++ [A + 1]) (f + 1) 1) (splitWord (L ++ [A, f + 1]) 1 (1 + c))
    (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))) wordAct_conjBase rfl rfl
  have mc := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
    (mergeWord (L ++ [A + 1]) (f + 1) 1 ++ mergeWord L A 1 ++ squareI (L ++ [A]) 1 1 f) []
    (pieceCell_coassoc_mem (k := k) (n := n) (L ++ [A, f + 1]) 1 1 c R)
    (by simp [show 1 + 1 + c = c + 2 by omega]) rfl rfl
  have hZ := wordAct_squareILocal (n := n) (A := A) hf
  have mq := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))) []
    (squareI (L ++ [A]) 1 1 f ++ splitLeft (L ++ [A, f + 1]) 1 1 c) hm.2
    (by
      have := wordAct_conjMerges (n := n) (L := L) (c := c) (R := R) hZ
      simpa [squareI, map_shift_mergeWord, map_shift_splitWord] using this) rfl rfl
  simp only [toNormalDown, downConj, rungLift, braidWebDown, normalWebDown, upSquareWeb, downWeb,
    squareI, squareN, splitLeft, splitRight, eRung, placed, map_mul, whisk_whisk,
    List.map_append, map_shift_mergeWord, map_shift_splitWord, List.append_assoc,
    List.cons_append, List.nil_append, List.append_nil, add_comm 1 f,
    show f + 1 + 1 = f + 2 from rfl, mul_assoc] at e₁ mL ex mr eb mc mq ⊢
  have s₁ := e₁.mul_right mL
  have s₂ := FoamEq.mul_left mr ex
  have s₃ := eb.symm.mul_right (mul_mem_cells mc mq)
  simp only [mul_assoc] at s₁ s₂ s₃
  exact s₁.trans (s₂.trans s₃)

/-- Beside the square `I` the inverse isomorphism is `fromNormalDown`. -/
theorem fromNormalDown_conj (hA : A + 1 ≤ n) (hf : f + 2 ≤ n) (hc : c + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))) (normalWebDown L A (f + 1) c)
      (braidWebDown L A (f + 1) c) (fromNormalDown k L A (f + 1) c R)
      (downConjBack k n L A f c R (squareI [A] 1 1 f)) := by
  have hI := wordAct_squareILocal (n := n) (A := A) hf
  have h := toNormalDown_conj (k := k) (L := L) (c := c) (R := R) hA hf
  have hm := (downConj_mem (k := k) (L := L) (c := c) (R := R) hA hf hI).2
  have hi := (downConj_mul_back (k := k) (L := L) (c := c) (R := R) hA hf hc hI).2
  obtain ⟨-, hm'⟩ := toNormalDown_mem (k := k) (n := n) (L := L) (e := f + 1) (c := c) (R := R) hA
    (by omega)
  have hi' := toNormalDown_mul_fromNormalDown (k := k) (n := n) (L := L) (e := f + 1) (c := c)
    (R := R) hA (by omega) hc
  simp only [braidWebDown, normalWebDown, downWeb, squareI, splitLeft, eRung, List.map_append,
    map_shift_mergeWord, map_shift_splitWord, List.append_assoc, List.cons_append,
    List.nil_append, add_comm 1 f] at h hm hi hm' hi' ⊢
  exact FoamEq.inverse_congr hm' hm h hi' hi

/-- The square to `N` passes the isomorphism beside it. -/
theorem squareToN_downConj (hA : A + 1 ≤ n) (hf : f + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))) (braidWebDown L A (f + 1) c)
      (mergeWord L A 1 ++ mergeWord (L ++ [A, 1]) (f + 1) 1 ++ squareN (L ++ [A]) 1 1 f ++
        splitLeft (L ++ [A, f + 1]) 1 1 c)
      (whisk k (mergeWord (L ++ [A + 1]) (f + 1) 1 ++ splitWord (L ++ [A + 1, f + 1]) 1 c ++
            mergeWord L A 1) (splitWord (L ++ [A, f + 1]) 1 (1 + c))
          (squareToN k (L ++ [A]) 1 1 f ((c + 1) :: R)) *
        downConj k n L A f c R (squareN [A] 1 1 f))
      (downConj k n L A f c R (squareI [A] 1 1 f) *
        whisk k (mergeWord L A 1 ++ mergeWord (L ++ [A, 1]) (f + 1) 1)
          (splitLeft (L ++ [A, f + 1]) 1 1 c) (squareToN k (L ++ [A]) 1 1 f (1 :: c :: R))) := by
  have hI := wordAct_squareILocal (n := n) (A := A) hf
  have hN := wordAct_squareNLocal (n := n) (A := A) hf
  have hwI := wordAct_conjLocal hA hI
  have hwN := wordAct_conjLocal hA hN
  have hz : wordAct (webAct n) (splitWord [] 1 c) (some (eraseZeros [c + 1])) =
      some (eraseZeros [1, c]) := by
    simpa using wordAct_splitWord' (n := n) [] 1 c [] (by simp [add_comm 1 c])
  have hq := squareToN_mem (k := k) (n := n) [A] 1 1 f [] (by omega)
  have hσ := whisk_mem (o := some (eraseZeros [A, f + 1, 1])) (mergeWord [] A 1) [] hq
    (by simp [add_comm 1 f]) rfl rfl
  simp only [List.append_nil] at hσ
  have nat := slideBack_natural_left (k := k) (L := eraseZeros L) (M := []) (R := eraseZeros R) hwI
    hwN hz hσ
  have hbN := slideBack_mem (k := k) (M := []) (R := eraseZeros R) (eraseZeros L) hwN hz
  have hbI := slideBack_mem (k := k) (M := []) (R := eraseZeros R) (eraseZeros L) hwI hz
  have hm := pieceCell_interchange_mem (k := k) (n := n) L (.merge A 1) [] (.merge (f + 1) 1)
    (c :: R) hA (show f + 1 + 1 ≤ n by omega)
  simp only [List.length_nil, Nat.add_zero, List.nil_append, List.append_nil] at nat hbN hbI
  simp only [← List.length_append, ← eraseZeros_append, sheeted_whisk, sheeted_squareToN,
    List.map_append, List.map_nil, map_shift_mergeWord, map_shift_splitWord, List.append_assoc,
    List.cons_append, List.nil_append, List.append_nil] at nat hbN hbI
  simp only [Vertex.word, Vertex.input, Vertex.output, eraseZeros_nil, List.append_assoc,
    List.cons_append, List.nil_append, List.append_nil] at hm
  have hc := pieceCell_coassoc_mem (k := k) (n := n) (L ++ [A, f + 1]) 1 1 c R
  simp only [show 1 + 1 + c = c + 2 by omega, List.append_assoc, List.cons_append,
    List.nil_append] at hc
  have wR : wordAct (webAct n) (splitRight (L ++ [A, f + 1]) 1 1 c)
      (some (eraseZeros (L ++ A :: (f + 1) :: (c + 2) :: R))) =
      some (eraseZeros (L ++ [A] ++ [1 + f, 1] ++ 1 :: c :: R)) := by
    have := wordAct_splitRight (n := n) (L ++ [A, f + 1]) 1 1 c R
    simpa [show 1 + 1 + c = c + 2 by omega, add_comm 1 f] using this
  have hp := whisk_mem (o := some (eraseZeros (L ++ [A] ++ [1 + f, 1] ++ 1 :: c :: R)))
    (mergeWord (L ++ [A + 1]) (f + 1) 1 ++ mergeWord L A 1) []
    (squareToN_mem (k := k) (n := n) (L ++ [A]) 1 1 f (1 :: c :: R) (by omega)) rfl rfl rfl
  have ex₂ := FoamEq.exchange hc wR hp
  have wL : wordAct (webAct n) (splitLeft (L ++ [A, f + 1]) 1 1 c)
      (some (eraseZeros (L ++ A :: (f + 1) :: (c + 2) :: R))) =
      some (eraseZeros (L ++ [A] ++ [1 + f, 1] ++ 1 :: c :: R)) := by
    have := wordAct_splitLeft (n := n) (L ++ [A, f + 1]) 1 1 c R
    simpa [show 1 + 1 + c = c + 2 by omega, add_comm 1 f] using this
  have hs := whisk_mem (o := some (eraseZeros (L ++ A :: (f + 1) :: (c + 2) :: R))) []
    (splitLeft (L ++ [A, f + 1]) 1 1 c) (squareToN_mem (k := k) (n := n) (L ++ [A]) 1 1 f
      (1 :: c :: R) (by omega)) wL rfl rfl
  have wI : wordAct (webAct n) (squareI (L ++ [A]) 1 1 f ++ splitLeft (L ++ [A, f + 1]) 1 1 c)
      (some (eraseZeros (L ++ A :: (f + 1) :: (c + 2) :: R))) =
      some (eraseZeros (L ++ A :: 1 :: (f + 1) :: 1 :: c :: R)) := by
    have := wordAct_conjMerges (n := n) (L := L) (c := c) (R := R) hI
    simpa [squareI, map_shift_mergeWord, map_shift_splitWord] using this
  have ex₃ := (FoamEq.exchange hs (by simpa using wI) hm.2)
  have mb := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
    (mergeWord (L ++ [A + 1]) (f + 1) 1) (splitWord (L ++ [A, f + 1]) 1 (1 + c)) hbI
    (wordAct_conjBase.trans (by simp)) rfl rfl
  have e₁ := nat.whisk (mergeWord (L ++ [A + 1]) (f + 1) 1)
    (splitWord (L ++ [A, f + 1]) 1 (1 + c)) (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
    (wordAct_conjBase.trans (by simp)) rfl rfl
  have mcN := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
    (mergeWord (L ++ [A + 1]) (f + 1) 1 ++ mergeWord L A 1 ++ squareN (L ++ [A]) 1 1 f) []
    hc (by simp) rfl rfl
  have mcI := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
    (mergeWord (L ++ [A + 1]) (f + 1) 1 ++ mergeWord L A 1 ++ squareI (L ++ [A]) 1 1 f) []
    hc (by simp) rfl rfl
  have mmN := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))) []
    (squareN (L ++ [A]) 1 1 f ++ splitLeft (L ++ [A, f + 1]) 1 1 c) hm.2
    (by
      have := wordAct_conjMerges (n := n) (L := L) (c := c) (R := R) hN
      simpa [squareN, map_shift_mergeWord, map_shift_splitWord] using this) rfl rfl
  simp only [downConj, braidWebDown, downWeb, squareI, squareN, splitLeft, splitRight, eRung,
    map_mul, whisk_whisk, List.map_append, map_shift_mergeWord, map_shift_splitWord,
    List.append_assoc, List.cons_append, List.nil_append, List.append_nil, add_comm 1 f,
    add_comm 1 c, mul_assoc] at e₁ ex₂ ex₃ mb mcN mcI mmN ⊢
  have s₁ := e₁.mul_right (mul_mem_cells mcN mmN)
  have s₂ := (FoamEq.mul_left mb ex₂).mul_right mmN
  have s₃ := FoamEq.mul_left (mul_mem_cells mb mcI) ex₃.symm
  simp only [mul_assoc] at s₁ s₂ s₃
  exact s₁.trans (s₂.trans s₃)

/-- The square to `I` passes the isomorphism beside it. -/
theorem squareToI_downConj (hA : A + 1 ≤ n) (hf : f + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
      (mergeWord (L ++ [A + 1]) (f + 1) 1 ++ splitWord (L ++ [A + 1, f + 1]) 1 c ++
        mergeWord L A 1 ++ squareN (L ++ [A]) 1 1 f ++ splitWord (L ++ [A, f + 1]) 1 (1 + c))
      (mergeWord L A 1 ++ mergeWord (L ++ [A, 1]) (f + 1) 1 ++ squareI (L ++ [A]) 1 1 f ++
        splitLeft (L ++ [A, f + 1]) 1 1 c)
      (whisk k (mergeWord (L ++ [A + 1]) (f + 1) 1 ++ splitWord (L ++ [A + 1, f + 1]) 1 c ++
            mergeWord L A 1) (splitWord (L ++ [A, f + 1]) 1 (1 + c))
          (squareToI k (L ++ [A]) 1 1 f ((c + 1) :: R)) *
        downConj k n L A f c R (squareI [A] 1 1 f))
      (downConj k n L A f c R (squareN [A] 1 1 f) *
        whisk k (mergeWord L A 1 ++ mergeWord (L ++ [A, 1]) (f + 1) 1)
          (splitLeft (L ++ [A, f + 1]) 1 1 c) (squareToI k (L ++ [A]) 1 1 f (1 :: c :: R))) := by
  have hDom := wordAct_squareNLocal (n := n) (A := A) hf
  have hCod := wordAct_squareILocal (n := n) (A := A) hf
  have hwDom := wordAct_conjLocal hA hDom
  have hwCod := wordAct_conjLocal hA hCod
  have hz : wordAct (webAct n) (splitWord [] 1 c) (some (eraseZeros [c + 1])) =
      some (eraseZeros [1, c]) := by
    simpa using wordAct_splitWord' (n := n) [] 1 c [] (by simp [add_comm 1 c])
  have hq := squareToI_mem (k := k) (n := n) [A] 1 1 f [] (by omega)
  have hσ := whisk_mem (o := some (eraseZeros [A, f + 1, 1])) (mergeWord [] A 1) [] hq
    (by simp [add_comm 1 f]) rfl rfl
  simp only [List.append_nil] at hσ
  have nat := slideBack_natural_left (k := k) (L := eraseZeros L) (M := []) (R := eraseZeros R)
    hwDom hwCod hz hσ
  have hbCod := slideBack_mem (k := k) (M := []) (R := eraseZeros R) (eraseZeros L) hwCod hz
  have hbDom := slideBack_mem (k := k) (M := []) (R := eraseZeros R) (eraseZeros L) hwDom hz
  have hm := pieceCell_interchange_mem (k := k) (n := n) L (.merge A 1) [] (.merge (f + 1) 1)
    (c :: R) hA (show f + 1 + 1 ≤ n by omega)
  simp only [List.length_nil, Nat.add_zero, List.nil_append, List.append_nil] at nat hbCod hbDom
  simp only [← List.length_append, ← eraseZeros_append, sheeted_whisk, sheeted_squareToI,
    List.map_append, List.map_nil, map_shift_mergeWord, map_shift_splitWord, List.append_assoc,
    List.cons_append, List.nil_append, List.append_nil] at nat hbCod hbDom
  simp only [Vertex.word, Vertex.input, Vertex.output, eraseZeros_nil, List.append_assoc,
    List.cons_append, List.nil_append, List.append_nil] at hm
  have hc := pieceCell_coassoc_mem (k := k) (n := n) (L ++ [A, f + 1]) 1 1 c R
  simp only [show 1 + 1 + c = c + 2 by omega, List.append_assoc, List.cons_append,
    List.nil_append] at hc
  have wR : wordAct (webAct n) (splitRight (L ++ [A, f + 1]) 1 1 c)
      (some (eraseZeros (L ++ A :: (f + 1) :: (c + 2) :: R))) =
      some (eraseZeros (L ++ [A] ++ [1 + f, 1] ++ 1 :: c :: R)) := by
    have := wordAct_splitRight (n := n) (L ++ [A, f + 1]) 1 1 c R
    simpa [show 1 + 1 + c = c + 2 by omega, add_comm 1 f] using this
  have hp := whisk_mem (o := some (eraseZeros (L ++ [A] ++ [1 + f, 1] ++ 1 :: c :: R)))
    (mergeWord (L ++ [A + 1]) (f + 1) 1 ++ mergeWord L A 1) []
    (squareToI_mem (k := k) (n := n) (L ++ [A]) 1 1 f (1 :: c :: R) (by omega)) rfl rfl rfl
  have ex₂ := FoamEq.exchange hc wR hp
  have wL : wordAct (webAct n) (splitLeft (L ++ [A, f + 1]) 1 1 c)
      (some (eraseZeros (L ++ A :: (f + 1) :: (c + 2) :: R))) =
      some (eraseZeros (L ++ [A] ++ [1 + f, 1] ++ 1 :: c :: R)) := by
    have := wordAct_splitLeft (n := n) (L ++ [A, f + 1]) 1 1 c R
    simpa [show 1 + 1 + c = c + 2 by omega, add_comm 1 f] using this
  have hs := whisk_mem (o := some (eraseZeros (L ++ A :: (f + 1) :: (c + 2) :: R))) []
    (splitLeft (L ++ [A, f + 1]) 1 1 c) (squareToI_mem (k := k) (n := n) (L ++ [A]) 1 1 f
      (1 :: c :: R) (by omega)) wL rfl rfl
  have wDom : wordAct (webAct n) (squareN (L ++ [A]) 1 1 f ++ splitLeft (L ++ [A, f + 1]) 1 1 c)
      (some (eraseZeros (L ++ A :: (f + 1) :: (c + 2) :: R))) =
      some (eraseZeros (L ++ A :: 1 :: (f + 1) :: 1 :: c :: R)) := by
    have := wordAct_conjMerges (n := n) (L := L) (c := c) (R := R) hDom
    simpa [squareN, map_shift_mergeWord, map_shift_splitWord] using this
  have ex₃ := (FoamEq.exchange hs (by simpa using wDom) hm.2)
  have mb := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
    (mergeWord (L ++ [A + 1]) (f + 1) 1) (splitWord (L ++ [A, f + 1]) 1 (1 + c)) hbDom
    (wordAct_conjBase.trans (by simp)) rfl rfl
  have e₁ := nat.whisk (mergeWord (L ++ [A + 1]) (f + 1) 1)
    (splitWord (L ++ [A, f + 1]) 1 (1 + c)) (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
    (wordAct_conjBase.trans (by simp)) rfl rfl
  have mcCod := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
    (mergeWord (L ++ [A + 1]) (f + 1) 1 ++ mergeWord L A 1 ++ squareI (L ++ [A]) 1 1 f) []
    hc (by simp) rfl rfl
  have mcDom := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
    (mergeWord (L ++ [A + 1]) (f + 1) 1 ++ mergeWord L A 1 ++ squareN (L ++ [A]) 1 1 f) []
    hc (by simp) rfl rfl
  have mmCod := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))) []
    (squareI (L ++ [A]) 1 1 f ++ splitLeft (L ++ [A, f + 1]) 1 1 c) hm.2
    (by
      have := wordAct_conjMerges (n := n) (L := L) (c := c) (R := R) hCod
      simpa [squareI, map_shift_mergeWord, map_shift_splitWord] using this) rfl rfl
  simp only [downConj, squareN, squareI, splitLeft, splitRight,
    map_mul, whisk_whisk, List.map_append, map_shift_mergeWord, map_shift_splitWord,
    List.append_assoc, List.cons_append, List.nil_append, List.append_nil, add_comm 1 f,
    add_comm 1 c, mul_assoc] at e₁ ex₂ ex₃ mb mcCod mcDom mmCod ⊢
  have s₁ := e₁.mul_right (mul_mem_cells mcCod mmCod)
  have s₂ := (FoamEq.mul_left mb ex₂).mul_right mmCod
  have s₃ := FoamEq.mul_left (mul_mem_cells mb mcDom) ex₃.symm
  simp only [mul_assoc] at s₁ s₂ s₃
  exact s₁.trans (s₂.trans s₃)

end FoamCat
