/-
The halves of the term through `E_{i+1} E_{i+1} E_i`.
-/
import Canon.Lemmas.FoamCategories.FoamKLR.Braid.DownDigonSlide

/-!
# The halves of the term through `E_{i+1} E_{i+1} E_i`

* `FoamCat.downLift_normal`: the exchanges after the square in the normal web.
* `FoamCat.downLiftBack_normal`: the same for the inverse.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The seam crossing and the exchange of two splits in `tripleSecondB`. -/
noncomputable def tripleMiddle (k : Type u) [CommRing k] (L : List ℕ) (f : ℕ) (R : List ℕ) :
    FoamCell k :=
  whisk k [] (splitWord L 1 f ++ splitWord (L ++ [f + 1]) 1 1)
      (mergeCoassoc k (L ++ [1]) f 1 1 R) *
    placed k (mergeWord (L ++ [1]) f 2 ++ mergeWord (L ++ [1, f]) 1 1) L
      (.interchange (.split 1 f) [] (.split 1 1)) R []

/-- The inverse of `tripleMiddle`. -/
noncomputable def tripleMiddleBack (k : Type u) [CommRing k] (L : List ℕ) (f : ℕ) (R : List ℕ) :
    FoamCell k :=
  placed k (mergeWord (L ++ [1]) f 2 ++ mergeWord (L ++ [1, f]) 1 1) L
      (.interchangeInv (.split 1 f) [] (.split 1 1)) R [] *
    whisk k [] (splitWord L 1 f ++ splitWord (L ++ [f + 1]) 1 1) (mergeAssoc k (L ++ [1]) f 1 1 R)

/-- The inverse of `downLift`. -/
noncomputable def downLiftBack (k : Type u) [CommRing k] (L : List ℕ) (A f c : ℕ) (R : List ℕ) :
    FoamCell k :=
  whisk k [] (splitLeft (L ++ [A + 1, f]) 1 1 c ++ eRung L A f 1)
      (mergeAssoc k (L ++ [A + 1]) f 1 1 (c :: R)) *
    whisk k (mergeWord (L ++ [A + 1]) (f + 1) 1) (eRung L A f 1)
      (rungLower k (L ++ [A + 1]) f c R) *
    whisk k (eRung (L ++ [A + 1]) (f + 1) c 1 ++ mergeWord (L ++ [A + 1]) f 1) []
      (rungPastSplitBack k L A f (1 + c) R) *
    whisk k (mergeWord (L ++ [A + 1]) (f + 1) 1 ++ splitWord (L ++ [A + 1, f + 1]) 1 c)
      (splitWord (L ++ [A, f + 1]) 1 (1 + c))
      (placed k [] L (.interchangeInv (.merge A 1) [] (.merge f 1)) ((c + 1) :: R)
        (splitWord (L ++ [A]) 1 f))

variable {L : List ℕ} {A f c : ℕ} {R : List ℕ}

/-- The labels below the seam crossing of merges. -/
theorem wordAct_middleBase :
    wordAct (webAct n) (splitWord L 1 f ++ splitWord (L ++ [f + 1]) 1 1)
        (some (eraseZeros (L ++ [f + 1, 2] ++ R))) =
      some (eraseZeros (L ++ [1] ++ [f, 1, 1] ++ R)) := by
  rw [wordAct_append, wordAct_splitWord' (L ++ [f + 1]) 1 1 R (by simp),
    wordAct_splitWord' L 1 f (1 :: 1 :: R) (by simp [add_comm 1 f])]
  simp

/-- The middle of the term is a foam, and so is its inverse. -/
theorem tripleMiddle_mem (hf : f + 2 ≤ n) :
    tripleMiddle k L f R ∈ foamCells k n (some (eraseZeros (L ++ [f + 1, 2] ++ R)))
        (mergeWord (L ++ [1]) (f + 1) 1 ++ squareN L 1 1 f ++ splitWord (L ++ [f + 1]) 1 1)
        (mergeWord (L ++ [1]) f 2 ++ mergeWord (L ++ [1, f]) 1 1 ++
          splitWord (L ++ [1, f]) 1 1 ++ splitWord L 1 f) ∧
      tripleMiddleBack k L f R ∈ foamCells k n (some (eraseZeros (L ++ [f + 1, 2] ++ R)))
        (mergeWord (L ++ [1]) f 2 ++ mergeWord (L ++ [1, f]) 1 1 ++
          splitWord (L ++ [1, f]) 1 1 ++ splitWord L 1 f)
        (mergeWord (L ++ [1]) (f + 1) 1 ++ squareN L 1 1 f ++ splitWord (L ++ [f + 1]) 1 1) := by
  have hp := pieceCell_interchange_mem (k := k) (n := n) L (.split 1 f) [] (.split 1 1) R trivial
    trivial
  simp only [Vertex.word, Vertex.input, Vertex.output, eraseZeros_nil, List.append_assoc,
    List.cons_append, List.nil_append, List.append_nil] at hp
  constructor
  · exact mul_mem_cells
      (y := mergeWord (L ++ [1]) f 2 ++ mergeWord (L ++ [1, f]) 1 1 ++ splitWord L 1 f ++
        splitWord (L ++ [f + 1]) 1 1)
      (whisk_mem _ _ (mergeCoassoc_mem (L ++ [1]) f 1 1 R (by omega)) wordAct_middleBase
        (by simp [squareN, mergeLeft]) (by simp [mergeRight]))
      (placed_mem _ _ hp.1 (by simp [add_comm 1 f]) (by simp [add_comm 1 f]) (by simp))
  · exact mul_mem_cells
      (y := mergeWord (L ++ [1]) f 2 ++ mergeWord (L ++ [1, f]) 1 1 ++ splitWord L 1 f ++
        splitWord (L ++ [f + 1]) 1 1)
      (placed_mem _ _ hp.2 (by simp [add_comm 1 f]) (by simp) (by simp [add_comm 1 f]))
      (whisk_mem _ _ (mergeAssoc_mem (L ++ [1]) f 1 1 R (by omega)) wordAct_middleBase
        (by simp [mergeRight]) (by simp [squareN, mergeLeft]))

/-- Going back through the middle and forth is the identity foam. -/
theorem tripleMiddleBack_mul (hf : f + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [f + 1, 2] ++ R)))
      (mergeWord (L ++ [1]) f 2 ++ mergeWord (L ++ [1, f]) 1 1 ++
        splitWord (L ++ [1, f]) 1 1 ++ splitWord L 1 f)
      (mergeWord (L ++ [1]) f 2 ++ mergeWord (L ++ [1, f]) 1 1 ++
        splitWord (L ++ [1, f]) 1 1 ++ splitWord L 1 f)
      (tripleMiddleBack k L f R * tripleMiddle k L f R) 1 := by
  have hp := pieceCell_interchange_mem (k := k) (n := n) L (.split 1 f) [] (.split 1 1) R trivial
    trivial
  have ip := (pieceCell_interchange_mul (k := k) (n := n) L (.split 1 f) [] (.split 1 1) R trivial
    trivial).2
  simp only [Vertex.word, Vertex.input, Vertex.output, eraseZeros_nil, List.append_assoc,
    List.cons_append, List.nil_append, List.append_nil] at hp ip
  have e₁ := (mergeAssoc_mul_mergeCoassoc (k := k) (n := n) (L ++ [1]) f 1 1 R (by omega)).whisk []
    (splitWord L 1 f ++ splitWord (L ++ [f + 1]) 1 1)
    (o := some (eraseZeros (L ++ [f + 1, 2] ++ R))) wordAct_middleBase rfl rfl
  have e₂ := ip.whisk (mergeWord (L ++ [1]) f 2 ++ mergeWord (L ++ [1, f]) 1 1) []
    (o := some (eraseZeros (L ++ [f + 1, 2] ++ R))) (by simp [add_comm 1 f]) rfl rfl
  have m := whisk_mem (o := some (eraseZeros (L ++ [f + 1, 2] ++ R)))
    (mergeWord (L ++ [1]) f 2 ++ mergeWord (L ++ [1, f]) 1 1) [] hp.1
    (by simp [add_comm 1 f]) rfl rfl
  have m' := whisk_mem (o := some (eraseZeros (L ++ [f + 1, 2] ++ R)))
    (mergeWord (L ++ [1]) f 2 ++ mergeWord (L ++ [1, f]) 1 1) [] hp.2
    (by simp [add_comm 1 f]) rfl rfl
  simp only [tripleMiddle, tripleMiddleBack, placed, mergeRight, map_mul, map_one, Nat.reduceAdd,
    List.append_assoc, List.cons_append, List.nil_append, List.append_nil, add_comm 1 f,
    mul_assoc] at e₁ e₂ m m' ⊢
  have s := (FoamEq.mul_left m' e₁).mul_right m
  simp only [mul_assoc, one_mul] at s
  exact s.trans e₂

/-- The exchanges after the square, in the normal web. -/
theorem downLift_normal (hA : A + 1 ≤ n) (hf : f + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
      (mergeWord (L ++ [A + 1]) (f + 1) 1 ++ splitWord (L ++ [A + 1, f + 1]) 1 c ++
        mergeWord L A 1 ++ squareN (L ++ [A]) 1 1 f ++ splitWord (L ++ [A, f + 1]) 1 (1 + c))
      (digonWeb (L ++ [A + 1]) f c ++ eRung L A f 1)
      (downLift k L A f c R)
      (downConj k n L A f c R (squareN [A] 1 1 f) *
        whisk k (mergeWord L A 1) (splitWord (L ++ [A, f + 1]) 2 c)
          (tripleMiddle k (L ++ [A]) f (c :: R)) *
        digonSlide k n L A f c R) := by
  have aw := eRung_act (n := n) [] A f [] hA
  simp only [List.nil_append, List.append_nil] at aw
  have a₁ := wordAct_rungTwoLocal (n := n) (c := c)
  have b₁ : wordAct (webAct n) (splitWord [] 1 1) (some (eraseZeros [2])) =
      some (eraseZeros [1, 1]) := by simpa using wordAct_splitWord' (n := n) [] 1 1 [] (by simp)
  have a₂ : wordAct (webAct n) (splitWord [] 1 1) (some (eraseZeros [2, c])) =
      some (eraseZeros [1, 1, c]) := by
    simpa using wordAct_splitWord' (n := n) [] 1 1 [c] (by simp)
  have ea := slideWords_append_right (k := k) (M := []) (R := eraseZeros R) (eraseZeros L) aw a₁ a₂
  have es := slideWords_shift_right (k := k) (M := []) (R := eraseZeros R) (L := eraseZeros L) aw b₁
    (eraseZeros []) (eraseZeros [c])
  simp only [map_shift_splitWord, ← eraseZeros_append, List.nil_append, List.append_nil,
    List.cons_append] at es
  have hb := slideBack_mem (k := k) (M := []) (R := eraseZeros R) (eraseZeros L)
    (wordAct_conjLocal hA (wordAct_squareNLocal (n := n) (A := A) hf))
    (z := splitWord [] 1 c) (q := eraseZeros [c + 1]) (q' := eraseZeros [1, c])
    (by simpa using wordAct_splitWord' (n := n) [] 1 c [] (by simp [add_comm 1 c]))
  have hs := slideWords_mem (k := k) (M := []) (R := eraseZeros R) (eraseZeros L) aw a₁
  have hB := slideWords_mem (k := k) (M := []) (R := eraseZeros (c :: R)) (eraseZeros L) aw b₁
  simp only [List.map_append, List.length_nil, Nat.add_zero, List.append_nil] at ea hb hs hB
  simp only [List.nil_append, ← List.length_append, ← eraseZeros_append, eRung, squareN,
    List.map_append, map_shift_mergeWord, map_shift_splitWord, List.append_assoc, List.cons_append,
    List.append_nil] at ea es hb hs hB
  rw [es] at ea
  have w₂ : wordAct (webAct n) (splitWord (L ++ [A, f + 1]) 2 c)
      (some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))) =
      some (eraseZeros (L ++ [A, f + 1, 2] ++ c :: R)) := by
    rw [wordAct_splitWord' (L ++ [A, f + 1]) 2 c R (by simp [add_comm 2 c])]
    simp
  have e₁ := downLift_eq (k := k) (n := n) (L := L) (c := c) (R := R) hA hf
  have e₂ := (downBase_eq (k := k) (n := n) (L := L) (R := c :: R) hA hf).whisk []
    (splitWord (L ++ [A, f + 1]) 2 c) (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))) w₂
    rfl rfl
  have e₃ := ea.whisk (mergeRight (L ++ [A + 1]) f 1 1) []
    (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))) (by simp) rfl rfl
  have mb := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
    (mergeWord (L ++ [A + 1]) (f + 1) 1) (splitWord (L ++ [A, f + 1]) 1 (1 + c)) hb
    (wordAct_conjBase.trans (by simp)) rfl rfl
  have mc := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
    (mergeWord (L ++ [A + 1]) (f + 1) 1 ++ mergeWord L A 1 ++ squareN (L ++ [A]) 1 1 f) []
    (pieceCell_coassoc_mem (k := k) (n := n) (L ++ [A, f + 1]) 1 1 c R)
    (by simp [show 1 + 1 + c = c + 2 by omega]) rfl rfl
  have wP : wordAct (webAct n) (splitWord (L ++ [A]) 1 f ++ splitLeft (L ++ [A, f + 1]) 1 1 c)
      (some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))) =
      some (eraseZeros (L ++ [A, 1, f, 1] ++ 1 :: c :: R)) := by
    have h := wordAct_splitLeft (n := n) (L ++ [A, f + 1]) 1 1 c R
    simp only [show 1 + 1 + c = c + 2 by omega, List.append_assoc, List.cons_append,
      List.nil_append] at h
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [wordAct_append, h,
      wordAct_splitWord' (L ++ [A]) 1 f (1 :: 1 :: c :: R) (by simp [add_comm 1 f])]
    simp
  have mp := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
    (mergeWord (L ++ [A + 1]) (f + 1) 1)
    (splitWord (L ++ [A]) 1 f ++ splitLeft (L ++ [A, f + 1]) 1 1 c)
    (pieceCell_interchange_mem (k := k) (n := n) L (.merge A 1) [] (.merge f 1) (1 :: c :: R) hA
      (show f + 1 ≤ n by omega)).1 (wP.trans (by simp [Vertex.input])) rfl rfl
  have wC : wordAct (webAct n) (eRung L A f 1 ++ splitLeft (L ++ [A, f + 1]) 1 1 c)
      (some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))) =
      some (eraseZeros (L ++ [A + 1] ++ [f, 1, 1] ++ c :: R)) := by
    have h := wordAct_splitLeft (n := n) (L ++ [A, f + 1]) 1 1 c R
    simp only [show 1 + 1 + c = c + 2 by omega, List.append_assoc, List.cons_append,
      List.nil_append] at h
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [wordAct_append, h]
    simpa using eRung_act (n := n) L A f (1 :: 1 :: c :: R) hA
  have mC := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))) []
    (eRung L A f 1 ++ splitLeft (L ++ [A, f + 1]) 1 1 c)
    (mergeCoassoc_mem (k := k) (n := n) (L ++ [A + 1]) f 1 1 (c :: R) (by omega)) wC rfl rfl
  have mS := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
    (mergeRight (L ++ [A + 1]) f 1 1 ++ splitWord (L ++ [A + 1, f]) 1 1) [] hs (by simp) rfl rfl
  simp only [downLift, downConj, downBase, downBaseNormal, digonSlide, mergePastDigon,
    tripleMiddle, rungPastSplits, digonWeb, eRung, squareN, mergeLeft, mergeRight, splitLeft,
    splitRight, placed, map_mul, whisk_whisk, Nat.reduceAdd, List.map_append, map_shift_mergeWord,
    map_shift_splitWord, List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
    mul_assoc] at e₁ e₂ e₃ mb mc mp mC mS ⊢
  have s₁ := FoamEq.mul_left (mul_mem_cells mb (mul_mem_cells mc (mul_mem_cells mp mC))) e₃
  have s₂ := (FoamEq.mul_left (mul_mem_cells mb mc) e₂).mul_right mS
  simp only [mul_assoc] at s₁ s₂
  exact e₁.trans (s₁.trans s₂)

/-- The exchanges after the square are invertible. -/
theorem downLift_mul_back (hA : A + 1 ≤ n) (hf : f + 2 ≤ n) (hc : c + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
        (mergeWord (L ++ [A + 1]) (f + 1) 1 ++ splitWord (L ++ [A + 1, f + 1]) 1 c ++
          mergeWord L A 1 ++ squareN (L ++ [A]) 1 1 f ++ splitWord (L ++ [A, f + 1]) 1 (1 + c))
        (mergeWord (L ++ [A + 1]) (f + 1) 1 ++ splitWord (L ++ [A + 1, f + 1]) 1 c ++
          mergeWord L A 1 ++ squareN (L ++ [A]) 1 1 f ++ splitWord (L ++ [A, f + 1]) 1 (1 + c))
        (downLift k L A f c R * downLiftBack k L A f c R) 1 ∧
      downLiftBack k L A f c R ∈ foamCells k n (some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
        (digonWeb (L ++ [A + 1]) f c ++ eRung L A f 1)
        (mergeWord (L ++ [A + 1]) (f + 1) 1 ++ splitWord (L ++ [A + 1, f + 1]) 1 c ++
          mergeWord L A 1 ++ squareN (L ++ [A]) 1 1 f ++
          splitWord (L ++ [A, f + 1]) 1 (1 + c)) := by
  obtain ⟨hr, hr'⟩ := rungPastSplit_mem (k := k) (n := n) (L := L) (a := A) (b := f) (c := 1 + c)
    (R := R) hA
  have ir := (rungPastSplit_mul_back (k := k) (n := n) (L := L) (a := A) (b := f) (c := 1 + c)
    (R := R) hA).1
  obtain ⟨hl, hl'⟩ := rungLift_mem (k := k) (n := n) (L := L ++ [A + 1]) (e := f) (c := c) (R := R)
    (by omega)
  have il := rungLift_mul_rungLower (k := k) (n := n) (L := L ++ [A + 1]) (e := f) (R := R)
    (by omega) hc
  have hp := pieceCell_interchange_mem (k := k) (n := n) L (.merge A 1) [] (.merge f 1)
    ((c + 1) :: R) hA (show f + 1 ≤ n by omega)
  have ip := (pieceCell_interchange_mul (k := k) (n := n) L (.merge A 1) [] (.merge f 1)
    ((c + 1) :: R) hA (show f + 1 ≤ n by omega)).1
  have hC := mergeCoassoc_mem (k := k) (n := n) (L ++ [A + 1]) f 1 1 (c :: R) (by omega)
  have hC' := mergeAssoc_mem (k := k) (n := n) (L ++ [A + 1]) f 1 1 (c :: R) (by omega)
  have iC := mergeCoassoc_mul_mergeAssoc (k := k) (n := n) (L ++ [A + 1]) f 1 1 (c :: R) (by omega)
  simp only [show 1 + c + 1 = c + 2 by omega] at hr hr' ir
  simp only [Vertex.word, Vertex.input, Vertex.output, eraseZeros_nil, List.append_assoc,
    List.cons_append, List.nil_append, List.append_nil] at hp ip hl hl' il hC hC' iC hr hr' ir
  have wB : wordAct (webAct n) (eRung L A f 1)
      (some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))) =
      some (eraseZeros (L ++ (A + 1) :: f :: (c + 2) :: R)) := by
    simpa using eRung_act (n := n) L A f ((c + 2) :: R) hA
  have wL : wordAct (webAct n) (splitLeft (L ++ [A + 1, f]) 1 1 c ++ eRung L A f 1)
      (some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))) =
      some (eraseZeros (L ++ (A + 1) :: f :: 1 :: 1 :: c :: R)) := by
    have h := wordAct_splitLeft (n := n) (L ++ [A + 1, f]) 1 1 c R
    simp only [show 1 + 1 + c = c + 2 by omega, List.append_assoc, List.cons_append,
      List.nil_append] at h
    rw [wordAct_append, wB, h]
  have wP : wordAct (webAct n) (splitWord (L ++ [A]) 1 f ++ splitWord (L ++ [A, f + 1]) 1 (1 + c))
      (some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))) =
      some (eraseZeros (L ++ A :: 1 :: f :: 1 :: (c + 1) :: R)) := by
    rw [wordAct_append, wordAct_conjBase,
      wordAct_splitWord' (L ++ [A]) 1 f (1 :: (c + 1) :: R) (by simp [add_comm 1 f])]
    simp
  have m₁ := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
    (mergeWord (L ++ [A + 1]) (f + 1) 1 ++ splitWord (L ++ [A + 1, f + 1]) 1 c)
    (splitWord (L ++ [A]) 1 f ++ splitWord (L ++ [A, f + 1]) 1 (1 + c)) hp.1 wP rfl rfl
  have m₁' := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
    (mergeWord (L ++ [A + 1]) (f + 1) 1 ++ splitWord (L ++ [A + 1, f + 1]) 1 c)
    (splitWord (L ++ [A]) 1 f ++ splitWord (L ++ [A, f + 1]) 1 (1 + c)) hp.2 wP rfl rfl
  have m₂ := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
    (eRung (L ++ [A + 1]) (f + 1) c 1 ++ mergeWord (L ++ [A + 1]) f 1) [] hr (by simp) rfl rfl
  have m₂' := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
    (eRung (L ++ [A + 1]) (f + 1) c 1 ++ mergeWord (L ++ [A + 1]) f 1) [] hr' (by simp) rfl rfl
  have m₃ := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
    (mergeWord (L ++ [A + 1]) (f + 1) 1) (eRung L A f 1) hl wB rfl rfl
  have m₃' := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
    (mergeWord (L ++ [A + 1]) (f + 1) 1) (eRung L A f 1) hl' wB rfl rfl
  have m₄' := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))) []
    (splitLeft (L ++ [A + 1, f]) 1 1 c ++ eRung L A f 1) hC' wL rfl rfl
  have e₁ := ip.whisk (mergeWord (L ++ [A + 1]) (f + 1) 1 ++ splitWord (L ++ [A + 1, f + 1]) 1 c)
    (splitWord (L ++ [A]) 1 f ++ splitWord (L ++ [A, f + 1]) 1 (1 + c))
    (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))) wP rfl rfl
  have e₂ := ir.whisk (eRung (L ++ [A + 1]) (f + 1) c 1 ++ mergeWord (L ++ [A + 1]) f 1) []
    (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))) (by simp) rfl rfl
  have e₃ := il.whisk (mergeWord (L ++ [A + 1]) (f + 1) 1) (eRung L A f 1)
    (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))) wB rfl rfl
  have e₄ := iC.whisk [] (splitLeft (L ++ [A + 1, f]) 1 1 c ++ eRung L A f 1)
    (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))) wL rfl rfl
  simp only [downLift, downLiftBack, digonWeb, eRung, squareN, splitLeft, mergeLeft, mergeRight,
    placed, map_mul, map_one, whisk_whisk, Nat.reduceAdd, List.append_assoc, List.cons_append,
    List.nil_append, List.append_nil, add_comm 1 c, mul_assoc]
    at m₁ m₁' m₂ m₂' m₃ m₃' m₄' e₁ e₂ e₃ e₄ ⊢
  refine ⟨?_, mul_mem_cells m₄' (mul_mem_cells m₃' (mul_mem_cells m₂' m₁'))⟩
  have s₁ := (FoamEq.mul_left (mul_mem_cells m₁ (mul_mem_cells m₂ m₃)) e₄).mul_right
    (mul_mem_cells m₃' (mul_mem_cells m₂' m₁'))
  have s₂ := (FoamEq.mul_left (mul_mem_cells m₁ m₂) e₃).mul_right (mul_mem_cells m₂' m₁')
  have s₃ := (FoamEq.mul_left m₁ e₂).mul_right m₁'
  simp only [mul_assoc, one_mul] at s₁ s₂ s₃
  exact s₁.trans (s₂.trans (s₃.trans e₁))

/-- The inverse of the exchanges after the square, in the normal web. -/
theorem downLiftBack_normal (hA : A + 1 ≤ n) (hf : f + 2 ≤ n) (hc : c + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
      (digonWeb (L ++ [A + 1]) f c ++ eRung L A f 1)
      (mergeWord (L ++ [A + 1]) (f + 1) 1 ++ splitWord (L ++ [A + 1, f + 1]) 1 c ++
        mergeWord L A 1 ++ squareN (L ++ [A]) 1 1 f ++ splitWord (L ++ [A, f + 1]) 1 (1 + c))
      (downLiftBack k L A f c R)
      (digonSlideBack k n L A f c R *
        whisk k (mergeWord L A 1) (splitWord (L ++ [A, f + 1]) 2 c)
          (tripleMiddleBack k (L ++ [A]) f (c :: R)) *
        downConjBack k n L A f c R (squareN [A] 1 1 f)) := by
  have h := downLift_normal (k := k) (L := L) (c := c) (R := R) hA hf
  obtain ⟨hX, hX'⟩ := downLift_mul_back (k := k) (L := L) (R := R) hA hf hc
  have hN := wordAct_squareNLocal (n := n) (A := A) hf
  have hP := (downConj_mem (k := k) (L := L) (c := c) (R := R) hA hf hN).2
  have iP := (downConj_mul_back (k := k) (L := L) (c := c) (R := R) hA hf hc hN).2
  have iZ := (digonSlide_mul_back (k := k) (L := L) (c := c) (R := R) hA hf).2
  obtain ⟨hZ, hZ'⟩ := digonSlide_mem (k := k) (L := L) (c := c) (R := R) hA hf
  have w₂ : wordAct (webAct n) (splitWord (L ++ [A, f + 1]) 2 c)
      (some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))) =
      some (eraseZeros (L ++ [A] ++ [f + 1, 2] ++ c :: R)) := by
    rw [wordAct_splitWord' (L ++ [A, f + 1]) 2 c R (by simp [add_comm 2 c])]
    simp
  obtain ⟨hM, hM'⟩ := tripleMiddle_mem (k := k) (n := n) (L := L ++ [A]) (R := c :: R) hf
  have mM := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))) (mergeWord L A 1)
    (splitWord (L ++ [A, f + 1]) 2 c) hM w₂ rfl rfl
  have mM' := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))) (mergeWord L A 1)
    (splitWord (L ++ [A, f + 1]) 2 c) hM' w₂ rfl rfl
  have iM := (tripleMiddleBack_mul (k := k) (n := n) (L := L ++ [A]) (R := c :: R) hf).whisk
    (mergeWord L A 1) (splitWord (L ++ [A, f + 1]) 2 c)
    (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))) w₂ rfl rfl
  simp only [digonWeb, eRung, squareN, splitLeft, map_mul, map_one, Nat.reduceAdd, List.map_append,
    map_shift_mergeWord, map_shift_splitWord, List.append_assoc, List.cons_append,
    List.nil_append] at h hX hX' hP iP iZ hZ hZ' mM mM' iM ⊢
  have s₁ := (FoamEq.mul_left (mul_mem_cells hZ' mM') iP).mul_right (mul_mem_cells mM hZ)
  have s₂ := (FoamEq.mul_left hZ' iM).mul_right hZ
  simp only [mul_assoc, mul_one] at s₁ s₂
  refine FoamEq.inverse_congr hX' (mul_mem_cells (mul_mem_cells hZ' mM') hP) h hX ?_
  simp only [mul_assoc]
  exact s₁.trans (s₂.trans iZ)

end FoamCat
