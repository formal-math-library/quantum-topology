/-
The foams after the square in the term through `E_{i+1} E_{i+1} E_i`, the lowest split below.
-/
import Canon.Lemmas.FoamCategories.FoamKLR.Braid.DownSquare

/-!
# The exchanges after the square, the lowest split slid down

After the square on the lower pair come an exchange of two merges, the slide of a rung past a
split and the lift of two rungs `E_{i+1} E_{i+1}` to a digon. The split slides down through them.

* `FoamCat.downLift`: the composite; `FoamCat.downLift_eq`: the split slid down.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The exchanges after the square and the lift to the digon. -/
noncomputable def downLift (k : Type u) [CommRing k] (L : List ℕ) (A f c : ℕ) (R : List ℕ) :
    FoamCell k :=
  whisk k (mergeWord (L ++ [A + 1]) (f + 1) 1 ++ splitWord (L ++ [A + 1, f + 1]) 1 c)
      (splitWord (L ++ [A, f + 1]) 1 (1 + c))
      (placed k [] L (.interchange (.merge A 1) [] (.merge f 1)) ((c + 1) :: R)
        (splitWord (L ++ [A]) 1 f)) *
    whisk k (eRung (L ++ [A + 1]) (f + 1) c 1 ++ mergeWord (L ++ [A + 1]) f 1) []
      (rungPastSplit k L A f (1 + c) R) *
    whisk k (mergeWord (L ++ [A + 1]) (f + 1) 1) (eRung L A f 1) (rungLift k (L ++ [A + 1]) f c R) *
    whisk k [] (splitLeft (L ++ [A + 1, f]) 1 1 c ++ eRung L A f 1)
      (mergeCoassoc k (L ++ [A + 1]) f 1 1 (c :: R))

/-- A rung slid past the two splits below it. -/
noncomputable def rungPastSplits (k : Type u) [CommRing k] (n : ℕ) (L : List ℕ) (A f c : ℕ)
    (R : List ℕ) : FoamCell k :=
  slideWords k n (eraseZeros L) (eRung [] A f 1) (eraseZeros [A, f + 1]) [] (eraseZeros R)
    (splitLeft [] 1 1 c) (eraseZeros [c + 2])

variable {L : List ℕ} {A f c : ℕ} {R : List ℕ}

/-- The exchange of the lower rung with the split, from the slide back. -/
theorem mergeExchange_slideBack (hA : A + 1 ≤ n) (hf : f + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, f + 1, 1, c + 1] ++ R)))
      (splitWord (L ++ [A + 1, f + 1]) 1 c ++ mergeWord L A 1 ++ squareN (L ++ [A]) 1 1 f)
      (mergeWord (L ++ [A + 1]) f 1 ++ splitWord (L ++ [A + 1, f, 1]) 1 c ++ eRung L A f 1)
      (whisk k (splitWord (L ++ [A + 1, f + 1]) 1 c) []
          (placed k [] L (.interchange (.merge A 1) [] (.merge f 1)) ((c + 1) :: R)
            (splitWord (L ++ [A]) 1 f)) *
        whisk k [] (eRung L A f 1)
          (pieceCell k (L ++ [A + 1]) (.interchangeInv (.merge f 1) [] (.split 1 c)) R))
      (slideBack k n (eraseZeros L) (mergeWord [] A 1 ++ squareN [A] 1 1 f)
          (eraseZeros [A, f + 1, 1]) [] (eraseZeros R) (splitWord [] 1 c) (eraseZeros [c + 1]) *
        whisk k [] (splitWord (L ++ [A, f + 1, 1]) 1 c)
          (placed k [] L (.interchange (.merge A 1) [] (.merge f 1)) (1 :: c :: R)
            (splitWord (L ++ [A]) 1 f)) *
        whisk k (mergeWord (L ++ [A + 1]) f 1) []
          (slideWords k n (eraseZeros L) (eRung [] A f 1) (eraseZeros [A, f + 1, 1]) []
            (eraseZeros R) (splitWord [] 1 c) (eraseZeros [c + 1]))) := by
  have hN := wordAct_squareNLocal (n := n) (A := A) hf
  have hwN := wordAct_conjLocal hA hN
  have av := eRung_act (n := n) [] A f [1] hA
  simp only [List.nil_append, List.cons_append] at av
  have au : wordAct (webAct n) (mergeWord [A + 1] f 1) (some (eraseZeros [A + 1, f, 1])) =
      some (eraseZeros [A + 1, f + 1]) := by
    simpa using wordAct_mergeWord' [A + 1] f 1 [] rfl (show f + 1 ≤ n by omega)
  have hwy : wordAct (webAct n) (mergeWord [A + 1] f 1 ++ eRung [] A f 1)
      (some (eraseZeros [A, f + 1, 1])) = some (eraseZeros [A + 1, f + 1]) :=
    wordAct_append_of_eq av au
  have hz : wordAct (webAct n) (splitWord [] 1 c) (some (eraseZeros [c + 1])) =
      some (eraseZeros [1, c]) := by
    simpa using wordAct_splitWord' (n := n) [] 1 c [] (by simp [add_comm 1 c])
  have hp := pieceCell_interchange_mem (k := k) (n := n) [] (.merge A 1) [] (.merge f 1) [] hA
    (show f + 1 ≤ n by omega)
  simp only [Vertex.word, Vertex.input, Vertex.output, eraseZeros_nil, List.cons_append,
    List.nil_append, List.append_nil] at hp
  have hσ : placed k [] [] (.interchange (.merge A 1) [] (.merge f 1)) [] (splitWord [A] 1 f) ∈
      foamCells k n (some (eraseZeros [A, f + 1, 1])) (mergeWord [] A 1 ++ squareN [A] 1 1 f)
        (mergeWord [A + 1] f 1 ++ eRung [] A f 1) := by
    refine placed_mem _ _ hp.1 ?_ (by simp [squareN]) (by simp [eRung])
    rw [wordAct_splitWord' [A] 1 f [1] (by simp [add_comm 1 f])]
    simp
  have nat := slideBack_natural_left (k := k) (L := eraseZeros L) (M := []) (R := eraseZeros R) hwN
    hwy hz hσ
  have es := slideWords_append_left (k := k) (L := eraseZeros L) (M := []) (R := eraseZeros R)
    (w := mergeWord [A + 1] f 1) (splitWord [] 1 c) (eraseZeros [c + 1]) av au
  have he := slideWords_word (k := k) (n := n) (u := .merge f 1) (v := .split 1 c)
    (show f + 1 ≤ n by omega) trivial L [A + 1] [] [] [] [] R (p := eraseZeros [A + 1, f, 1])
    (q := eraseZeros [c + 1]) (by simp [Vertex.input]) (by simp [Vertex.input, add_comm 1 c])
  simp only [Vertex.word, List.append_nil, List.nil_append, eraseZeros_nil] at he
  rw [he] at es
  have iy := (slideWords_mul_slideBack (k := k) (M := []) (R := eraseZeros R) (eraseZeros L) hwy
    hz).2
  rw [es] at iy
  have hby := slideBack_mem (k := k) (M := []) (R := eraseZeros R) (eraseZeros L) hwy hz
  have hB := slideWords_mem (k := k) (M := []) (R := eraseZeros R) (eraseZeros L) av hz
  have hbN := slideBack_mem (k := k) (M := []) (R := eraseZeros R) (eraseZeros L) hwN hz
  have hi := pieceCell_interchange_mem (k := k) (n := n) (L ++ [A + 1]) (.merge f 1) []
    (.split 1 c) R (show f + 1 ≤ n by omega) trivial
  have ie := (pieceCell_interchange_mul (k := k) (n := n) (L ++ [A + 1]) (.merge f 1) []
    (.split 1 c) R (show f + 1 ≤ n by omega) trivial).1
  have hP := pieceCell_interchange_mem (k := k) (n := n) L (.merge A 1) [] (.merge f 1)
    ((c + 1) :: R) hA (show f + 1 ≤ n by omega)
  simp only [Vertex.word, Vertex.input, Vertex.output, eraseZeros_nil, List.append_assoc,
    List.cons_append, List.nil_append, List.append_nil] at hi ie hP
  have wB : wordAct (webAct n) (eRung L A f 1)
      (some (eraseZeros (L ++ [A, f + 1, 1, c + 1] ++ R))) =
      some (eraseZeros (L ++ [A + 1, f, 1, 1 + c] ++ R)) := by
    have := eRung_act (n := n) L A f (1 :: (c + 1) :: R) hA
    simpa [add_comm 1 c] using this
  have mI := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, 1, c + 1] ++ R))) [] (eRung L A f 1)
    hi.2 (wB.trans (by simp)) rfl rfl
  have e₁ := ie.whisk [] (eRung L A f 1) (o := some (eraseZeros (L ++ [A, f + 1, 1, c + 1] ++ R)))
    (wB.trans (by simp)) rfl rfl
  have mP := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, 1, c + 1] ++ R)))
    (splitWord (L ++ [A + 1, f + 1]) 1 c) (splitWord (L ++ [A]) 1 f) hP.1
    (by
      rw [wordAct_splitWord' (L ++ [A]) 1 f (1 :: (c + 1) :: R) (by simp [add_comm 1 f])]
      simp) rfl rfl
  simp only [List.length_nil, Nat.add_zero, List.nil_append, List.append_nil] at nat iy hby hB hbN
  simp only [← List.length_append, ← eraseZeros_append, eRung, squareN, placed, map_mul, map_one,
    sheeted_whisk, sheeted_pieceCell', whisk_whisk, List.map_append, List.map_nil,
    map_shift_mergeWord, map_shift_splitWord, List.append_assoc, List.cons_append,
    List.nil_append, List.append_nil, mul_assoc] at nat iy hby hB hbN e₁ mI mP ⊢
  have hB' := whisk_mem (o := some (eraseZeros (L ++ A :: (f + 1) :: 1 :: (c + 1) :: R)))
    (mergeWord (L ++ [A + 1]) f 1) [] hB (by simp) rfl rfl
  simp only [List.append_nil] at hB'
  have s₀ := iy.symm.mul_right mI
  have s₁ := FoamEq.mul_left (mul_mem_cells hby hB') e₁
  simp only [mul_assoc, one_mul, mul_one] at s₀ s₁
  have s₂ := FoamEq.mul_left mP (s₀.trans s₁)
  have s₃ := nat.mul_right hB'
  simp only [mul_assoc] at s₂ s₃
  exact s₂.trans s₃

/-- The slide of the rung past two splits, joined into a seam crossing. -/
theorem rungSlides_coassoc (hA : A + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
      (eRung L A f 1 ++ splitRight (L ++ [A, f + 1]) 1 1 c)
      (splitLeft (L ++ [A + 1, f]) 1 1 c ++ eRung L A f 1)
      (whisk k [] (splitWord (L ++ [A, f + 1]) 1 (1 + c))
          (slideWords k n (eraseZeros L) (eRung [] A f 1) (eraseZeros [A, f + 1, 1]) []
            (eraseZeros R) (splitWord [] 1 c) (eraseZeros [c + 1])) *
        whisk k (splitWord (L ++ [A + 1, f, 1]) 1 c) [] (rungPastSplit k L A f (1 + c) R) *
        whisk k [] (eRung L A f 1) (pieceCell k (L ++ [A + 1, f]) (.coassoc 1 1 c) R))
      (whisk k (eRung L A f 1) [] (pieceCell k (L ++ [A, f + 1]) (.coassoc 1 1 c) R) *
        rungPastSplits k n L A f c R) := by
  have aw := eRung_act (n := n) [] A f [] hA
  simp only [List.nil_append, List.append_nil] at aw
  have a₁ : wordAct (webAct n) (splitWord [] 1 (1 + c)) (some (eraseZeros [c + 2])) =
      some (eraseZeros [1, c + 1]) := by
    simpa [add_comm 1 c] using wordAct_splitWord' (n := n) [] 1 (1 + c) []
      (by simp [show 1 + (1 + c) = c + 2 by omega])
  have a₂ : wordAct (webAct n) (splitWord [1] 1 c) (some (eraseZeros [1, c + 1])) =
      some (eraseZeros [1, 1, c]) := by
    simpa using wordAct_splitWord' (n := n) [1] 1 c [] (by simp [add_comm 1 c])
  have ea := slideWords_append_right (k := k) (M := []) (R := eraseZeros R) (eraseZeros L) aw a₁ a₂
  rw [← slideWords_eRung_far (k := k) (n := n) (L := L) (R := R) hA] at ea
  have hr := slideWords_eRung_split (k := k) (n := n) (L := L) (a := A) (b := f) (c := 1 + c)
    (R := R) hA
  simp only [show 1 + c + 1 = c + 2 by omega] at hr
  rw [hr] at ea
  have hσ := pieceCell_coassoc_mem (k := k) (n := n) [] 1 1 c []
  simp only [show 1 + 1 + c = c + 2 by omega, List.nil_append, List.append_nil] at hσ
  have hzR := wordAct_splitRight (n := n) [] 1 1 c []
  have hzL := wordAct_splitLeft (n := n) [] 1 1 c []
  simp only [show 1 + 1 + c = c + 2 by omega, List.nil_append, List.append_nil] at hzR hzL
  have nat := slideWords_natural_right (k := k) (L := eraseZeros L) (M := []) (R := eraseZeros R)
    aw hzR hzL hσ
  have hco := pieceCell_coassoc_mem (k := k) (n := n) (L ++ [A + 1, f]) 1 1 c R
  have m := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))) [] (eRung L A f 1)
    hco
    (by
      have := eRung_act (n := n) L A f ((c + 2) :: R) hA
      simpa [show 1 + 1 + c = c + 2 by omega] using this) rfl rfl
  simp only [List.length_nil, Nat.add_zero, List.append_nil] at ea nat
  simp only [← List.length_append, ← eraseZeros_append, rungPastSplits, eRung, splitRight,
    splitLeft, Nat.reduceAdd, sheeted_pieceCell', List.map_append, map_shift_mergeWord,
    map_shift_splitWord, List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
    mul_assoc] at ea nat m ⊢
  have s := ea.symm.mul_right m
  simp only [mul_assoc] at s
  exact s.trans nat.symm

/-- The split slid down through the exchanges and the lift. -/
theorem downLift_eq (hA : A + 1 ≤ n) (hf : f + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
      (mergeWord (L ++ [A + 1]) (f + 1) 1 ++ splitWord (L ++ [A + 1, f + 1]) 1 c ++
        mergeWord L A 1 ++ squareN (L ++ [A]) 1 1 f ++ splitWord (L ++ [A, f + 1]) 1 (1 + c))
      (mergeRight (L ++ [A + 1]) f 1 1 ++ splitLeft (L ++ [A + 1, f]) 1 1 c ++ eRung L A f 1)
      (downLift k L A f c R)
      (whisk k (mergeWord (L ++ [A + 1]) (f + 1) 1) (splitWord (L ++ [A, f + 1]) 1 (1 + c))
          (slideBack k n (eraseZeros L) (mergeWord [] A 1 ++ squareN [A] 1 1 f)
            (eraseZeros [A, f + 1, 1]) [] (eraseZeros R) (splitWord [] 1 c) (eraseZeros [c + 1])) *
        whisk k (mergeWord (L ++ [A + 1]) (f + 1) 1 ++ mergeWord L A 1 ++
            squareN (L ++ [A]) 1 1 f) [] (pieceCell k (L ++ [A, f + 1]) (.coassoc 1 1 c) R) *
        whisk k [] (splitLeft (L ++ [A, f + 1]) 1 1 c)
          (whisk k (mergeWord (L ++ [A + 1]) (f + 1) 1) []
              (placed k [] L (.interchange (.merge A 1) [] (.merge f 1)) (1 :: c :: R)
                (splitWord (L ++ [A]) 1 f)) *
            whisk k [] (eRung L A f 1) (mergeCoassoc k (L ++ [A + 1]) f 1 1 (c :: R))) *
        whisk k (mergeRight (L ++ [A + 1]) f 1 1) [] (rungPastSplits k n L A f c R)) := by
  have hN := wordAct_squareNLocal (n := n) (A := A) hf
  have hwN := wordAct_conjLocal hA hN
  have hz : wordAct (webAct n) (splitWord [] 1 c) (some (eraseZeros [c + 1])) =
      some (eraseZeros [1, c]) := by
    simpa using wordAct_splitWord' (n := n) [] 1 c [] (by simp [add_comm 1 c])
  have aw := eRung_act (n := n) [] A f [] hA
  simp only [List.nil_append, List.append_nil] at aw
  have hzL := wordAct_splitLeft (n := n) [] 1 1 c []
  simp only [show 1 + 1 + c = c + 2 by omega, List.nil_append, List.append_nil] at hzL
  have hbN := slideBack_mem (k := k) (M := []) (R := eraseZeros R) (eraseZeros L) hwN hz
  have hSL : rungPastSplits k n L A f c R ∈ _ :=
    slideWords_mem (k := k) (M := []) (R := eraseZeros R) (eraseZeros L) aw hzL
  obtain ⟨hr, -⟩ := rungPastSplit_mem (k := k) (n := n) (L := L) (a := A) (b := f) (c := 1 + c)
    (R := R) hA
  simp only [show 1 + c + 1 = c + 2 by omega, List.append_assoc, List.cons_append,
    List.nil_append] at hr
  have hi := pieceCell_interchange_mem (k := k) (n := n) (L ++ [A + 1]) (.merge f 1) []
    (.split 1 c) R (show f + 1 ≤ n by omega) trivial
  have hP := pieceCell_interchange_mem (k := k) (n := n) L (.merge A 1) [] (.merge f 1)
    ((c + 1) :: R) hA (show f + 1 ≤ n by omega)
  have hP' := pieceCell_interchange_mem (k := k) (n := n) L (.merge A 1) [] (.merge f 1)
    (1 :: c :: R) hA (show f + 1 ≤ n by omega)
  have hco := pieceCell_coassoc_mem (k := k) (n := n) (L ++ [A + 1, f]) 1 1 c R
  have hco₀ := pieceCell_coassoc_mem (k := k) (n := n) (L ++ [A, f + 1]) 1 1 c R
  simp only [Vertex.word, Vertex.input, Vertex.output, eraseZeros_nil, List.append_assoc,
    List.cons_append, List.nil_append, List.append_nil, show 1 + 1 + c = c + 2 by omega]
    at hi hP hP' hco hco₀
  simp only [List.length_nil, Nat.add_zero, List.append_nil] at hbN hSL
  simp only [← List.length_append, ← eraseZeros_append, eRung, List.map_append,
    map_shift_mergeWord, map_shift_splitWord, squareN, splitLeft, List.append_assoc,
    List.cons_append, List.nil_append, List.append_nil] at hbN hSL
  -- the webs between
  have wS : wordAct (webAct n) (splitWord (L ++ [A, f + 1]) 1 (1 + c))
      (some (eraseZeros (L ++ A :: (f + 1) :: (c + 2) :: R))) =
      some (eraseZeros (L ++ A :: (f + 1) :: 1 :: (c + 1) :: R)) := by
    simpa using wordAct_conjBase (n := n) (L := L) (A := A) (f := f) (c := c) (R := R)
  have wB : wordAct (webAct n) (eRung L A f 1)
      (some (eraseZeros (L ++ A :: (f + 1) :: (c + 2) :: R))) =
      some (eraseZeros (L ++ (A + 1) :: f :: (c + 2) :: R)) := by
    simpa using eRung_act (n := n) L A f ((c + 2) :: R) hA
  have wBS : wordAct (webAct n) (eRung L A f 1 ++ splitWord (L ++ [A, f + 1]) 1 (1 + c))
      (some (eraseZeros (L ++ A :: (f + 1) :: (c + 2) :: R))) =
      some (eraseZeros (L ++ (A + 1) :: f :: 1 :: (1 + c) :: R)) := by
    rw [wordAct_append, wS]
    simpa [add_comm 1 c] using eRung_act (n := n) L A f (1 :: (c + 1) :: R) hA
  have wR : wordAct (webAct n) (splitRight (L ++ [A, f + 1]) 1 1 c)
      (some (eraseZeros (L ++ A :: (f + 1) :: (c + 2) :: R))) =
      some (eraseZeros (L ++ A :: (f + 1) :: 1 :: 1 :: c :: R)) := by
    have := wordAct_splitRight (n := n) (L ++ [A, f + 1]) 1 1 c R
    simpa [show 1 + 1 + c = c + 2 by omega] using this
  have wBL : wordAct (webAct n) (eRung L A f 1 ++ splitLeft (L ++ [A, f + 1]) 1 1 c)
      (some (eraseZeros (L ++ A :: (f + 1) :: (c + 2) :: R))) =
      some (eraseZeros (L ++ [A + 1] ++ [f, 1, 1] ++ c :: R)) := by
    have h := wordAct_splitLeft (n := n) (L ++ [A, f + 1]) 1 1 c R
    simp only [show 1 + 1 + c = c + 2 by omega, List.append_assoc, List.cons_append,
      List.nil_append] at h
    rw [wordAct_append, h]
    simpa using eRung_act (n := n) L A f (1 :: 1 :: c :: R) hA
  -- the exchanges
  have hmc := mergeCoassoc_mem (k := k) (n := n) (L ++ [A + 1]) f 1 1 (c :: R) (by omega)
  have ex := (FoamEq.exchange hr wBS hi.2).symm.whisk (mergeWord (L ++ [A + 1]) (f + 1) 1) []
    (o := some (eraseZeros (L ++ A :: (f + 1) :: (c + 2) :: R))) rfl rfl rfl
  have mσ' := whisk_mem (o := some (eraseZeros (L ++ A :: (f + 1) :: 1 :: 1 :: c :: R)))
    (mergeWord (L ++ [A + 1]) (f + 1) 1) (splitWord (L ++ [A]) 1 f) hP'.1
    (by
      rw [wordAct_splitWord' (L ++ [A]) 1 f (1 :: 1 :: c :: R) (by simp [add_comm 1 f])]
      simp) rfl rfl
  have ex₁ := FoamEq.exchange hco₀ wR mσ'
  have ex₂ := (FoamEq.exchange hSL (by simpa [eRung, splitLeft] using wBL) hmc).symm
  have e₂ := (mergeExchange_slideBack (k := k) (L := L) (c := c) (R := R) hA hf).whisk
    (mergeWord (L ++ [A + 1]) (f + 1) 1) (splitWord (L ++ [A, f + 1]) 1 (1 + c))
    (o := some (eraseZeros (L ++ A :: (f + 1) :: (c + 2) :: R))) (wS.trans (by simp)) rfl rfl
  have e₃ := (rungSlides_coassoc (k := k) (n := n) (L := L) (f := f) (c := c) (R := R) hA).whisk
    (mergeWord (L ++ [A + 1]) (f + 1) 1 ++ mergeWord (L ++ [A + 1]) f 1) []
    (o := some (eraseZeros (L ++ A :: (f + 1) :: (c + 2) :: R))) (by simp) rfl rfl
  -- the factors
  have mP := whisk_mem (o := some (eraseZeros (L ++ A :: (f + 1) :: (c + 2) :: R)))
    (mergeWord (L ++ [A + 1]) (f + 1) 1 ++ splitWord (L ++ [A + 1, f + 1]) 1 c)
    (splitWord (L ++ [A]) 1 f ++ splitWord (L ++ [A, f + 1]) 1 (1 + c)) hP.1
    (by
      rw [wordAct_append, wS,
        wordAct_splitWord' (L ++ [A]) 1 f (1 :: (c + 1) :: R) (by simp [add_comm 1 f])]
      simp) rfl rfl
  have mco := whisk_mem (o := some (eraseZeros (L ++ A :: (f + 1) :: (c + 2) :: R)))
    (mergeWord (L ++ [A + 1]) (f + 1) 1 ++ mergeWord (L ++ [A + 1]) f 1) (eRung L A f 1) hco wB
    rfl rfl
  have wL1 : wordAct (webAct n) (splitLeft (L ++ [A + 1, f]) 1 1 c ++ eRung L A f 1)
      (some (eraseZeros (L ++ A :: (f + 1) :: (c + 2) :: R))) =
      some (eraseZeros (L ++ [A + 1] ++ [f, 1, 1] ++ c :: R)) := by
    have h := wordAct_splitLeft (n := n) (L ++ [A + 1, f]) 1 1 c R
    simp only [show 1 + 1 + c = c + 2 by omega, List.append_assoc, List.cons_append,
      List.nil_append] at h
    rw [wordAct_append, wB, h]
    simp
  have mMC := whisk_mem (o := some (eraseZeros (L ++ A :: (f + 1) :: (c + 2) :: R))) []
    (splitLeft (L ++ [A + 1, f]) 1 1 c ++ eRung L A f 1) hmc wL1 rfl rfl
  have mr := whisk_mem (o := some (eraseZeros (L ++ A :: (f + 1) :: (c + 2) :: R)))
    (mergeWord (L ++ [A + 1]) (f + 1) 1 ++ mergeWord (L ++ [A + 1]) f 1 ++
      splitWord (L ++ [A + 1, f, 1]) 1 c) [] hr (by simp) rfl rfl
  have mb := whisk_mem (o := some (eraseZeros (L ++ A :: (f + 1) :: (c + 2) :: R)))
    (mergeWord (L ++ [A + 1]) (f + 1) 1) (splitWord (L ++ [A, f + 1]) 1 (1 + c)) hbN
    (wS.trans (by simp)) rfl rfl
  have mσ := whisk_mem (o := some (eraseZeros (L ++ A :: (f + 1) :: (c + 2) :: R))) []
    (splitRight (L ++ [A, f + 1]) 1 1 c) mσ' wR rfl rfl
  have mc₀ := whisk_mem (o := some (eraseZeros (L ++ A :: (f + 1) :: (c + 2) :: R)))
    (mergeWord (L ++ [A + 1]) (f + 1) 1 ++ mergeWord L A 1 ++ squareN (L ++ [A]) 1 1 f) [] hco₀
    (by simp) rfl rfl
  have mσ₀ := whisk_mem (o := some (eraseZeros (L ++ A :: (f + 1) :: (c + 2) :: R))) []
    (splitLeft (L ++ [A, f + 1]) 1 1 c) mσ'
    (by
      have := wordAct_splitLeft (n := n) (L ++ [A, f + 1]) 1 1 c R
      simpa [show 1 + 1 + c = c + 2 by omega] using this) rfl rfl
  have mS := whisk_mem (o := some (eraseZeros (L ++ A :: (f + 1) :: (c + 2) :: R)))
    (mergeWord (L ++ [A + 1]) (f + 1) 1 ++ mergeWord (L ++ [A + 1]) f 1) [] hSL (by simp) rfl rfl
  simp only [downLift, rungLift, eRung, squareN, mergeLeft, mergeRight, splitLeft, splitRight,
    placed, map_mul, whisk_whisk, List.append_assoc, List.cons_append, List.nil_append,
    List.append_nil, Nat.reduceAdd, mul_assoc]
    at ex ex₁ ex₂ e₂ e₃ mP mco mMC mr mb mσ mc₀ mσ₀ mS ⊢
  have s₁ := (FoamEq.mul_left mP ex).mul_right (mul_mem_cells mco mMC)
  have s₂ := e₂.mul_right (mul_mem_cells mr (mul_mem_cells mco mMC))
  have s₃ := (FoamEq.mul_left (mul_mem_cells mb mσ) e₃).mul_right mMC
  have s₄ := (FoamEq.mul_left mb ex₁).mul_right (mul_mem_cells mS mMC)
  have s₅ := FoamEq.mul_left (mul_mem_cells mb (mul_mem_cells mc₀ mσ₀)) ex₂
  simp only [mul_assoc] at s₁ s₂ s₃ s₄ s₅
  exact s₁.trans (s₂.trans (s₃.trans (s₄.trans s₅)))

end FoamCat
