/-
The rung `E_i` slid past the digon of `E_{i+1} E_{i+1}`.
-/
import Canon.Lemmas.FoamCategories.FoamKLR.Braid.DownBase

/-!
# The rung `E_i` slid past the digon of `E_{i+1} E_{i+1}`

The merge of `A`, `1` slides past the rung `2` and its digon, then the rung `E_i` slides past
the lowest split. The cap and cup on the digon pass these slides.

* `FoamCat.digonSlide`, `FoamCat.digonSlideBack`: the slide and its inverse.
* `FoamCat.digonSlide_capCup`: the cap and cup pass it.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The inverse of `mergePastDigon`. -/
noncomputable def mergePastDigonBack (k : Type u) [CommRing k] (n : ℕ) (L : List ℕ) (A f : ℕ)
    (R : List ℕ) : FoamCell k :=
  whisk k (mergeWord (L ++ [A + 1]) f 2) (splitWord (L ++ [A]) 1 f)
      (slideBack k n (eraseZeros L) (mergeWord [] A 1) (eraseZeros [A, 1]) [] (eraseZeros R)
        (mergeWord [f] 1 1 ++ splitWord [f] 1 1) (eraseZeros [f, 2])) *
    placed k [] L (.interchangeInv (.merge A 1) [] (.merge f 2)) R
      (mergeWord (L ++ [A, 1, f]) 1 1 ++ splitWord (L ++ [A, 1, f]) 1 1 ++
        splitWord (L ++ [A]) 1 f)

/-- The slide of the rung `E_i` past the rung `2`, its digon and the lowest split. -/
noncomputable def digonSlide (k : Type u) [CommRing k] (n : ℕ) (L : List ℕ) (A f c : ℕ)
    (R : List ℕ) : FoamCell k :=
  whisk k [] (splitWord (L ++ [A, f + 1]) 2 c) (mergePastDigon k n L A f (c :: R)) *
    whisk k (mergeWord (L ++ [A + 1]) f 2 ++ mergeWord (L ++ [A + 1, f]) 1 1 ++
        splitWord (L ++ [A + 1, f]) 1 1) []
      (slideWords k n (eraseZeros L) (eRung [] A f 1) (eraseZeros [A, f + 1]) [] (eraseZeros R)
        (splitWord [] 2 c) (eraseZeros [c + 2]))

/-- The inverse of `digonSlide`. -/
noncomputable def digonSlideBack (k : Type u) [CommRing k] (n : ℕ) (L : List ℕ) (A f c : ℕ)
    (R : List ℕ) : FoamCell k :=
  whisk k (mergeWord (L ++ [A + 1]) f 2 ++ mergeWord (L ++ [A + 1, f]) 1 1 ++
        splitWord (L ++ [A + 1, f]) 1 1) []
      (slideBack k n (eraseZeros L) (eRung [] A f 1) (eraseZeros [A, f + 1]) [] (eraseZeros R)
        (splitWord [] 2 c) (eraseZeros [c + 2])) *
    whisk k [] (splitWord (L ++ [A, f + 1]) 2 c) (mergePastDigonBack k n L A f (c :: R))

variable {L : List ℕ} {A f c : ℕ} {R : List ℕ}

/-- The labels above the digon. -/
theorem wordAct_digonLocal (hn : 2 ≤ n) :
    wordAct (webAct n) (mergeWord [f] 1 1 ++ splitWord [f] 1 1) (some (eraseZeros [f, 2])) =
      some (eraseZeros [f, 2]) := by
  rw [wordAct_append, wordAct_splitWord' [f] 1 1 [] (by simp),
    wordAct_mergeWord' [f] 1 1 [] (by simp) hn]
  simp

/-- The labels of the slide past the rung `2`. -/
theorem wordAct_rungTwoLocal :
    wordAct (webAct n) (splitWord [] 2 c) (some (eraseZeros [c + 2])) =
      some (eraseZeros [2, c]) := by
  simpa using wordAct_splitWord' (n := n) [] 2 c [] (by simp [add_comm 2 c])

/-- The merge slides past the digon by foams. -/
theorem mergePastDigon_mem (hA : A + 1 ≤ n) (hf : f + 2 ≤ n) :
    mergePastDigon k n L A f R ∈ foamCells k n (some (eraseZeros (L ++ [A, f + 1, 2] ++ R)))
        (mergeWord L A 1 ++ mergeWord (L ++ [A, 1]) f 2 ++ mergeWord (L ++ [A, 1, f]) 1 1 ++
          splitWord (L ++ [A, 1, f]) 1 1 ++ splitWord (L ++ [A]) 1 f)
        (mergeWord (L ++ [A + 1]) f 2 ++ mergeWord (L ++ [A + 1, f]) 1 1 ++
          splitWord (L ++ [A + 1, f]) 1 1 ++ eRung L A f 1) ∧
      mergePastDigonBack k n L A f R ∈ foamCells k n (some (eraseZeros (L ++ [A, f + 1, 2] ++ R)))
        (mergeWord (L ++ [A + 1]) f 2 ++ mergeWord (L ++ [A + 1, f]) 1 1 ++
          splitWord (L ++ [A + 1, f]) 1 1 ++ eRung L A f 1)
        (mergeWord L A 1 ++ mergeWord (L ++ [A, 1]) f 2 ++ mergeWord (L ++ [A, 1, f]) 1 1 ++
          splitWord (L ++ [A, 1, f]) 1 1 ++ splitWord (L ++ [A]) 1 f) := by
  have ap : wordAct (webAct n) (mergeWord [] A 1) (some (eraseZeros [A, 1])) =
      some (eraseZeros [A + 1]) := by simpa using wordAct_mergeWord' [] A 1 [] rfl hA
  have hD := wordAct_digonLocal (n := n) (f := f) (by omega)
  have hs := slideWords_mem (k := k) (M := []) (R := eraseZeros R) (eraseZeros L) ap hD
  have hb := slideBack_mem (k := k) (M := []) (R := eraseZeros R) (eraseZeros L) ap hD
  have hp := pieceCell_interchange_mem (k := k) (n := n) L (.merge A 1) [] (.merge f 2) R hA hf
  simp only [List.map_append, List.length_nil, Nat.add_zero, List.append_nil] at hs hb
  simp only [← List.length_append, ← eraseZeros_append, map_shift_mergeWord, map_shift_splitWord,
    List.append_assoc, List.cons_append, List.nil_append, List.append_nil] at hs hb
  simp only [Vertex.word, Vertex.input, Vertex.output, eraseZeros_nil, List.append_assoc,
    List.cons_append, List.nil_append, List.append_nil] at hp
  have w₁ : wordAct (webAct n) (splitWord (L ++ [A]) 1 f)
      (some (eraseZeros (L ++ [A, f + 1, 2] ++ R))) =
      some (eraseZeros (L ++ [A, 1, f, 2] ++ R)) := by
    rw [wordAct_splitWord' (L ++ [A]) 1 f (2 :: R) (by simp [add_comm 1 f])]
    simp
  have w₂ : wordAct (webAct n) (mergeWord (L ++ [A, 1, f]) 1 1 ++
        splitWord (L ++ [A, 1, f]) 1 1 ++ splitWord (L ++ [A]) 1 f)
      (some (eraseZeros (L ++ [A, f + 1, 2] ++ R))) =
      some (eraseZeros (L ++ [A, 1, f, 2] ++ R)) := by
    rw [wordAct_append, w₁, wordAct_append,
      wordAct_splitWord' (L ++ [A, 1, f]) 1 1 R (by simp),
      wordAct_mergeWord' (L ++ [A, 1, f]) 1 1 R (by simp) (by omega)]
    simp
  constructor
  · exact mul_mem_cells
      (y := mergeWord (L ++ [A + 1]) f 2 ++ mergeWord L A 1 ++ mergeWord (L ++ [A, 1, f]) 1 1 ++
        splitWord (L ++ [A, 1, f]) 1 1 ++ splitWord (L ++ [A]) 1 f)
      (placed_mem _ _ hp.1 (w₂.trans (by simp)) (by simp) (by simp))
      (whisk_mem _ _ hs (w₁.trans (by simp)) (by simp) (by simp [eRung]))
  · exact mul_mem_cells
      (y := mergeWord (L ++ [A + 1]) f 2 ++ mergeWord L A 1 ++ mergeWord (L ++ [A, 1, f]) 1 1 ++
        splitWord (L ++ [A, 1, f]) 1 1 ++ splitWord (L ++ [A]) 1 f)
      (whisk_mem _ _ hb (w₁.trans (by simp)) (by simp [eRung]) (by simp))
      (placed_mem _ _ hp.2 (w₂.trans (by simp)) (by simp) (by simp))

/-- The slide of the rung past the digon is a foam, and so is its inverse. -/
theorem digonSlide_mem (hA : A + 1 ≤ n) (hf : f + 2 ≤ n) :
    digonSlide k n L A f c R ∈ foamCells k n (some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
        (mergeWord L A 1 ++ mergeWord (L ++ [A, 1]) f 2 ++ mergeWord (L ++ [A, 1, f]) 1 1 ++
          splitWord (L ++ [A, 1, f]) 1 1 ++ splitWord (L ++ [A]) 1 f ++
          splitWord (L ++ [A, f + 1]) 2 c)
        (digonWeb (L ++ [A + 1]) f c ++ eRung L A f 1) ∧
      digonSlideBack k n L A f c R ∈ foamCells k n (some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
        (digonWeb (L ++ [A + 1]) f c ++ eRung L A f 1)
        (mergeWord L A 1 ++ mergeWord (L ++ [A, 1]) f 2 ++ mergeWord (L ++ [A, 1, f]) 1 1 ++
          splitWord (L ++ [A, 1, f]) 1 1 ++ splitWord (L ++ [A]) 1 f ++
          splitWord (L ++ [A, f + 1]) 2 c) := by
  obtain ⟨hm, hm'⟩ := mergePastDigon_mem (k := k) (L := L) (R := c :: R) hA hf
  have aw := eRung_act (n := n) [] A f [] hA
  simp only [List.nil_append, List.append_nil] at aw
  have hs := slideWords_mem (k := k) (M := []) (R := eraseZeros R) (eraseZeros L) aw
    (wordAct_rungTwoLocal (n := n) (c := c))
  have hb := slideBack_mem (k := k) (M := []) (R := eraseZeros R) (eraseZeros L) aw
    (wordAct_rungTwoLocal (n := n) (c := c))
  simp only [List.length_nil, Nat.add_zero, List.append_nil] at hs hb
  simp only [← List.length_append, ← eraseZeros_append, eRung, List.map_append,
    map_shift_mergeWord, map_shift_splitWord, List.append_assoc, List.cons_append,
    List.nil_append, List.append_nil] at hs hb
  have w₁ : wordAct (webAct n) (splitWord (L ++ [A, f + 1]) 2 c)
      (some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))) =
      some (eraseZeros (L ++ [A, f + 1, 2] ++ c :: R)) := by
    rw [wordAct_splitWord' (L ++ [A, f + 1]) 2 c R (by simp [add_comm 2 c])]
    simp
  constructor
  · exact mul_mem_cells
      (y := mergeWord (L ++ [A + 1]) f 2 ++ mergeWord (L ++ [A + 1, f]) 1 1 ++
        splitWord (L ++ [A + 1, f]) 1 1 ++ eRung L A f 1 ++ splitWord (L ++ [A, f + 1]) 2 c)
      (whisk_mem _ _ hm w₁ (by simp) (by simp))
      (whisk_mem _ _ hs (by simp) (by simp [eRung]) (by simp [digonWeb, eRung]))
  · exact mul_mem_cells
      (y := mergeWord (L ++ [A + 1]) f 2 ++ mergeWord (L ++ [A + 1, f]) 1 1 ++
        splitWord (L ++ [A + 1, f]) 1 1 ++ eRung L A f 1 ++ splitWord (L ++ [A, f + 1]) 2 c)
      (whisk_mem _ _ hb (by simp) (by simp [digonWeb, eRung]) (by simp [eRung]))
      (whisk_mem _ _ hm' w₁ (by simp) (by simp))

/-- The two slides of the merge past the digon are inverse to each other. -/
theorem mergePastDigon_mul_back (hA : A + 1 ≤ n) (hf : f + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, f + 1, 2] ++ R)))
        (mergeWord L A 1 ++ mergeWord (L ++ [A, 1]) f 2 ++ mergeWord (L ++ [A, 1, f]) 1 1 ++
          splitWord (L ++ [A, 1, f]) 1 1 ++ splitWord (L ++ [A]) 1 f)
        (mergeWord L A 1 ++ mergeWord (L ++ [A, 1]) f 2 ++ mergeWord (L ++ [A, 1, f]) 1 1 ++
          splitWord (L ++ [A, 1, f]) 1 1 ++ splitWord (L ++ [A]) 1 f)
        (mergePastDigon k n L A f R * mergePastDigonBack k n L A f R) 1 ∧
      FoamEq k n (some (eraseZeros (L ++ [A, f + 1, 2] ++ R)))
        (mergeWord (L ++ [A + 1]) f 2 ++ mergeWord (L ++ [A + 1, f]) 1 1 ++
          splitWord (L ++ [A + 1, f]) 1 1 ++ eRung L A f 1)
        (mergeWord (L ++ [A + 1]) f 2 ++ mergeWord (L ++ [A + 1, f]) 1 1 ++
          splitWord (L ++ [A + 1, f]) 1 1 ++ eRung L A f 1)
        (mergePastDigonBack k n L A f R * mergePastDigon k n L A f R) 1 := by
  have ap : wordAct (webAct n) (mergeWord [] A 1) (some (eraseZeros [A, 1])) =
      some (eraseZeros [A + 1]) := by simpa using wordAct_mergeWord' [] A 1 [] rfl hA
  have hD := wordAct_digonLocal (n := n) (f := f) (by omega)
  have is := slideWords_mul_slideBack (k := k) (M := []) (R := eraseZeros R) (eraseZeros L) ap hD
  have hs := slideWords_mem (k := k) (M := []) (R := eraseZeros R) (eraseZeros L) ap hD
  have hb := slideBack_mem (k := k) (M := []) (R := eraseZeros R) (eraseZeros L) ap hD
  have hp := pieceCell_interchange_mem (k := k) (n := n) L (.merge A 1) [] (.merge f 2) R hA hf
  have ip := pieceCell_interchange_mul (k := k) (n := n) L (.merge A 1) [] (.merge f 2) R hA hf
  simp only [List.map_append, List.length_nil, Nat.add_zero, List.append_nil] at hs hb is
  simp only [← List.length_append, ← eraseZeros_append, map_shift_mergeWord, map_shift_splitWord,
    List.append_assoc, List.cons_append, List.nil_append, List.append_nil] at hs hb is
  simp only [Vertex.word, Vertex.input, Vertex.output, eraseZeros_nil, List.append_assoc,
    List.cons_append, List.nil_append, List.append_nil] at hp ip
  have w₁ : wordAct (webAct n) (splitWord (L ++ [A]) 1 f)
      (some (eraseZeros (L ++ [A, f + 1, 2] ++ R))) =
      some (eraseZeros (L ++ A :: 1 :: f :: 2 :: R)) := by
    rw [wordAct_splitWord' (L ++ [A]) 1 f (2 :: R) (by simp [add_comm 1 f])]
    simp
  have w₂ : wordAct (webAct n) (mergeWord (L ++ [A, 1, f]) 1 1 ++
        splitWord (L ++ [A, 1, f]) 1 1 ++ splitWord (L ++ [A]) 1 f)
      (some (eraseZeros (L ++ [A, f + 1, 2] ++ R))) =
      some (eraseZeros (L ++ A :: 1 :: f :: 2 :: R)) := by
    rw [wordAct_append, w₁, wordAct_append,
      wordAct_splitWord' (L ++ [A, 1, f]) 1 1 R (by simp),
      wordAct_mergeWord' (L ++ [A, 1, f]) 1 1 R (by simp) (by omega)]
    simp
  have e₁ := is.1.whisk (mergeWord (L ++ [A + 1]) f 2) (splitWord (L ++ [A]) 1 f)
    (o := some (eraseZeros (L ++ [A, f + 1, 2] ++ R))) w₁ rfl rfl
  have e₁' := is.2.whisk (mergeWord (L ++ [A + 1]) f 2) (splitWord (L ++ [A]) 1 f)
    (o := some (eraseZeros (L ++ [A, f + 1, 2] ++ R))) w₁ rfl rfl
  have e₂ := ip.1.whisk [] (mergeWord (L ++ [A, 1, f]) 1 1 ++ splitWord (L ++ [A, 1, f]) 1 1 ++
    splitWord (L ++ [A]) 1 f) (o := some (eraseZeros (L ++ [A, f + 1, 2] ++ R))) w₂ rfl rfl
  have e₂' := ip.2.whisk [] (mergeWord (L ++ [A, 1, f]) 1 1 ++ splitWord (L ++ [A, 1, f]) 1 1 ++
    splitWord (L ++ [A]) 1 f) (o := some (eraseZeros (L ++ [A, f + 1, 2] ++ R))) w₂ rfl rfl
  have ms := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, 2] ++ R)))
    (mergeWord (L ++ [A + 1]) f 2) (splitWord (L ++ [A]) 1 f) hs w₁ rfl rfl
  have mb := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, 2] ++ R)))
    (mergeWord (L ++ [A + 1]) f 2) (splitWord (L ++ [A]) 1 f) hb w₁ rfl rfl
  have mp := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, 2] ++ R))) []
    (mergeWord (L ++ [A, 1, f]) 1 1 ++ splitWord (L ++ [A, 1, f]) 1 1 ++
      splitWord (L ++ [A]) 1 f) hp.1 w₂ rfl rfl
  have mp' := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, 2] ++ R))) []
    (mergeWord (L ++ [A, 1, f]) 1 1 ++ splitWord (L ++ [A, 1, f]) 1 1 ++
      splitWord (L ++ [A]) 1 f) hp.2 w₂ rfl rfl
  simp only [mergePastDigon, mergePastDigonBack, placed, eRung, map_mul, map_one,
    List.append_assoc, List.cons_append, List.nil_append, mul_assoc]
    at e₁ e₁' e₂ e₂' ms mb mp mp' ⊢
  constructor
  · have s := (FoamEq.mul_left mp e₁).mul_right mp'
    simp only [mul_assoc, one_mul] at s
    exact s.trans e₂
  · have s := (FoamEq.mul_left mb e₂').mul_right ms
    simp only [mul_assoc, one_mul] at s
    exact s.trans e₁'

/-- The two slides of the rung past the digon are inverse to each other. -/
theorem digonSlide_mul_back (hA : A + 1 ≤ n) (hf : f + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
        (mergeWord L A 1 ++ mergeWord (L ++ [A, 1]) f 2 ++ mergeWord (L ++ [A, 1, f]) 1 1 ++
          splitWord (L ++ [A, 1, f]) 1 1 ++ splitWord (L ++ [A]) 1 f ++
          splitWord (L ++ [A, f + 1]) 2 c)
        (mergeWord L A 1 ++ mergeWord (L ++ [A, 1]) f 2 ++ mergeWord (L ++ [A, 1, f]) 1 1 ++
          splitWord (L ++ [A, 1, f]) 1 1 ++ splitWord (L ++ [A]) 1 f ++
          splitWord (L ++ [A, f + 1]) 2 c)
        (digonSlide k n L A f c R * digonSlideBack k n L A f c R) 1 ∧
      FoamEq k n (some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
        (digonWeb (L ++ [A + 1]) f c ++ eRung L A f 1)
        (digonWeb (L ++ [A + 1]) f c ++ eRung L A f 1)
        (digonSlideBack k n L A f c R * digonSlide k n L A f c R) 1 := by
  obtain ⟨hm, hm'⟩ := mergePastDigon_mem (k := k) (L := L) (R := c :: R) hA hf
  obtain ⟨im, im'⟩ := mergePastDigon_mul_back (k := k) (L := L) (R := c :: R) hA hf
  have aw := eRung_act (n := n) [] A f [] hA
  simp only [List.nil_append, List.append_nil] at aw
  have hs := slideWords_mem (k := k) (M := []) (R := eraseZeros R) (eraseZeros L) aw
    (wordAct_rungTwoLocal (n := n) (c := c))
  have hb := slideBack_mem (k := k) (M := []) (R := eraseZeros R) (eraseZeros L) aw
    (wordAct_rungTwoLocal (n := n) (c := c))
  have is := slideWords_mul_slideBack (k := k) (M := []) (R := eraseZeros R) (eraseZeros L) aw
    (wordAct_rungTwoLocal (n := n) (c := c))
  simp only [List.length_nil, Nat.add_zero, List.append_nil] at hs hb is
  simp only [← List.length_append, ← eraseZeros_append, eRung, List.map_append,
    map_shift_mergeWord, map_shift_splitWord, List.append_assoc, List.cons_append,
    List.nil_append, List.append_nil] at hs hb is
  have w₁ : wordAct (webAct n) (splitWord (L ++ [A, f + 1]) 2 c)
      (some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))) =
      some (eraseZeros (L ++ [A, f + 1, 2] ++ c :: R)) := by
    rw [wordAct_splitWord' (L ++ [A, f + 1]) 2 c R (by simp [add_comm 2 c])]
    simp
  have e₁ := is.1.whisk (mergeWord (L ++ [A + 1]) f 2 ++ mergeWord (L ++ [A + 1, f]) 1 1 ++
      splitWord (L ++ [A + 1, f]) 1 1) []
    (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))) (by simp) rfl rfl
  have e₁' := is.2.whisk (mergeWord (L ++ [A + 1]) f 2 ++ mergeWord (L ++ [A + 1, f]) 1 1 ++
      splitWord (L ++ [A + 1, f]) 1 1) []
    (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))) (by simp) rfl rfl
  have e₂ := im.whisk [] (splitWord (L ++ [A, f + 1]) 2 c)
    (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))) w₁ rfl rfl
  have e₂' := im'.whisk [] (splitWord (L ++ [A, f + 1]) 2 c)
    (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))) w₁ rfl rfl
  have mm := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))) []
    (splitWord (L ++ [A, f + 1]) 2 c) hm w₁ rfl rfl
  have mm' := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))) []
    (splitWord (L ++ [A, f + 1]) 2 c) hm' w₁ rfl rfl
  have ms := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
    (mergeWord (L ++ [A + 1]) f 2 ++ mergeWord (L ++ [A + 1, f]) 1 1 ++
      splitWord (L ++ [A + 1, f]) 1 1) [] hs (by simp) rfl rfl
  have mb := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
    (mergeWord (L ++ [A + 1]) f 2 ++ mergeWord (L ++ [A + 1, f]) 1 1 ++
      splitWord (L ++ [A + 1, f]) 1 1) [] hb (by simp) rfl rfl
  simp only [digonSlide, digonSlideBack, digonWeb, eRung, map_mul, map_one,
    List.append_assoc, List.cons_append, List.nil_append, List.append_nil, mul_assoc]
    at e₁ e₁' e₂ e₂' ms mb mm mm' ⊢
  constructor
  · have s := (FoamEq.mul_left mm e₁).mul_right mm'
    simp only [mul_assoc, one_mul] at s
    exact s.trans e₂
  · have s := (FoamEq.mul_left mb e₂').mul_right ms
    simp only [mul_assoc, one_mul] at s
    exact s.trans e₁'

/-- The cap and cup on the digon pass the slide. -/
theorem digonSlide_capCup (hA : A + 1 ≤ n) (hf : f + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
      (mergeWord L A 1 ++ mergeWord (L ++ [A, 1]) f 2 ++ mergeWord (L ++ [A, 1, f]) 1 1 ++
        splitWord (L ++ [A, 1, f]) 1 1 ++ splitWord (L ++ [A]) 1 f ++
        splitWord (L ++ [A, f + 1]) 2 c)
      (digonWeb (L ++ [A + 1]) f c ++ eRung L A f 1)
      (digonSlide k n L A f c R *
        whisk k [] (eRung L A f 1) (digonCapCup k (L ++ [A + 1]) f c R))
      (whisk k (mergeWord L A 1 ++ mergeWord (L ++ [A, 1]) f 2)
          (splitWord (L ++ [A]) 1 f ++ splitWord (L ++ [A, f + 1]) 2 c)
          (pieceCell k (L ++ [A, 1, f]) (.cap 1 1) (c :: R) *
            pieceCell k (L ++ [A, 1, f]) (.cup 1 1) (c :: R)) *
        digonSlide k n L A f c R) := by
  have ap : wordAct (webAct n) (mergeWord [] A 1) (some (eraseZeros [A, 1])) =
      some (eraseZeros [A + 1]) := by simpa using wordAct_mergeWord' [] A 1 [] rfl hA
  have hD := wordAct_digonLocal (n := n) (f := f) (by omega)
  have hσ := mul_mem_cells (pieceCell_cap_mem (k := k) (n := n) [f] 1 1 [] (by omega))
    (pieceCell_cup_mem (k := k) (n := n) [f] 1 1 [] (by omega))
  simp only [List.cons_append, List.nil_append, List.append_nil, Nat.reduceAdd] at hσ
  have nat := slideWords_natural_right (k := k) (L := eraseZeros L) (M := [])
    (R := eraseZeros (c :: R)) ap hD hD hσ
  have aw := eRung_act (n := n) [] A f [] hA
  simp only [List.nil_append, List.append_nil] at aw
  have hs := slideWords_mem (k := k) (M := []) (R := eraseZeros R) (eraseZeros L) aw
    (wordAct_rungTwoLocal (n := n) (c := c))
  have hcc := mul_mem_cells
    (pieceCell_cap_mem (k := k) (n := n) (L ++ [A + 1, f]) 1 1 (c :: R) (by omega))
    (pieceCell_cup_mem (k := k) (n := n) (L ++ [A + 1, f]) 1 1 (c :: R) (by omega))
  have hcc' := mul_mem_cells
    (pieceCell_cap_mem (k := k) (n := n) (L ++ [A, 1, f]) 1 1 (c :: R) (by omega))
    (pieceCell_cup_mem (k := k) (n := n) (L ++ [A, 1, f]) 1 1 (c :: R) (by omega))
  have hp := pieceCell_interchange_mem (k := k) (n := n) L (.merge A 1) [] (.merge f 2) (c :: R)
    hA hf
  simp only [List.length_nil, Nat.add_zero, List.append_nil] at hs nat
  simp only [← List.length_append, ← eraseZeros_append, eRung, sheeted_pieceCell', map_mul,
    List.map_append, map_shift_mergeWord, map_shift_splitWord, List.append_assoc, List.cons_append,
    List.nil_append, List.append_nil] at hs nat
  simp only [Vertex.word, Vertex.input, Vertex.output, eraseZeros_nil, Nat.reduceAdd,
    List.append_assoc, List.cons_append, List.nil_append, List.append_nil] at hp hcc hcc'
  have wS : wordAct (webAct n) (splitWord (L ++ [A]) 1 f ++ splitWord (L ++ [A, f + 1]) 2 c)
      (some (eraseZeros (L ++ A :: (f + 1) :: (c + 2) :: R))) =
      some (eraseZeros (L ++ A :: 1 :: f :: 2 :: c :: R)) := by
    rw [wordAct_append, wordAct_splitWord' (L ++ [A, f + 1]) 2 c R (by simp [add_comm 2 c]),
      wordAct_splitWord' (L ++ [A]) 1 f (2 :: c :: R) (by simp [add_comm 1 f])]
    simp
  have wX : wordAct (webAct n) (eRung L A f 1 ++ splitWord (L ++ [A, f + 1]) 2 c)
      (some (eraseZeros (L ++ A :: (f + 1) :: (c + 2) :: R))) =
      some (eraseZeros (L ++ (A + 1) :: f :: 2 :: c :: R)) := by
    rw [eRung, List.append_assoc, wordAct_append, wS,
      wordAct_mergeWord' L A 1 (f :: 2 :: c :: R) (by simp) hA]
    simp
  have ex₁ := (FoamEq.exchange hs (by simpa [eRung] using wX) hcc).symm.whisk
    (mergeWord (L ++ [A + 1]) f 2) [] (o := some (eraseZeros (L ++ A :: (f + 1) :: (c + 2) :: R)))
    rfl rfl rfl
  have e₂ := nat.symm.whisk (mergeWord (L ++ [A + 1]) f 2)
    (splitWord (L ++ [A]) 1 f ++ splitWord (L ++ [A, f + 1]) 2 c)
    (o := some (eraseZeros (L ++ A :: (f + 1) :: (c + 2) :: R))) (wS.trans (by simp)) rfl rfl
  have mp := whisk_mem (o := some (eraseZeros (L ++ A :: 1 :: f :: 2 :: c :: R))) []
    [] hp.1 (by simp) rfl rfl
  simp only [List.append_nil, List.nil_append] at mp
  have ex₃ := (FoamEq.exchange hcc' (o' := some (eraseZeros (L ++ A :: 1 :: f :: 2 :: c :: R)))
    (by
      rw [wordAct_append, wordAct_splitWord' (L ++ [A, 1, f]) 1 1 (c :: R) (by simp),
        wordAct_mergeWord' (L ++ [A, 1, f]) 1 1 (c :: R) (by simp) (by omega)]
      simp) mp).whisk [] (splitWord (L ++ [A]) 1 f ++ splitWord (L ++ [A, f + 1]) 2 c)
    (o := some (eraseZeros (L ++ A :: (f + 1) :: (c + 2) :: R))) wS rfl rfl
  have hT := slideWords_mem (k := k) (M := []) (R := eraseZeros (c :: R)) (eraseZeros L) ap hD
  simp only [List.length_nil, Nat.add_zero, List.append_nil] at hT
  simp only [← List.length_append, ← eraseZeros_append, List.map_append, map_shift_mergeWord,
    map_shift_splitWord, List.append_assoc, List.cons_append, List.nil_append,
    List.append_nil] at hT
  have mT := whisk_mem (o := some (eraseZeros (L ++ A :: (f + 1) :: (c + 2) :: R)))
    (mergeWord (L ++ [A + 1]) f 2) (splitWord (L ++ [A]) 1 f ++ splitWord (L ++ [A, f + 1]) 2 c)
    hT (wS.trans (by simp)) rfl rfl
  have m0 := whisk_mem (o := some (eraseZeros (L ++ A :: (f + 1) :: (c + 2) :: R))) []
    (mergeWord (L ++ [A, 1, f]) 1 1 ++ splitWord (L ++ [A, 1, f]) 1 1 ++
      splitWord (L ++ [A]) 1 f ++ splitWord (L ++ [A, f + 1]) 2 c) hp.1
    (by
      simp only [List.append_assoc]
      rw [wordAct_append, wordAct_append, wS,
        wordAct_splitWord' (L ++ [A, 1, f]) 1 1 (c :: R) (by simp),
        wordAct_mergeWord' (L ++ [A, 1, f]) 1 1 (c :: R) (by simp) (by omega)]
      simp) rfl rfl
  have mS := whisk_mem (o := some (eraseZeros (L ++ A :: (f + 1) :: (c + 2) :: R)))
    (mergeWord (L ++ [A + 1]) f 2 ++ mergeWord (L ++ [A + 1, f]) 1 1 ++
      splitWord (L ++ [A + 1, f]) 1 1) [] hs (by simp) rfl rfl
  simp only [digonSlide, mergePastDigon, digonCapCup, digonWeb, eRung, placed, map_mul,
    whisk_whisk, List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
    mul_assoc] at ex₁ e₂ ex₃ mT m0 mS ⊢
  have s₁ := FoamEq.mul_left (mul_mem_cells m0 mT) ex₁
  have s₂ := (FoamEq.mul_left m0 e₂).mul_right mS
  have s₃ := ex₃.mul_right (mul_mem_cells mT mS)
  simp only [mul_assoc] at s₁ s₂ s₃
  exact s₁.trans (s₂.trans s₃)

end FoamCat
