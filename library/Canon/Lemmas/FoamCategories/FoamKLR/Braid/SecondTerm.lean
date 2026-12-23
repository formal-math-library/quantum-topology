/-
The term of the braid relation through `E_{i+1} E_i E_i` at general labels.
-/
import Canon.Lemmas.FoamCategories.FoamKLR.Braid.RungPastSplit
import Canon.Lemmas.FoamCategories.FoamKLR.Braid.TripleTerms
import Canon.Lemmas.FoamCategories.FoamKLR.Mixed.FarColour

/-!
# The term of the braid relation through `E_{i+1} E_i E_i`

On `E_i E_{i+1} E_i`, cross the upper pair, cross the two rungs of colour `i`, cross back. The
lowest split of the last upright slides above all three rungs, and the crossing of the two rungs
passes it; what remains is the same composite with the last upright carrying `1`.

* `FoamCat.braidSecond`: the composite of the three crossings.
* `FoamCat.braidSecond_eq`: it is `tripleSecondA` moved along `toNormal`.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The composite of three crossings on `E_i E_{i+1} E_i` through `E_{i+1} E_i E_i`. -/
noncomputable def braidSecond (k : Type u) [CommRing k] (L : List ℕ) (A f c : ℕ) (R : List ℕ) :
    FoamCell k :=
  whisk k [] (eRung L A (1 + f) 1) (crossUpFoam k L (A + 1) f c R) *
    whisk k (eRung (L ++ [A + 2]) f c 1) [] (eeCrossing k L A f ((c + 1) :: R)) *
    whisk k [] (eRung L A (1 + f) 1) (crossDownFoam k L (A + 1) f c R)

/-- Two rungs of the colour `i` slide up past the split of the last upright. -/
noncomputable def eePastSplit (k : Type u) [CommRing k] (L : List ℕ) (A f c : ℕ) (R : List ℕ) :
    FoamCell k :=
  whisk k (eRung L (A + 1) f 1) [] (rungPastSplit k L A (1 + f) c R) *
    whisk k [] (eRung L A (1 + f) 1) (rungPastSplit k L (A + 1) f c R)

/-- The inverse of `eePastSplit`. -/
noncomputable def eePastSplitBack (k : Type u) [CommRing k] (L : List ℕ) (A f c : ℕ)
    (R : List ℕ) : FoamCell k :=
  whisk k [] (eRung L A (1 + f) 1) (rungPastSplitBack k L (A + 1) f c R) *
    whisk k (eRung L (A + 1) f 1) [] (rungPastSplitBack k L A (1 + f) c R)

/-- The webs above the rung and the split in `E_i E_{i+1} E_i`. -/
def braidTop (L : List ℕ) (A f : ℕ) : List WebStep :=
  mergeWord L (A + 1) 1 ++ squareI (L ++ [A + 1]) 1 1 f

variable {L : List ℕ} {A f c : ℕ} {R : List ℕ}

/-- The labels above the lowest rung. -/
theorem wordAct_lowestRung (hA : A + 2 ≤ n) :
    wordAct (webAct n) (eRung L A (1 + f) 1)
        (some (eraseZeros (L ++ [A, f + 2, c + 1] ++ R))) =
      some (eraseZeros (L ++ [A + 1, f + 1, c + 1] ++ R)) := by
  have := eRung_act (n := n) L A (1 + f) ((c + 1) :: R) (by omega)
  simpa [show 1 + f + 1 = f + 2 by omega, add_comm 1 f] using this

/-- The square with the exchange of two merges is a foam, and so is its reverse. -/
theorem squareExchange_mem (hA : A + 2 ≤ n) (hf : f + 2 ≤ n) :
    squareExchange k L (A + 1) f R ∈
        foamCells k n (some (eraseZeros (L ++ [A + 1, 1 + f, 1] ++ R))) (braidTop L A f)
          (mergeWord (L ++ [A + 2]) f 1 ++ eRung L (A + 1) f 1) ∧
      squareExchangeBack k L (A + 1) f R ∈
        foamCells k n (some (eraseZeros (L ++ [A + 1, 1 + f, 1] ++ R)))
          (mergeWord (L ++ [A + 2]) f 1 ++ eRung L (A + 1) f 1) (braidTop L A f) := by
  have hm := pieceCell_interchange_mem (k := k) (n := n) L (.merge (A + 1) 1) [] (.merge f 1) R
    (show A + 1 + 1 ≤ n by omega) (show f + 1 ≤ n by omega)
  have w : wordAct (webAct n) (splitWord (L ++ [A + 1]) 1 f)
      (some (eraseZeros (L ++ [A + 1, 1 + f, 1] ++ R))) =
      some (eraseZeros (L ++ [A + 1, 1, f, 1] ++ R)) := by
    rw [wordAct_splitWord' (L ++ [A + 1]) 1 f (1 :: R) (by simp)]
    simp
  constructor
  · exact mul_mem_cells (y := mergeWord L (A + 1) 1 ++ squareN (L ++ [A + 1]) 1 1 f)
      (whisk_mem _ _ (squareToN_mem (L ++ [A + 1]) 1 1 f R (by omega))
        (by simp) (by simp [braidTop]) (by simp))
      (placed_mem _ _ hm.1 (w.trans (by simp [Vertex.input]))
        (by simp [Vertex.word, Vertex.input, squareN])
        (by simp [Vertex.word, Vertex.output, eRung]))
  · exact mul_mem_cells (y := mergeWord L (A + 1) 1 ++ squareN (L ++ [A + 1]) 1 1 f)
      (placed_mem _ _ hm.2 (w.trans (by simp [Vertex.input]))
        (by simp [Vertex.word, Vertex.output, eRung])
        (by simp [Vertex.word, Vertex.input, squareN]))
      (whisk_mem _ _ (squareToI_mem (L ++ [A + 1]) 1 1 f R (by omega))
        (by simp) (by simp) (by simp [braidTop]))

/-- The slide of two rungs past the split is a foam, and so is its inverse. -/
theorem eePastSplit_mem (hA : A + 2 ≤ n) :
    eePastSplit k L A f c R ∈ foamCells k n (some (eraseZeros (L ++ [A, f + 2, c + 1] ++ R)))
        (eeWeb L A f ++ splitWord (L ++ [A, f + 2]) 1 c)
        (splitWord (L ++ [A + 2, f]) 1 c ++ eeWeb L A f) ∧
      eePastSplitBack k L A f c R ∈
        foamCells k n (some (eraseZeros (L ++ [A, f + 2, c + 1] ++ R)))
          (splitWord (L ++ [A + 2, f]) 1 c ++ eeWeb L A f)
          (eeWeb L A f ++ splitWord (L ++ [A, f + 2]) 1 c) := by
  have h₀ := rungPastSplit_mem (k := k) (n := n) (L := L) (a := A) (b := 1 + f) (c := c) (R := R)
    (by omega)
  have h₁ := rungPastSplit_mem (k := k) (n := n) (L := L) (a := A + 1) (b := f) (c := c) (R := R)
    (by omega)
  simp only [show 1 + f + 1 = f + 2 by omega] at h₀
  constructor
  · exact mul_mem_cells
      (y := eRung L (A + 1) f 1 ++ splitWord (L ++ [A + 1, 1 + f]) 1 c ++ eRung L A (1 + f) 1)
      (whisk_mem _ _ h₀.1 rfl (by simp [eeWeb]) (by simp))
      (whisk_mem _ _ h₁.1 (wordAct_lowestRung hA) (by simp [add_comm 1 f]) (by simp [eeWeb]))
  · exact mul_mem_cells
      (y := eRung L (A + 1) f 1 ++ splitWord (L ++ [A + 1, 1 + f]) 1 c ++ eRung L A (1 + f) 1)
      (whisk_mem _ _ h₁.2 (wordAct_lowestRung hA) (by simp [eeWeb]) (by simp [add_comm 1 f]))
      (whisk_mem _ _ h₀.2 rfl (by simp) (by simp [eeWeb]))

/-- Sliding two rungs past the split and back is the identity foam. -/
theorem eePastSplit_mul_back (hA : A + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, f + 2, c + 1] ++ R)))
      (eeWeb L A f ++ splitWord (L ++ [A, f + 2]) 1 c)
      (eeWeb L A f ++ splitWord (L ++ [A, f + 2]) 1 c)
      (eePastSplit k L A f c R * eePastSplitBack k L A f c R) 1 := by
  have h₀ := rungPastSplit_mem (k := k) (n := n) (L := L) (a := A) (b := 1 + f) (c := c) (R := R)
    (by omega)
  have e₁ := (rungPastSplit_mul_back (k := k) (n := n) (L := L) (a := A + 1) (b := f) (c := c)
    (R := R) (by omega)).1.whisk [] (eRung L A (1 + f) 1) (wordAct_lowestRung hA) rfl rfl
  have e₀ := (rungPastSplit_mul_back (k := k) (n := n) (L := L) (a := A) (b := 1 + f) (c := c)
    (R := R) (by omega)).1
  simp only [show 1 + f + 1 = f + 2 by omega] at h₀ e₀
  have e₀' := e₀.whisk (eRung L (A + 1) f 1) []
    (o := some (eraseZeros (L ++ [A, f + 2, c + 1] ++ R))) rfl rfl rfl
  have m := whisk_mem (o := some (eraseZeros (L ++ [A, f + 2, c + 1] ++ R)))
    (eRung L (A + 1) f 1) [] h₀.1 rfl rfl rfl
  have m' := whisk_mem (o := some (eraseZeros (L ++ [A, f + 2, c + 1] ++ R)))
    (eRung L (A + 1) f 1) [] h₀.2 rfl rfl rfl
  simp only [eePastSplit, eePastSplitBack, eeWeb, map_mul, map_one, List.append_assoc,
    List.cons_append, List.nil_append, List.append_nil, add_comm 1 f, mul_assoc]
    at e₁ e₀' m m' ⊢
  have s := (FoamEq.mul_left m e₁).mul_right m'
  simp only [mul_assoc, one_mul] at s
  exact s.trans e₀'

/-- The crossing of two rungs of one colour passes the split. -/
theorem eeCrossing_past_split (hA : A + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, f + 2, c + 1] ++ R)))
      (eeWeb L A f ++ splitWord (L ++ [A, f + 2]) 1 c)
      (splitWord (L ++ [A + 2, f]) 1 c ++ eeWeb L A f)
      (whisk k [] (splitWord (L ++ [A, f + 2]) 1 c) (eeCrossing k L A f (1 :: c :: R)) *
        eePastSplit k L A f c R)
      (eePastSplit k L A f c R *
        whisk k (splitWord (L ++ [A + 2, f]) 1 c) [] (eeCrossing k L A f ((c + 1) :: R))) := by
  have a₀ := eRung_act (n := n) [] A (1 + f) [] (by omega)
  have a₁ := eRung_act (n := n) [] (A + 1) f [] (by omega)
  simp only [List.nil_append, List.append_nil, add_comm 1 f,
    show A + 1 + 1 = A + 2 from rfl] at a₀ a₁
  have ha : wordAct (webAct n) (eeWeb [] A f) (some (eraseZeros [A, f + 2])) =
      some (eraseZeros [A + 2, f]) := by
    simpa [eeWeb, add_comm 1 f] using wordAct_append_of_eq a₀ a₁
  have hz : wordAct (webAct n) (splitWord [] 1 c) (some (eraseZeros [c + 1])) =
      some (eraseZeros [1, c]) := by
    simpa using wordAct_splitWord' (n := n) [] 1 c [] (by simp [add_comm 1 c])
  have hσ := eeCrossing_mem (k := k) (L := []) (f := f) (R := []) hA
  simp only [List.nil_append, List.append_nil] at hσ
  have e := slideWords_natural_left (k := k) (L := eraseZeros L) (M := []) (R := eraseZeros R) ha
    ha hz hσ
  have es := slideWords_append_left (k := k) (L := eraseZeros L) (M := []) (R := eraseZeros R)
    (w := eRung [] (A + 1) f 1) (splitWord [] 1 c) (eraseZeros [c + 1]) a₀ a₁
  have h₀ := slideWords_eRung_split (k := k) (n := n) (L := L) (a := A) (b := 1 + f) (c := c)
    (R := R) (by omega)
  have h₁ := slideWords_eRung_split (k := k) (n := n) (L := L) (a := A + 1) (b := f) (c := c)
    (R := R) (by omega)
  simp only [add_comm 1 f] at h₀ h₁
  rw [h₀, h₁] at es
  have ew : slideWords k n (eraseZeros L) (eeWeb [] A f) (eraseZeros [A, f + 2]) [] (eraseZeros R)
      (splitWord [] 1 c) (eraseZeros [c + 1]) = eePastSplit k L A f c R := by
    simpa [eeWeb, eePastSplit, eRung, map_shift_mergeWord, map_shift_splitWord, add_comm 1 f]
      using es
  rw [ew] at e
  simp only [List.length_nil, Nat.add_zero, List.nil_append, List.append_nil] at e
  simp only [← List.length_append, ← eraseZeros_append, sheeted_eeCrossing, eeWeb, eRung,
    List.map_append, map_shift_mergeWord, map_shift_splitWord, List.append_assoc,
    List.cons_append, List.nil_append, List.append_nil] at e ⊢
  exact e

/-- Between the slides, the crossing of the two rungs stands below the split. -/
theorem eeCrossing_between_slides (hA : A + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, f + 2, c + 1] ++ R)))
      (eeWeb L A f ++ splitWord (L ++ [A, f + 2]) 1 c)
      (eeWeb L A f ++ splitWord (L ++ [A, f + 2]) 1 c)
      (eePastSplit k L A f c R *
          whisk k (splitWord (L ++ [A + 2, f]) 1 c) [] (eeCrossing k L A f ((c + 1) :: R)) *
        eePastSplitBack k L A f c R)
      (whisk k [] (splitWord (L ++ [A, f + 2]) 1 c) (eeCrossing k L A f (1 :: c :: R))) := by
  have hw : wordAct (webAct n) (splitWord (L ++ [A, f + 2]) 1 c)
      (some (eraseZeros (L ++ [A, f + 2, c + 1] ++ R))) =
      some (eraseZeros (L ++ [A, f + 2] ++ 1 :: c :: R)) := by
    rw [wordAct_splitWord' (L ++ [A, f + 2]) 1 c R (by simp [add_comm 1 c])]
    simp
  have hm := whisk_mem (o := some (eraseZeros (L ++ [A, f + 2, c + 1] ++ R))) []
    (splitWord (L ++ [A, f + 2]) 1 c) (eeCrossing_mem (k := k) (L := L) (f := f)
      (R := 1 :: c :: R) hA) hw rfl rfl
  have s₁ := (eeCrossing_past_split (k := k) (L := L) (f := f) (c := c) (R := R) hA).mul_right
    (eePastSplit_mem hA).2
  have s₂ := FoamEq.mul_left hm
    (eePastSplit_mul_back (k := k) (L := L) (f := f) (c := c) (R := R) hA)
  simp only [List.nil_append, mul_one, mul_assoc] at s₁ s₂ ⊢
  exact s₁.symm.trans s₂

/-- The upper pair crosses above the split, then the two rungs of colour `i` slide up past it. -/
theorem upperCrossing_eq (hA : A + 2 ≤ n) (hf : f + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, f + 2, c + 1] ++ R))) (braidWeb L A (f + 1) c)
      (eRung (L ++ [A + 2]) f c 1 ++ eeWeb L A f)
      (whisk k [] (eRung L A (1 + f) 1) (crossUpFoam k L (A + 1) f c R))
      (whisk k (braidTop L A f) [] (rungPastSplitBack k L A (1 + f) c R) *
        whisk k [] (eRung L A (1 + f) 1 ++ splitWord (L ++ [A, f + 2]) 1 c)
          (squareExchange k L (A + 1) f (c :: R)) *
        whisk k (mergeWord (L ++ [A + 2]) f 1) [] (eePastSplit k L A f c R)) := by
  obtain ⟨h₀, h₀'⟩ := rungPastSplit_mem (k := k) (n := n) (L := L) (a := A) (b := 1 + f) (c := c)
    (R := R) (by omega)
  have h₁ := rungPastSplit_mem (k := k) (n := n) (L := L) (a := A + 1) (b := f) (c := c) (R := R)
    (by omega)
  have i₀ := (rungPastSplit_mul_back (k := k) (n := n) (L := L) (a := A) (b := 1 + f) (c := c)
    (R := R) (by omega)).2
  simp only [show 1 + f + 1 = f + 2 by omega] at h₀ h₀' i₀
  have hs := (squareExchange_mem (k := k) (L := L) (R := c :: R) hA hf).1
  have hx : wordAct (webAct n) (eRung L A (1 + f) 1 ++ splitWord (L ++ [A, f + 2]) 1 c)
      (some (eraseZeros (L ++ [A, f + 2, c + 1] ++ R))) =
      some (eraseZeros (L ++ [A + 1, 1 + f, 1] ++ c :: R)) := by
    rw [wordAct_append, wordAct_splitWord' (L ++ [A, f + 2]) 1 c R (by simp [add_comm 1 c])]
    have := eRung_act (n := n) L A (1 + f) (1 :: c :: R) (by omega)
    simpa [show 1 + f + 1 = f + 2 by omega] using this
  have e₁ := (crossUpFoam_slide (k := k) (L := L) (c := c) (R := R)
    (show A + 1 + 1 ≤ n by omega) hf).whisk [] (eRung L A (1 + f) 1) (wordAct_lowestRung hA)
    rfl rfl
  have ei := i₀.whisk (braidTop L A f) []
    (o := some (eraseZeros (L ++ [A, f + 2, c + 1] ++ R))) rfl rfl rfl
  have hw : wordAct (webAct n) (splitWord (L ++ [A + 1, 1 + f]) 1 c ++ eRung L A (1 + f) 1)
      (some (eraseZeros (L ++ [A, f + 2, c + 1] ++ R))) =
      some (eraseZeros (L ++ [A + 1, 1 + f, 1] ++ c :: R)) := by
    rw [wordAct_append, wordAct_lowestRung hA,
      wordAct_splitWord' (L ++ [A + 1, 1 + f]) 1 c R (by simp [add_comm 1 f, add_comm 1 c])]
    simp
  have m₁ := whisk_mem (o := some (eraseZeros (L ++ [A, f + 2, c + 1] ++ R))) []
    (splitWord (L ++ [A + 1, 1 + f]) 1 c ++ eRung L A (1 + f) 1) hs hw rfl rfl
  have m₂ := whisk_mem (o := some (eraseZeros (L ++ [A, f + 2, c + 1] ++ R)))
    (mergeWord (L ++ [A + 2]) f 1) (eRung L A (1 + f) 1) h₁.1 (wordAct_lowestRung hA) rfl rfl
  have m₃ := whisk_mem (o := some (eraseZeros (L ++ [A, f + 2, c + 1] ++ R)))
    (braidTop L A f) [] h₀' rfl rfl rfl
  have ex := FoamEq.exchange h₀ hx hs
  simp only [braidWeb, downWeb, upWeb, eeWeb, eRung, braidTop, squareI, eePastSplit, map_mul,
    map_one, whisk_whisk, List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
    add_comm 1 f, show A + 1 + 1 = A + 2 from rfl, mul_assoc]
    at e₁ ei m₁ m₂ m₃ ex ⊢
  have s₁ := ei.symm.mul_right (mul_mem_cells m₁ m₂)
  have s₂ := (FoamEq.mul_left m₃ ex.symm).mul_right m₂
  simp only [one_mul, mul_assoc] at s₁ s₂
  exact e₁.trans (s₁.trans s₂)

/-- The two rungs of colour `i` slide down past the split, then the upper pair crosses back. -/
theorem lowerCrossing_eq (hA : A + 2 ≤ n) (hf : f + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, f + 2, c + 1] ++ R)))
      (eRung (L ++ [A + 2]) f c 1 ++ eeWeb L A f) (braidWeb L A (f + 1) c)
      (whisk k [] (eRung L A (1 + f) 1) (crossDownFoam k L (A + 1) f c R))
      (whisk k (mergeWord (L ++ [A + 2]) f 1) [] (eePastSplitBack k L A f c R) *
        whisk k [] (eRung L A (1 + f) 1 ++ splitWord (L ++ [A, f + 2]) 1 c)
          (squareExchangeBack k L (A + 1) f (c :: R)) *
        whisk k (braidTop L A f) [] (rungPastSplit k L A (1 + f) c R)) := by
  obtain ⟨h₀, h₀'⟩ := rungPastSplit_mem (k := k) (n := n) (L := L) (a := A) (b := 1 + f) (c := c)
    (R := R) (by omega)
  have h₁ := rungPastSplit_mem (k := k) (n := n) (L := L) (a := A + 1) (b := f) (c := c) (R := R)
    (by omega)
  have i₀ := (rungPastSplit_mul_back (k := k) (n := n) (L := L) (a := A) (b := 1 + f) (c := c)
    (R := R) (by omega)).2
  simp only [show 1 + f + 1 = f + 2 by omega] at h₀ h₀' i₀
  have hs := (squareExchange_mem (k := k) (L := L) (R := c :: R) hA hf).2
  have e₁ := (crossDownFoam_slide (k := k) (L := L) (c := c) (R := R)
    (show A + 1 + 1 ≤ n by omega) hf).whisk [] (eRung L A (1 + f) 1) (wordAct_lowestRung hA)
    rfl rfl
  have ei := i₀.whisk (braidTop L A f) []
    (o := some (eraseZeros (L ++ [A, f + 2, c + 1] ++ R))) rfl rfl rfl
  have hw : wordAct (webAct n) (splitWord (L ++ [A + 1, 1 + f]) 1 c ++ eRung L A (1 + f) 1)
      (some (eraseZeros (L ++ [A, f + 2, c + 1] ++ R))) =
      some (eraseZeros (L ++ [A + 1, 1 + f, 1] ++ c :: R)) := by
    rw [wordAct_append, wordAct_lowestRung hA,
      wordAct_splitWord' (L ++ [A + 1, 1 + f]) 1 c R (by simp [add_comm 1 f, add_comm 1 c])]
    simp
  have m₁ := whisk_mem (o := some (eraseZeros (L ++ [A, f + 2, c + 1] ++ R))) []
    (splitWord (L ++ [A + 1, 1 + f]) 1 c ++ eRung L A (1 + f) 1) hs hw rfl rfl
  have m₂ := whisk_mem (o := some (eraseZeros (L ++ [A, f + 2, c + 1] ++ R)))
    (mergeWord (L ++ [A + 2]) f 1) (eRung L A (1 + f) 1) h₁.2 (wordAct_lowestRung hA) rfl rfl
  have m₃ := whisk_mem (o := some (eraseZeros (L ++ [A, f + 2, c + 1] ++ R)))
    (braidTop L A f) [] h₀ rfl rfl rfl
  have ex := FoamEq.exchange h₀' hw hs
  simp only [braidWeb, downWeb, upWeb, eeWeb, eRung, braidTop, squareI, eePastSplitBack, map_mul,
    map_one, whisk_whisk, List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
    add_comm 1 f, show A + 1 + 1 = A + 2 from rfl, mul_assoc]
    at e₁ ei m₁ m₂ m₃ ex ⊢
  have s₁ := FoamEq.mul_left (mul_mem_cells m₂ m₁) ei.symm
  have s₂ := (FoamEq.mul_left m₂ ex).mul_right m₃
  simp only [mul_one, mul_assoc] at s₁ s₂
  exact e₁.trans (s₁.trans s₂)

/-- From `E_i E_{i+1} E_i` to the normal web: the slide, then the head of the base case. -/
theorem toNormal_slide (hA : A + 2 ≤ n) (hf : f + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, f + 2, c + 1] ++ R))) (braidWeb L A (f + 1) c)
      (normalWeb L A (f + 1) c) (toNormal k L A (f + 1) c R)
      (whisk k (braidTop L A f) [] (rungPastSplitBack k L A (1 + f) c R) *
        whisk k [] (splitWord (L ++ [A]) 1 (1 + f) ++ splitWord (L ++ [A, f + 2]) 1 c)
          (baseHead k L A f (c :: R))) := by
  have e := (downExchanges_slide (k := k) (n := n) (L := L) (a := A) (b := f + 1) (c := c) (R := R)
    (by omega) (by omega)).whisk (eRung L (A + 1) (f + 1) 1) []
    (o := some (eraseZeros (L ++ [A, f + 2, c + 1] ++ R))) rfl
    (X := braidWeb L A (f + 1) c) (Y := eRung L (A + 1) (f + 1) 1 ++ upSquareWeb L A (f + 1) c)
    (by simp [braidWeb]) (by simp)
  have m := whisk_mem (o := some (eraseZeros (L ++ [A, f + 2, c + 1] ++ R))) []
    (squareN (L ++ [A]) 1 1 (f + 1) ++ splitWord (L ++ [A, f + 1 + 1]) 1 c)
    (eeLift_mem (k := k) (L := L) (f := f + 1) (R := c :: R) hA).1
    (wordAct_lowerSquare (by omega)) (X := eRung L (A + 1) (f + 1) 1 ++ upSquareWeb L A (f + 1) c)
    (Y := normalWeb L A (f + 1) c) (by simp [upSquareWeb])
    (by simp [normalWeb, mergeRight, squareN])
  have s := e.mul_right m
  simp only [toNormal, eeLift, baseHead, squareISlideBack, braidTop, squareI, squareN, eRung,
    braidWeb, normalWeb, placed, map_mul, whisk_whisk, List.append_assoc, List.cons_append,
    List.nil_append, List.append_nil, add_comm 1 f, show f + 1 + 1 = f + 2 from rfl,
    mul_assoc] at s ⊢
  exact s

/-- From the normal web to `E_i E_{i+1} E_i`: the tail of the base case, then the slide. -/
theorem fromNormal_slide (hA : A + 2 ≤ n) (hf : f + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, f + 2, c + 1] ++ R))) (normalWeb L A (f + 1) c)
      (braidWeb L A (f + 1) c) (fromNormal k L A (f + 1) c R)
      (whisk k [] (splitWord (L ++ [A]) 1 (1 + f) ++ splitWord (L ++ [A, f + 2]) 1 c)
          (baseTail k L A f (c :: R)) *
        whisk k (braidTop L A f) [] (rungPastSplit k L A (1 + f) c R)) := by
  have e := (upExchanges_slide (k := k) (n := n) (L := L) (a := A) (b := f + 1) (c := c) (R := R)
    (by omega) (by omega)).whisk (eRung L (A + 1) (f + 1) 1) []
    (o := some (eraseZeros (L ++ [A, f + 2, c + 1] ++ R))) rfl
    (X := eRung L (A + 1) (f + 1) 1 ++ upSquareWeb L A (f + 1) c) (Y := braidWeb L A (f + 1) c)
    (by simp) (by simp [braidWeb])
  have m := whisk_mem (o := some (eraseZeros (L ++ [A, f + 2, c + 1] ++ R))) []
    (squareN (L ++ [A]) 1 1 (f + 1) ++ splitWord (L ++ [A, f + 1 + 1]) 1 c)
    (eeLift_mem (k := k) (L := L) (f := f + 1) (R := c :: R) hA).2
    (wordAct_lowerSquare (by omega)) (X := normalWeb L A (f + 1) c)
    (Y := eRung L (A + 1) (f + 1) 1 ++ upSquareWeb L A (f + 1) c)
    (by simp [normalWeb, mergeRight, squareN]) (by simp [upSquareWeb])
  have s := FoamEq.mul_left m e
  simp only [fromNormal, eeLower, baseTail, squareISlide, braidTop, squareI, squareN, eRung,
    braidWeb, normalWeb, placed, map_mul, whisk_whisk, List.append_assoc, List.cons_append,
    List.nil_append, List.append_nil, add_comm 1 f, show f + 1 + 1 = f + 2 from rfl,
    mul_assoc] at s ⊢
  exact s

/-- The composite of the three crossings is the second term of `R3KLR1` in the normal web. -/
theorem braidSecond_eq (hA : A + 2 ≤ n) (hf : f + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, f + 2, c + 1] ++ R))) (braidWeb L A (f + 1) c)
      (braidWeb L A (f + 1) c) (braidSecond k L A f c R)
      (toNormal k L A (f + 1) c R *
        whisk k (mergeWord L A 2) (splitWord (L ++ [A, f + 2]) 1 c)
          (tripleSecondA k (L ++ [A]) (f + 1) (c :: R)) *
        fromNormal k L A (f + 1) c R) := by
  obtain ⟨hs, hs'⟩ := rungPastSplit_mem (k := k) (n := n) (L := L) (a := A) (b := 1 + f) (c := c)
    (R := R) (by omega)
  simp only [show 1 + f + 1 = f + 2 by omega] at hs hs'
  have τ := whisk_mem (o := some (eraseZeros (L ++ [A, f + 2, c + 1] ++ R))) (braidTop L A f) []
    hs rfl rfl rfl
  have τ' := whisk_mem (o := some (eraseZeros (L ++ [A, f + 2, c + 1] ++ R))) (braidTop L A f) []
    hs' rfl rfl rfl
  have hu := upperCrossing_eq (k := k) (L := L) (c := c) (R := R) hA hf
  have hl := lowerCrossing_eq (k := k) (L := L) (c := c) (R := R) hA hf
  have hmid := (eeCrossing_between_slides (k := k) (L := L) (f := f) (c := c) (R := R) hA).whisk
    (mergeWord (L ++ [A + 2]) f 1) [] (o := some (eraseZeros (L ++ [A, f + 2, c + 1] ++ R)))
    rfl rfl rfl
  have mU := whisk_mem (o := some (eraseZeros (L ++ [A, f + 2, c + 1] ++ R))) []
    (eRung L A (1 + f) 1) (crossUpFoam_mem (k := k) (L := L) (a := A + 1) (b := f) (c := c)
      (R := R) (by omega) hf) (wordAct_lowestRung hA)
    (X := braidWeb L A (f + 1) c) (Y := eRung (L ++ [A + 2]) f c 1 ++ eeWeb L A f)
    (by simp [braidWeb, downWeb, upWeb, add_comm 1 f]) (by simp [downWeb, eeWeb])
  have mD := whisk_mem (o := some (eraseZeros (L ++ [A, f + 2, c + 1] ++ R))) []
    (eRung L A (1 + f) 1) (crossDownFoam_mem (k := k) (L := L) (a := A + 1) (b := f) (c := c)
      (R := R) (by omega) hf) (wordAct_lowestRung hA)
    (X := eRung (L ++ [A + 2]) f c 1 ++ eeWeb L A f) (Y := braidWeb L A (f + 1) c)
    (by simp [downWeb, eeWeb]) (by simp [braidWeb, downWeb, upWeb, add_comm 1 f])
  have mE := whisk_mem (o := some (eraseZeros (L ++ [A, f + 2, c + 1] ++ R)))
    (eRung (L ++ [A + 2]) f c 1) [] (eeCrossing_mem (k := k) (L := L) (f := f)
      (R := (c + 1) :: R) hA) (by simp) rfl rfl
  have hw : wordAct (webAct n) (eRung L A (1 + f) 1 ++ splitWord (L ++ [A, f + 2]) 1 c)
      (some (eraseZeros (L ++ [A, f + 2, c + 1] ++ R))) =
      some (eraseZeros (L ++ [A + 1, 1 + f, 1] ++ c :: R)) := by
    rw [wordAct_append, wordAct_splitWord' (L ++ [A, f + 2]) 1 c R (by simp [add_comm 1 c])]
    have := eRung_act (n := n) L A (1 + f) (1 :: c :: R) (by omega)
    simpa [show 1 + f + 1 = f + 2 by omega] using this
  have hq := squareExchange_mem (k := k) (L := L) (R := c :: R) hA hf
  have mQ := whisk_mem (o := some (eraseZeros (L ++ [A, f + 2, c + 1] ++ R))) []
    (eRung L A (1 + f) 1 ++ splitWord (L ++ [A, f + 2]) 1 c) hq.1 hw rfl rfl
  have mQ' := whisk_mem (o := some (eraseZeros (L ++ [A, f + 2, c + 1] ++ R))) []
    (eRung L A (1 + f) 1 ++ splitWord (L ++ [A, f + 2]) 1 c) hq.2 hw rfl rfl
  have mX := whisk_mem (o := some (eraseZeros (L ++ [A, f + 2, c + 1] ++ R)))
    (mergeWord (L ++ [A + 2]) f 1) [] (eePastSplit_mem (k := k) (L := L) (f := f) (c := c)
      (R := R) hA).1 rfl rfl rfl
  have w₀ : wordAct (webAct n) (splitWord (L ++ [A, f + 2]) 1 c)
      (some (eraseZeros (L ++ [A, f + 2, c + 1] ++ R))) =
      some (eraseZeros (L ++ [A, f + 2, 1] ++ c :: R)) := by
    rw [wordAct_splitWord' (L ++ [A, f + 2]) 1 c R (by simp [add_comm 1 c])]
    simp
  have hb := (secondTermBase_eq (k := k) (L := L) (R := c :: R) hA hf).whisk []
    (splitWord (L ++ [A, f + 2]) 1 c) (o := some (eraseZeros (L ++ [A, f + 2, c + 1] ++ R)))
    w₀ rfl rfl
  have hn := toNormal_slide (k := k) (L := L) (c := c) (R := R) hA hf
  have hn' := fromNormal_slide (k := k) (L := L) (c := c) (R := R) hA hf
  have hT := whisk_mem (o := some (eraseZeros (L ++ [A, f + 2, c + 1] ++ R))) (mergeWord L A 2)
    (splitWord (L ++ [A, f + 2]) 1 c) (tripleSecondA_mem (k := k) (L := L ++ [A])
      (R := c :: R) hf) (by simpa using w₀) rfl rfl
  obtain ⟨mN, mN'⟩ := toNormal_mem (k := k) (n := n) (L := L) (e := f + 1) (c := c) (R := R) hA
    (by omega)
  simp only [braidSecond, secondTermBase, baseWeb, braidWeb, downWeb, normalWeb, tripleWebA, eeWeb,
    eRung, braidTop, squareI, map_mul, whisk_whisk, List.append_assoc, List.cons_append,
    List.nil_append, List.append_nil, add_comm 1 f, show f + 1 + 1 = f + 2 from rfl, mul_assoc]
    at hu hl hmid mU mD mE mQ mQ' mX τ τ' hb hn hn' hT mN mN' ⊢
  have s₁ := hu.mul_right (mul_mem_cells mE mD)
  have s₂ := FoamEq.mul_left (mul_mem_cells τ' (mul_mem_cells mQ (mul_mem_cells mX mE))) hl
  have s₃ := (FoamEq.mul_left (mul_mem_cells τ' mQ) hmid).mul_right (mul_mem_cells mQ' τ)
  have s₄ := (FoamEq.mul_left τ' hb).mul_right τ
  have s₅ := FoamEq.mul_left mN (FoamEq.mul_left hT hn')
  have s₆ := hn.mul_right (mul_mem_cells hT (hn'.mem_cells mN'))
  simp only [mul_assoc] at s₁ s₂ s₃ s₄ s₅ s₆
  exact s₁.trans (s₂.trans (s₃.trans (s₄.trans (s₅.trans s₆).symm)))

end FoamCat
