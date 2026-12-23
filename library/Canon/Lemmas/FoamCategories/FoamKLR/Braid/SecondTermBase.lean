/-
The term of the braid relation through `E_{i+1} E_i E_i`, without a split on the last upright.
-/
import Canon.Lemmas.FoamCategories.FoamKLR.Braid.SecondTermDigon
import Canon.Lemmas.FoamCategories.FoamKLR.Braid.SecondTermHalves

/-!
# The term through `E_{i+1} E_i E_i`, the last upright carrying a 1

On the uprights `A`, `f + 2`, `1` the rung `i + 1` takes the whole last upright. The composite of
the square, the crossing of the two rungs of colour `i` and the square back is the term
`tripleSecondA` of the relation `R3KLR1` between a head and a tail.

* `FoamCat.secondTermBase`: the composite; `FoamCat.secondTermBase_eq`: the comparison.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The square on the middle sheet and the exchange of two merges. -/
noncomputable def squareExchange (k : Type u) [CommRing k] (L : List ℕ) (a b : ℕ) (R : List ℕ) :
    FoamCell k :=
  whisk k (mergeWord L a 1) [] (squareToN k (L ++ [a]) 1 1 b R) *
    placed k [] L (.interchange (.merge a 1) [] (.merge b 1)) R (splitWord (L ++ [a]) 1 b)

/-- The exchange of two merges and the square back. -/
noncomputable def squareExchangeBack (k : Type u) [CommRing k] (L : List ℕ) (a b : ℕ)
    (R : List ℕ) : FoamCell k :=
  placed k [] L (.interchangeInv (.merge a 1) [] (.merge b 1)) R (splitWord (L ++ [a]) 1 b) *
    whisk k (mergeWord L a 1) [] (squareToI k (L ++ [a]) 1 1 b R)

/-- The composite of three crossings through `E_{i+1} E_i E_i`, the last upright carrying `1`. -/
noncomputable def secondTermBase (k : Type u) [CommRing k] (L : List ℕ) (A f : ℕ) (R : List ℕ) :
    FoamCell k :=
  whisk k [] (eRung L A (1 + f) 1) (squareExchange k L (A + 1) f R) *
    whisk k (mergeWord (L ++ [A + 2]) f 1) [] (eeCrossing k L A f (1 :: R)) *
    whisk k [] (eRung L A (1 + f) 1) (squareExchangeBack k L (A + 1) f R)

/-- The web `E_i E_{i+1} E_i` whose rung `i + 1` takes the whole last upright. -/
def baseWeb (L : List ℕ) (A f : ℕ) : List WebStep :=
  mergeWord L (A + 1) 1 ++ squareI (L ++ [A + 1]) 1 1 f ++ eRung L A (1 + f) 1

variable {L : List ℕ} {A f : ℕ} {R : List ℕ}

/-- The labels below the lowest split. -/
theorem wordAct_lowestSplit :
    wordAct (webAct n) (splitWord (L ++ [A]) 1 (1 + f))
        (some (eraseZeros (L ++ [A, f + 2, 1] ++ R))) =
      some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R)) := by
  rw [wordAct_splitWord' (L ++ [A]) 1 (1 + f) (1 :: R)
    (by simp [show f + 2 = 1 + (1 + f) by omega])]
  simp

/-- The normal head of the term: the slide back of the merge and the seam crossing of merges. -/
noncomputable def baseHead (k : Type u) [CommRing k] (L : List ℕ) (A f : ℕ) (R : List ℕ) :
    FoamCell k :=
  whisk k (mergeWord L (A + 1) 1) [] (squareISlideBack k L A f R) *
    whisk k [] (squareI (L ++ [A, 1]) 1 1 f) (mergeCoassoc k L A 1 1 ((1 + f) :: R))

/-- The normal tail of the term. -/
noncomputable def baseTail (k : Type u) [CommRing k] (L : List ℕ) (A f : ℕ) (R : List ℕ) :
    FoamCell k :=
  whisk k [] (squareI (L ++ [A, 1]) 1 1 f) (mergeAssoc k L A 1 1 ((1 + f) :: R)) *
    whisk k (mergeWord L (A + 1) 1) [] (squareISlide k L A f R)

/-- The normal head and tail are foams. -/
theorem baseHead_mem (hA : A + 2 ≤ n) (hf : f + 2 ≤ n) :
    baseHead k L A f R ∈ foamCells k n (some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R)))
        (mergeWord L (A + 1) 1 ++ squareI (L ++ [A + 1]) 1 1 f ++ mergeWord L A 1)
        (mergeRight L A 1 1 ++ squareI (L ++ [A, 1]) 1 1 f) ∧
      baseTail k L A f R ∈ foamCells k n (some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R)))
        (mergeRight L A 1 1 ++ squareI (L ++ [A, 1]) 1 1 f)
        (mergeWord L (A + 1) 1 ++ squareI (L ++ [A + 1]) 1 1 f ++ mergeWord L A 1) := by
  have hu : Vertex.WeakFits n (.merge A 1) := show A + 1 ≤ n by omega
  have hp : Vertex.WeakFits n (.merge (1 + f) 1) := show 1 + f + 1 ≤ n by omega
  have hs := pieceCell_interchange_mem (k := k) (n := n) L (.merge A 1) [] (.split 1 (1 + f)) R hu
    trivial
  have hm := pieceCell_interchange_mem (k := k) (n := n) L (.merge A 1) [] (.merge (1 + f) 1) R hu
    hp
  have w₁ : wordAct (webAct n) (mergeWord (L ++ [A, 1]) (1 + f) 1)
      (some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R))) =
      some (eraseZeros (L ++ [A, 1, 1 + (1 + f)] ++ R)) := by
    rw [wordAct_mergeWord' (L ++ [A, 1]) (1 + f) 1 R (by simp) (by omega)]
    simp [add_comm, add_left_comm]
  have wI : wordAct (webAct n) (squareI (L ++ [A, 1]) 1 1 f)
      (some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R))) =
      some (eraseZeros (L ++ [A, 1, 1] ++ (1 + f) :: R)) := by
    rw [squareI, wordAct_append, w₁,
      wordAct_splitWord' (L ++ [A, 1]) 1 (1 + f) R (by simp)]
    simp
  have hB : squareISlideBack k L A f R ∈
      foamCells k n (some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R)))
        (squareI (L ++ [A + 1]) 1 1 f ++ mergeWord L A 1)
        (mergeWord L A 1 ++ squareI (L ++ [A, 1]) 1 1 f) :=
    mul_mem_cells (y := splitWord (L ++ [A + 1]) 1 (1 + f) ++
      (mergeWord L A 1 ++ mergeWord (L ++ [A, 1]) (1 + f) 1))
      (placed_mem _ _ hm.2 (by simp [Vertex.input])
        (by simp [Vertex.word, Vertex.output, squareI]) (by simp [Vertex.word, Vertex.input]))
      (placed_mem _ _ hs.2 (w₁.trans (by simp [Vertex.input]))
        (by simp [Vertex.word, Vertex.output])
        (by simp [Vertex.word, Vertex.input, squareI]))
  have hB' : squareISlide k L A f R ∈
      foamCells k n (some (eraseZeros (L ++ [A, 1, 1 + f, 1] ++ R)))
        (mergeWord L A 1 ++ squareI (L ++ [A, 1]) 1 1 f)
        (squareI (L ++ [A + 1]) 1 1 f ++ mergeWord L A 1) :=
    mul_mem_cells (y := splitWord (L ++ [A + 1]) 1 (1 + f) ++
      (mergeWord L A 1 ++ mergeWord (L ++ [A, 1]) (1 + f) 1))
      (placed_mem _ _ hs.1 (w₁.trans (by simp [Vertex.input]))
        (by simp [Vertex.word, Vertex.input, squareI])
        (by simp [Vertex.word, Vertex.output]))
      (placed_mem _ _ hm.1 (by simp [Vertex.input]) (by simp [Vertex.word, Vertex.input])
        (by simp [Vertex.word, Vertex.output, squareI]))
  constructor
  · exact mul_mem_cells (y := mergeLeft L A 1 1 ++ squareI (L ++ [A, 1]) 1 1 f)
      (whisk_mem (mergeWord L (A + 1) 1) [] hB rfl (by simp) (by simp [mergeLeft]))
      (whisk_mem _ _ (mergeCoassoc_mem L A 1 1 ((1 + f) :: R) (by omega)) wI rfl rfl)
  · exact mul_mem_cells (y := mergeLeft L A 1 1 ++ squareI (L ++ [A, 1]) 1 1 f)
      (whisk_mem _ _ (mergeAssoc_mem L A 1 1 ((1 + f) :: R) (by omega)) wI rfl rfl)
      (whisk_mem (mergeWord L (A + 1) 1) [] hB' rfl (by simp [mergeLeft]) (by simp))

/-- The term is the second term of `R3KLR1` between the normal head and tail. -/
theorem secondTermBase_eq (hA : A + 2 ≤ n) (hf : f + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, f + 2, 1] ++ R))) (baseWeb L A f) (baseWeb L A f)
      (secondTermBase k L A f R)
      (whisk k [] (splitWord (L ++ [A]) 1 (1 + f)) (baseHead k L A f R) *
        whisk k (mergeWord L A 2) [] (tripleSecondA k (L ++ [A]) (f + 1) R) *
        whisk k [] (splitWord (L ++ [A]) 1 (1 + f)) (baseTail k L A f R)) := by
  obtain ⟨hl, hl'⟩ := squareLift_mem (k := k) (L := L) (R := R) hA hf
  have el := (squareLift_eq (k := k) (L := L) (R := R) hA hf).whisk []
    (splitWord (L ++ [A]) 1 (1 + f)) (o := some (eraseZeros (L ++ [A, f + 2, 1] ++ R)))
    wordAct_lowestSplit rfl rfl
  have er := (squareLower_eq (k := k) (L := L) (R := R) hA hf).whisk []
    (splitWord (L ++ [A]) 1 (1 + f)) (o := some (eraseZeros (L ++ [A, f + 2, 1] ++ R)))
    wordAct_lowestSplit rfl rfl
  have mH := el.mem_cells (whisk_mem (o := some (eraseZeros (L ++ [A, f + 2, 1] ++ R))) []
    (splitWord (L ++ [A]) 1 (1 + f)) hl wordAct_lowestSplit rfl rfl)
  have mT := whisk_mem (o := some (eraseZeros (L ++ [A, f + 2, 1] ++ R))) []
    (splitWord (L ++ [A]) 1 (1 + f)) hl' wordAct_lowestSplit rfl rfl
  have mT' := er.mem_cells mT
  have wl : wordAct (webAct n) (splitLeft (L ++ [A]) 1 1 f)
      (some (eraseZeros (L ++ [A, f + 2, 1] ++ R))) =
      some (eraseZeros (L ++ [A, 1, 1, f, 1] ++ R)) := by
    have := wordAct_splitLeft (n := n) (L ++ [A]) 1 1 f (1 :: R)
    simpa [show 1 + 1 + f = f + 2 by omega] using this
  obtain ⟨hS, hS'⟩ := rightMergesSlide_mem (k := k) (L := L) (R := R) hA (show f + 1 ≤ n by omega)
  have mS := whisk_mem (o := some (eraseZeros (L ++ [A, f + 2, 1] ++ R))) []
    (splitLeft (L ++ [A]) 1 1 f) hS wl rfl rfl
  obtain ⟨hb, hb'⟩ := baseHead_mem (k := k) (L := L) (R := R) hA hf
  have mB := whisk_mem (o := some (eraseZeros (L ++ [A, f + 2, 1] ++ R))) []
    (splitWord (L ++ [A]) 1 (1 + f)) hb wordAct_lowestSplit rfl rfl
  have mB' := whisk_mem (o := some (eraseZeros (L ++ [A, f + 2, 1] ++ R))) []
    (splitWord (L ++ [A]) 1 (1 + f)) hb' wordAct_lowestSplit rfl rfl
  have hc := pieceCell_coassoc_mem (k := k) (n := n) (L ++ [A]) 1 1 f (1 :: R)
  have ha := pieceCell_assoc_mem (k := k) (n := n) (L ++ [A]) 1 1 f (1 :: R)
  simp only [show 1 + 1 + f = f + 2 by omega, List.append_assoc, List.cons_append,
    List.nil_append] at hc ha
  have mC := whisk_mem (o := some (eraseZeros (L ++ [A, f + 2, 1] ++ R)))
    (mergeWord (L ++ [A + 2]) f 1 ++ mergeRight L A 1 1) [] hc (by simp) rfl rfl
  have mA := whisk_mem (o := some (eraseZeros (L ++ [A, f + 2, 1] ++ R)))
    (mergeWord (L ++ [A + 2]) f 1 ++ mergeRight L A 1 1) [] ha (by simp) rfl rfl
  have mD := whisk_mem (o := some (eraseZeros (L ++ [A, f + 2, 1] ++ R)))
    (mergeWord (L ++ [A + 2]) f 1) [] (digonCapCup_mem (k := k) (n := n) (L := L) (f := f)
      (R := 1 :: R) hA) (by simp) rfl rfl
  have ws : wordAct (webAct n) (splitWord (L ++ [A]) 2 f)
      (some (eraseZeros (L ++ [A, f + 2, 1] ++ R))) =
      some (eraseZeros (L ++ [A, 2, f, 1] ++ R)) := by
    rw [wordAct_splitWord' (L ++ [A]) 2 f (1 :: R) (by simp [add_comm 2 f])]
    simp
  have dg := (digon_past_merge (k := k) (L := L) (R := R) hA (show f + 1 ≤ n by omega)).whisk []
    (splitWord (L ++ [A]) 2 f) (o := some (eraseZeros (L ++ [A, f + 2, 1] ++ R))) ws rfl rfl
  obtain ⟨cl, cr⟩ := coassoc_past_merges (k := k) (L := L) (R := R) hA hf
  have mC' := whisk_mem (o := some (eraseZeros (L ++ [A, f + 2, 1] ++ R)))
    (mergeRight L A 1 1 ++ mergeWord (L ++ [A, 1, 1]) f 1) [] hc (by simp) rfl rfl
  have mA' := whisk_mem (o := some (eraseZeros (L ++ [A, f + 2, 1] ++ R)))
    (mergeRight L A 1 1 ++ mergeWord (L ++ [A, 1, 1]) f 1) [] ha (by simp) rfl rfl
  have wr : wordAct (webAct n) (splitRight (L ++ [A]) 1 1 f)
      (some (eraseZeros (L ++ [A, f + 2, 1] ++ R))) =
      some (eraseZeros (L ++ [A, 1, 1, f, 1] ++ R)) := by
    have := wordAct_splitRight (n := n) (L ++ [A]) 1 1 f (1 :: R)
    simpa [show 1 + 1 + f = f + 2 by omega] using this
  have hN := squareToN_mem (k := k) (n := n) (L ++ [A, 1]) 1 1 f R (by omega)
  have hI := squareToI_mem (k := k) (n := n) (L ++ [A, 1]) 1 1 f R (by omega)
  have wN : wordAct (webAct n) (splitWord (L ++ [A]) 1 (1 + f))
      (some (eraseZeros (L ++ [A, f + 2, 1] ++ R))) =
      some (eraseZeros (L ++ [A, 1] ++ [1 + f, 1] ++ R)) := by
    rw [wordAct_lowestSplit]
    simp
  have mN := whisk_mem (o := some (eraseZeros (L ++ [A, f + 2, 1] ++ R))) (mergeRight L A 1 1)
    (splitWord (L ++ [A]) 1 (1 + f)) hN wN rfl rfl
  have mI := whisk_mem (o := some (eraseZeros (L ++ [A, f + 2, 1] ++ R))) (mergeRight L A 1 1)
    (splitWord (L ++ [A]) 1 (1 + f)) hI wN rfl rfl
  simp only [tripleSecondA, secondTermBase, squareExchange, squareExchangeBack, baseWeb, baseHead,
    baseTail, squareLift, squareLower, eeCrossing, eeToDigon_eq, eeFromDigon_eq, digonCapCup,
    digonWeb, squareI, squareN, splitRight, splitLeft, mergeRight, eRung, placed, map_mul,
    whisk_whisk, List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
    Nat.reduceAdd, add_comm 1 f] at el er mH mT mT' mB mB' mC mA mD dg cl cr mC' mA' mN mI mS ⊢
  have s₁ := el.mul_right (mul_mem_cells mC (mul_mem_cells mD (mul_mem_cells mA mT)))
  have s₂ := FoamEq.mul_left (mul_mem_cells mH (mul_mem_cells mC (mul_mem_cells mD mA))) er
  have s₃ := (FoamEq.mul_left (mul_mem_cells mB mN) cl).mul_right
    (mul_mem_cells mD (mul_mem_cells mA mT'))
  have s₄ := (FoamEq.mul_left (mul_mem_cells mB (mul_mem_cells mN (mul_mem_cells mC'
    (mul_mem_cells mS mD)))) cr).mul_right (mul_mem_cells mI mB')
  have s₅ := (FoamEq.mul_left (mul_mem_cells mB (mul_mem_cells mN mC')) dg).mul_right
    (mul_mem_cells mA' (mul_mem_cells mI mB'))
  simp only [mul_assoc] at s₁ s₂ s₃ s₄ s₅ ⊢
  exact s₁.trans (s₂.trans (s₃.trans (s₄.trans s₅)))

end FoamCat
