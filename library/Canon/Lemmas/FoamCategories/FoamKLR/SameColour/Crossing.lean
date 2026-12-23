/-
The crossing of two rungs of the same colour.
-/
import Canon.Lemmas.FoamCategories.FoamCalculus.Blister
import Canon.Lemmas.FoamCategories.FoamCalculus.Seams

/-!
# The crossing of two rungs of the same colour

Two rungs `E_i E_i` are isomorphic to a rung `2` with a digon in it; the crossing is the cap
followed by the cup on this digon.

* `FoamCat.eeToDigon`, `FoamCat.eeFromDigon`: the isomorphism, with `eeToDigon_mul_eeFromDigon`.
* `FoamCat.eeCrossing`: the crossing.
* `FoamCat.eeCrossing_mul_self`: its square is zero.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable (k : Type u) [CommRing k] {n : ℕ}

/-- The webs of two rungs `E_i E_i` out of the labels `A`, `f + 2`. -/
def eeWeb (L : List ℕ) (A f : ℕ) : List WebStep :=
  eRung L (A + 1) f 1 ++ eRung L A (1 + f) 1

/-- A rung `2` with a digon of two 1-edges in it. -/
def digonWeb (L : List ℕ) (A f : ℕ) : List WebStep :=
  mergeWord L A 2 ++ (mergeWord (L ++ [A]) 1 1 ++ splitWord (L ++ [A]) 1 1) ++
    splitWord (L ++ [A]) 2 f

/-- From two rungs to the rung with a digon: an exchange of heights and two seam crossings. -/
noncomputable def eeToDigon (L : List ℕ) (A f : ℕ) (R : List ℕ) : FoamCell k :=
  placed k (mergeWord L (A + 1) 1) L (.interchangeInv (.merge A 1) [] (.split 1 f)) R
      (splitWord (L ++ [A]) 1 (1 + f)) *
    whisk k [] (splitRight (L ++ [A]) 1 1 f) (mergeCoassoc k L A 1 1 (f :: R)) *
    whisk k (mergeRight L A 1 1) [] (pieceCell k (L ++ [A]) (.coassoc 1 1 f) R)

/-- From the rung with a digon to two rungs. -/
noncomputable def eeFromDigon (L : List ℕ) (A f : ℕ) (R : List ℕ) : FoamCell k :=
  whisk k (mergeRight L A 1 1) [] (pieceCell k (L ++ [A]) (.assoc 1 1 f) R) *
    whisk k [] (splitRight (L ++ [A]) 1 1 f) (mergeAssoc k L A 1 1 (f :: R)) *
    placed k (mergeWord L (A + 1) 1) L (.interchange (.merge A 1) [] (.split 1 f)) R
      (splitWord (L ++ [A]) 1 (1 + f))

/-- The cap followed by the cup on the digon. -/
noncomputable def digonCapCup (L : List ℕ) (A f : ℕ) (R : List ℕ) : FoamCell k :=
  whisk k (mergeWord L A 2) (splitWord (L ++ [A]) 2 f)
    (pieceCell k (L ++ [A]) (.cap 1 1) (f :: R) * pieceCell k (L ++ [A]) (.cup 1 1) (f :: R))

/-- The crossing of two rungs of the same colour. -/
noncomputable def eeCrossing (L : List ℕ) (A f : ℕ) (R : List ℕ) : FoamCell k :=
  eeToDigon k L A f R * digonCapCup k L A f R * eeFromDigon k L A f R

variable {k} (L : List ℕ) (A f : ℕ) (R : List ℕ)

/-- The exchange of a merge and the split to its right, with zeros allowed. -/
theorem interchange_merge_split_mem (h : A + 1 ≤ n) :
    pieceCell k L (.interchange (.merge A 1) [] (.split 1 f)) R ∈
      foamCells k n (some (eraseZeros (L ++ [A, 1, 1 + f] ++ R)))
        (mergeWord L A 1 ++ splitWord (L ++ [A, 1]) 1 f)
        (splitWord (L ++ [A + 1]) 1 f ++ mergeWord L A 1) ∧
    pieceCell k L (.interchangeInv (.merge A 1) [] (.split 1 f)) R ∈
      foamCells k n (some (eraseZeros (L ++ [A, 1, 1 + f] ++ R)))
        (splitWord (L ++ [A + 1]) 1 f ++ mergeWord L A 1)
        (mergeWord L A 1 ++ splitWord (L ++ [A, 1]) 1 f) := by
  by_cases h₀ : A = 0 ∨ f = 0
  · rw [pieceCell_eq_one L R (π := .interchange (.merge A 1) [] (.split 1 f))
        (by simpa [FoamPiece.labels, Vertex.labels, eq_comm] using h₀),
      pieceCell_eq_one L R (π := .interchangeInv (.merge A 1) [] (.split 1 f))
        (by simpa [FoamPiece.labels, Vertex.labels, eq_comm] using h₀)]
    have e : mergeWord L A 1 ++ splitWord (L ++ [A, 1]) 1 f =
        splitWord (L ++ [A + 1]) 1 f ++ mergeWord L A 1 := by
      rcases h₀ with rfl | rfl
      · simp [mergeWord, splitWord]
      · simp [splitWord]
    exact ⟨one_mem_cells_of_eq _ e, one_mem_cells_of_eq _ e.symm⟩
  · obtain ⟨hA, hf⟩ := not_or.1 h₀
    have key := interchange_gen_mem (k := k) (n := n) (u := .merge A 1) (v := .split 1 f)
      (eraseZeros L) [] (eraseZeros R)
      (by simp [Vertex.step, Vertex.input, Vertex.output, webAct, WebStep.apply,
        WebStep.mergeLabels, h, Nat.pos_of_ne_zero hA])
      (by simp [Vertex.step, Vertex.input, Vertex.output, webAct, WebStep.apply,
        WebStep.splitLabels, Nat.pos_of_ne_zero hf])
    simpa [pieceCell, FoamPiece.labels, Vertex.labels, Vertex.step, Vertex.input, Vertex.output,
      mergeWord, splitWord, eraseZeros_cons, hA, hf, Ne.symm hA, Ne.symm hf] using key

/-- The two exchanges of a merge and the split to its right are inverse, with zeros allowed. -/
theorem interchange_merge_split_inverse (h : A + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, 1, 1 + f] ++ R)))
      (mergeWord L A 1 ++ splitWord (L ++ [A, 1]) 1 f)
      (mergeWord L A 1 ++ splitWord (L ++ [A, 1]) 1 f)
      (pieceCell k L (.interchange (.merge A 1) [] (.split 1 f)) R *
        pieceCell k L (.interchangeInv (.merge A 1) [] (.split 1 f)) R) 1 ∧
    FoamEq k n (some (eraseZeros (L ++ [A, 1, 1 + f] ++ R)))
      (splitWord (L ++ [A + 1]) 1 f ++ mergeWord L A 1)
      (splitWord (L ++ [A + 1]) 1 f ++ mergeWord L A 1)
      (pieceCell k L (.interchangeInv (.merge A 1) [] (.split 1 f)) R *
        pieceCell k L (.interchange (.merge A 1) [] (.split 1 f)) R) 1 := by
  by_cases h₀ : A = 0 ∨ f = 0
  · rw [pieceCell_eq_one L R (π := .interchange (.merge A 1) [] (.split 1 f))
        (by simpa [FoamPiece.labels, Vertex.labels, eq_comm] using h₀),
      pieceCell_eq_one L R (π := .interchangeInv (.merge A 1) [] (.split 1 f))
        (by simpa [FoamPiece.labels, Vertex.labels, eq_comm] using h₀), mul_one]
    exact ⟨FoamEq.refl _, FoamEq.refl _⟩
  · obtain ⟨hA, hf⟩ := not_or.1 h₀
    have key := interchange_mul_interchangeInv (k := k) (n := n) (u := .merge A 1)
      (v := .split 1 f) (eraseZeros L) [] (eraseZeros R)
      (by simp [Vertex.step, Vertex.input, Vertex.output, webAct, WebStep.apply,
        WebStep.mergeLabels, h, Nat.pos_of_ne_zero hA])
      (by simp [Vertex.step, Vertex.input, Vertex.output, webAct, WebStep.apply,
        WebStep.splitLabels, Nat.pos_of_ne_zero hf])
    simpa [pieceCell, FoamPiece.labels, Vertex.labels, Vertex.step, Vertex.input, Vertex.output,
      mergeWord, splitWord, eraseZeros_cons, hA, hf, Ne.symm hA, Ne.symm hf] using key

/-- The labels below the exchange in `eeWeb`. -/
theorem wordAct_splitWord_ee :
    wordAct (webAct n) (splitWord (L ++ [A]) 1 (1 + f))
        (some (eraseZeros (L ++ [A, f + 2] ++ R))) =
      some (eraseZeros (L ++ [A, 1, 1 + f] ++ R)) := by
  rw [wordAct_splitWord' (L ++ [A]) 1 (1 + f) R (by simp [show f + 2 = 1 + (1 + f) by omega])]
  simp

/-- The labels below the seam crossing of merges in `eeWeb`. -/
theorem wordAct_splitRight_ee :
    wordAct (webAct n) (splitRight (L ++ [A]) 1 1 f)
        (some (eraseZeros (L ++ [A, f + 2] ++ R))) =
      some (eraseZeros (L ++ [A, 1, 1] ++ f :: R)) := by
  rw [splitRight, wordAct_append, wordAct_splitWord_ee,
    wordAct_splitWord' (L ++ [A] ++ [1]) 1 f R (by simp)]
  simp

/-- The webs of two rungs, split at the exchange. -/
theorem eeWeb_eq :
    eeWeb L A f = mergeWord L (A + 1) 1 ++ (splitWord (L ++ [A + 1]) 1 f ++ mergeWord L A 1) ++
      splitWord (L ++ [A]) 1 (1 + f) := by
  simp [eeWeb, eRung]

/-- The webs after the exchange. -/
theorem exchanged_eq :
    mergeWord L (A + 1) 1 ++ (mergeWord L A 1 ++ splitWord (L ++ [A, 1]) 1 f) ++
        splitWord (L ++ [A]) 1 (1 + f) =
      mergeLeft L A 1 1 ++ splitRight (L ++ [A]) 1 1 f := by
  simp [mergeLeft, splitRight]

/-- The webs after the seam crossings. -/
theorem digonWeb_eq : mergeRight L A 1 1 ++ splitLeft (L ++ [A]) 1 1 f = digonWeb L A f := by
  simp [digonWeb, mergeRight, splitLeft]

variable {L A f R}

/-- The foam to the digon goes between its webs. -/
theorem eeToDigon_mem (h : A + 2 ≤ n) :
    eeToDigon k L A f R ∈ foamCells k n (some (eraseZeros (L ++ [A, f + 2] ++ R)))
      (eeWeb L A f) (digonWeb L A f) := by
  refine mul_mem_cells (y := mergeRight L A 1 1 ++ splitRight (L ++ [A]) 1 1 f) (mul_mem_cells
    (y := mergeLeft L A 1 1 ++ splitRight (L ++ [A]) 1 1 f) ?_ ?_) ?_
  · exact placed_mem _ _ (interchange_merge_split_mem L A f R (by omega)).2
      (wordAct_splitWord_ee L A f R) (eeWeb_eq L A f).symm (exchanged_eq L A f)
  · exact whisk_mem _ _ (mergeCoassoc_mem L A 1 1 (f :: R) (by omega))
      (wordAct_splitRight_ee L A f R) (by simp) (by simp)
  · exact whisk_mem _ _ (pieceCell_coassoc_mem (L ++ [A]) 1 1 f R)
      (by simp [show f + 2 = 1 + 1 + f by omega]) (by simp) (by simp [digonWeb_eq])

/-- The foam from the digon goes between its webs. -/
theorem eeFromDigon_mem (h : A + 2 ≤ n) :
    eeFromDigon k L A f R ∈ foamCells k n (some (eraseZeros (L ++ [A, f + 2] ++ R)))
      (digonWeb L A f) (eeWeb L A f) := by
  refine mul_mem_cells (y := mergeLeft L A 1 1 ++ splitRight (L ++ [A]) 1 1 f) (mul_mem_cells
    (y := mergeRight L A 1 1 ++ splitRight (L ++ [A]) 1 1 f) ?_ ?_) ?_
  · exact whisk_mem _ _ (pieceCell_assoc_mem (L ++ [A]) 1 1 f R)
      (by simp [show f + 2 = 1 + 1 + f by omega]) (by simp [digonWeb_eq]) (by simp)
  · exact whisk_mem _ _ (mergeAssoc_mem L A 1 1 (f :: R) (by omega))
      (wordAct_splitRight_ee L A f R) (by simp) (by simp)
  · exact placed_mem _ _ (interchange_merge_split_mem L A f R (by omega)).1
      (wordAct_splitWord_ee L A f R) (exchanged_eq L A f) (eeWeb_eq L A f).symm

/-- The cap and cup on the digon go from the digon to itself. -/
theorem digonCapCup_mem (h : A + 2 ≤ n) :
    digonCapCup k L A f R ∈ foamCells k n (some (eraseZeros (L ++ [A, f + 2] ++ R)))
      (digonWeb L A f) (digonWeb L A f) :=
  whisk_mem _ _ (mul_mem_cells (pieceCell_cap_mem (L ++ [A]) 1 1 (f :: R) (by omega))
      (pieceCell_cup_mem (L ++ [A]) 1 1 (f :: R) (by omega)))
    ((wordAct_splitWord' (L ++ [A]) 2 f R (by simp [Nat.add_comm 2 f])).trans (by simp))
    rfl rfl

/-- The crossing is a foam. -/
theorem eeCrossing_mem (h : A + 2 ≤ n) :
    eeCrossing k L A f R ∈ foamCells k n (some (eraseZeros (L ++ [A, f + 2] ++ R)))
      (eeWeb L A f) (eeWeb L A f) :=
  mul_mem_cells (mul_mem_cells (eeToDigon_mem h) (digonCapCup_mem h)) (eeFromDigon_mem h)

/-- The square of the cap and cup on the digon is zero. -/
theorem digonCapCup_mul_self (h : A + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, f + 2] ++ R))) (digonWeb L A f) (digonWeb L A f)
      (digonCapCup k L A f R * digonCapCup k L A f R) 0 := by
  have hcap := pieceCell_cap_mem (k := k) (L ++ [A]) 1 1 (f :: R) (n := n) (by omega)
  have hcup := pieceCell_cup_mem (k := k) (L ++ [A]) 1 1 (f :: R) (n := n) (by omega)
  have e := ((FoamEq.mul_left hcap (blister_eq_zero (k := k) (n := n) (L ++ [A]) (f :: R)
    (by omega))).mul_right hcup).whisk (mergeWord L A 2) (splitWord (L ++ [A]) 2 f)
    (o := some (eraseZeros (L ++ [A, f + 2] ++ R)))
    ((wordAct_splitWord' (L ++ [A]) 2 f R (by simp [Nat.add_comm 2 f])).trans (by simp))
    (X := digonWeb L A f) (Y := digonWeb L A f) rfl rfl
  simpa [digonCapCup, mul_assoc] using e

/-- The foam to the digon and the foam back are inverse on the digon. -/
theorem eeFromDigon_mul_eeToDigon (h : A + 2 ≤ n) (hf : f + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, f + 2] ++ R))) (digonWeb L A f) (digonWeb L A f)
      (eeFromDigon k L A f R * eeToDigon k L A f R) 1 := by
  have hi := ((interchange_merge_split_inverse (k := k) (n := n) L A f R (by omega)).1).whisk
    (mergeWord L (A + 1) 1) (splitWord (L ++ [A]) 1 (1 + f)) (wordAct_splitWord_ee L A f R)
    (exchanged_eq L A f) (exchanged_eq L A f)
  have hm := (mergeAssoc_mul_mergeCoassoc (k := k) (n := n) L A 1 1 (f :: R) (by omega)).whisk []
    (splitRight (L ++ [A]) 1 1 f) (wordAct_splitRight_ee L A f R) (List.nil_append _)
    (List.nil_append _)
  have ha : FoamEq k n (some (eraseZeros (L ++ [A, f + 2] ++ R))) (splitLeft (L ++ [A]) 1 1 f)
      (splitLeft (L ++ [A]) 1 1 f) (pieceCell k (L ++ [A]) (.assoc 1 1 f) R *
        pieceCell k (L ++ [A]) (.coassoc 1 1 f) R) 1 := by
    simpa [show f + 2 = 1 + 1 + f by omega] using
      assoc_mul_coassoc (k := k) (n := n) (L ++ [A]) 1 1 f R (by omega)
  have ha' := ha.whisk (mergeRight L A 1 1) [] rfl (X := digonWeb L A f) (Y := digonWeb L A f)
    (by simp [digonWeb_eq]) (by simp [digonWeb_eq])
  simp only [map_mul, map_one] at hi hm ha'
  have m₁ : whisk k (mergeRight L A 1 1) [] (pieceCell k (L ++ [A]) (.assoc 1 1 f) R) ∈
      foamCells k n (some (eraseZeros (L ++ [A, f + 2] ++ R))) (digonWeb L A f)
        (mergeRight L A 1 1 ++ splitRight (L ++ [A]) 1 1 f) :=
    whisk_mem _ _ (pieceCell_assoc_mem (L ++ [A]) 1 1 f R)
      (by simp [show f + 2 = 1 + 1 + f by omega])
      (by simp [digonWeb_eq]) (by simp)
  have m₂ : whisk k [] (splitRight (L ++ [A]) 1 1 f) (mergeAssoc k L A 1 1 (f :: R)) ∈
      foamCells k n (some (eraseZeros (L ++ [A, f + 2] ++ R)))
        (mergeRight L A 1 1 ++ splitRight (L ++ [A]) 1 1 f)
        (mergeLeft L A 1 1 ++ splitRight (L ++ [A]) 1 1 f) :=
    whisk_mem _ _ (mergeAssoc_mem L A 1 1 (f :: R) (by omega)) (wordAct_splitRight_ee L A f R)
      (by simp) (by simp)
  have m₃ : whisk k [] (splitRight (L ++ [A]) 1 1 f) (mergeCoassoc k L A 1 1 (f :: R)) ∈
      foamCells k n (some (eraseZeros (L ++ [A, f + 2] ++ R)))
        (mergeLeft L A 1 1 ++ splitRight (L ++ [A]) 1 1 f)
        (mergeRight L A 1 1 ++ splitRight (L ++ [A]) 1 1 f) :=
    whisk_mem _ _ (mergeCoassoc_mem L A 1 1 (f :: R) (by omega)) (wordAct_splitRight_ee L A f R)
      (by simp) (by simp)
  have m₄ : whisk k (mergeRight L A 1 1) [] (pieceCell k (L ++ [A]) (.coassoc 1 1 f) R) ∈
      foamCells k n (some (eraseZeros (L ++ [A, f + 2] ++ R)))
        (mergeRight L A 1 1 ++ splitRight (L ++ [A]) 1 1 f) (digonWeb L A f) :=
    whisk_mem _ _ (pieceCell_coassoc_mem (L ++ [A]) 1 1 f R)
      (by simp [show f + 2 = 1 + 1 + f by omega])
      (by simp) (by simp [digonWeb_eq])
  have s₁ := (FoamEq.mul_left (mul_mem_cells m₁ m₂) hi).mul_right (mul_mem_cells m₃ m₄)
  have s₂ := (FoamEq.mul_left m₁ hm).mul_right m₄
  simp only [eeFromDigon, eeToDigon, placed, mul_assoc, one_mul] at s₁ s₂ ha' ⊢
  exact s₁.trans (s₂.trans ha')

/-- The foam to the digon and the foam back are inverse on the two rungs. -/
theorem eeToDigon_mul_eeFromDigon (h : A + 2 ≤ n) (hf : f + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, f + 2] ++ R))) (eeWeb L A f) (eeWeb L A f)
      (eeToDigon k L A f R * eeFromDigon k L A f R) 1 := by
  have hi := ((interchange_merge_split_inverse (k := k) (n := n) L A f R (by omega)).2).whisk
    (mergeWord L (A + 1) 1) (splitWord (L ++ [A]) 1 (1 + f)) (wordAct_splitWord_ee L A f R)
    (eeWeb_eq L A f).symm (eeWeb_eq L A f).symm
  have hm := (mergeCoassoc_mul_mergeAssoc (k := k) (n := n) L A 1 1 (f :: R) (by omega)).whisk []
    (splitRight (L ++ [A]) 1 1 f) (wordAct_splitRight_ee L A f R) (List.nil_append _)
    (List.nil_append _)
  have ha : FoamEq k n (some (eraseZeros (L ++ [A, f + 2] ++ R))) (splitRight (L ++ [A]) 1 1 f)
      (splitRight (L ++ [A]) 1 1 f) (pieceCell k (L ++ [A]) (.coassoc 1 1 f) R *
        pieceCell k (L ++ [A]) (.assoc 1 1 f) R) 1 := by
    simpa [show f + 2 = 1 + 1 + f by omega] using
      coassoc_mul_assoc (k := k) (n := n) (L ++ [A]) 1 1 f R (by omega)
  have ha' := ha.whisk (mergeRight L A 1 1) [] rfl
    (X := mergeRight L A 1 1 ++ splitRight (L ++ [A]) 1 1 f)
    (Y := mergeRight L A 1 1 ++ splitRight (L ++ [A]) 1 1 f) (by simp) (by simp)
  simp only [map_mul, map_one] at hi hm ha'
  have m₀ : placed k (mergeWord L (A + 1) 1) L (.interchangeInv (.merge A 1) [] (.split 1 f)) R
        (splitWord (L ++ [A]) 1 (1 + f)) ∈
      foamCells k n (some (eraseZeros (L ++ [A, f + 2] ++ R))) (eeWeb L A f)
        (mergeLeft L A 1 1 ++ splitRight (L ++ [A]) 1 1 f) :=
    placed_mem _ _ (interchange_merge_split_mem L A f R (by omega)).2
      (wordAct_splitWord_ee L A f R) (eeWeb_eq L A f).symm (exchanged_eq L A f)
  have m₁ : placed k (mergeWord L (A + 1) 1) L (.interchange (.merge A 1) [] (.split 1 f)) R
        (splitWord (L ++ [A]) 1 (1 + f)) ∈
      foamCells k n (some (eraseZeros (L ++ [A, f + 2] ++ R)))
        (mergeLeft L A 1 1 ++ splitRight (L ++ [A]) 1 1 f) (eeWeb L A f) :=
    placed_mem _ _ (interchange_merge_split_mem L A f R (by omega)).1
      (wordAct_splitWord_ee L A f R) (exchanged_eq L A f) (eeWeb_eq L A f).symm
  have m₂ : whisk k [] (splitRight (L ++ [A]) 1 1 f) (mergeAssoc k L A 1 1 (f :: R)) ∈
      foamCells k n (some (eraseZeros (L ++ [A, f + 2] ++ R)))
        (mergeRight L A 1 1 ++ splitRight (L ++ [A]) 1 1 f)
        (mergeLeft L A 1 1 ++ splitRight (L ++ [A]) 1 1 f) :=
    whisk_mem _ _ (mergeAssoc_mem L A 1 1 (f :: R) (by omega)) (wordAct_splitRight_ee L A f R)
      (by simp) (by simp)
  have m₃ : whisk k [] (splitRight (L ++ [A]) 1 1 f) (mergeCoassoc k L A 1 1 (f :: R)) ∈
      foamCells k n (some (eraseZeros (L ++ [A, f + 2] ++ R)))
        (mergeLeft L A 1 1 ++ splitRight (L ++ [A]) 1 1 f)
        (mergeRight L A 1 1 ++ splitRight (L ++ [A]) 1 1 f) :=
    whisk_mem _ _ (mergeCoassoc_mem L A 1 1 (f :: R) (by omega)) (wordAct_splitRight_ee L A f R)
      (by simp) (by simp)
  have s₁ := (FoamEq.mul_left (mul_mem_cells m₀ m₃) ha').mul_right (mul_mem_cells m₂ m₁)
  have s₂ := (FoamEq.mul_left m₀ hm).mul_right m₁
  simp only [eeFromDigon, eeToDigon, placed, mul_assoc, one_mul] at s₁ s₂ hi ⊢
  exact s₁.trans (s₂.trans hi)

/-- The square of the crossing of two rungs of the same colour is zero. -/
theorem eeCrossing_mul_self (h : A + 2 ≤ n) (hf : f + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, f + 2] ++ R))) (eeWeb L A f) (eeWeb L A f)
      (eeCrossing k L A f R * eeCrossing k L A f R) 0 := by
  have hP := eeToDigon_mem (k := k) (L := L) (f := f) (R := R) h
  have hX := digonCapCup_mem (k := k) (L := L) (f := f) (R := R) h
  have hQ := eeFromDigon_mem (k := k) (L := L) (f := f) (R := R) h
  have s₁ := (FoamEq.mul_left (mul_mem_cells hP hX) (eeFromDigon_mul_eeToDigon h hf)).mul_right
    (mul_mem_cells hX hQ)
  have s₂ := (FoamEq.mul_left hP (digonCapCup_mul_self h)).mul_right hQ
  simp only [eeCrossing, mul_assoc, one_mul, mul_zero, zero_mul] at s₁ s₂ ⊢
  exact s₁.trans s₂

end FoamCat
