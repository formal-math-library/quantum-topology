/-
The dotted caps and cups of two squares in the thin ladders.
-/
import Canon.Lemmas.FoamCategories.Bending.SplitPasses
import Canon.Lemmas.FoamCategories.Bending.SquareRetracts
import Canon.Lemmas.FoamCategories.Foamation.RhoSquares

/-!
# The caps and cups of bent squares in thin ladders

Split into ladders, a dotted cap from `E F` is the dots, the crossings of the rung of `E` with
the ladder of the other colour and its crossings with the rest of its own block; a dotted cup
into `F E` is the crossings of one rung with a ladder of the other colour and the dots.

* `FoamCat.twoSplits_mul_cap`, `FoamCat.twoSplits_mul_cup`.
-/

universe u

open PresentedBicategory

noncomputable section

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ} {L : List ℕ} {R : List ℕ}

/-- The rungs behind an empty upright. -/
theorem eRung_append_zero (a b r : ℕ) : eRung (L ++ [0]) a b r = eRung L a b r := by
  simp [eRung, mergeWord, splitWord, eraseZeros]

/-- The dot behind an empty upright. -/
theorem dotFoam_append_zero (a b : ℕ) : dotFoam k (L ++ [0]) a b R = dotFoam k L a b R := by
  simp [dotFoam, placed, mergeWord, splitWord, pieceCell, eraseZeros]

/-- An empty upright after the two of a dot. -/
theorem dotFoam_cons_zero (a b : ℕ) : dotFoam k L a b (0 :: R) = dotFoam k L a b R := by
  simp [dotFoam, placed, pieceCell, eraseZeros, List.filter_cons]

/-- An empty upright after a piece. -/
theorem pieceCell_cons_zero (π : FoamPiece) :
    pieceCell k L π (0 :: R) = pieceCell k L π R :=
  pieceCell_congr π rfl (by simp [eraseZeros])

/-- The rung that is all of a thick rung passes down to it: a cap of their digon. -/
theorem thickSplit_mul_passDown_empty : ∀ {A : ℕ}, A + 1 ≤ n →
    FoamEq k n (some (eraseZeros (L ++ [A + 1] ++ R)))
      (eRung L A 0 1 ++ eRung L 0 1 A) (ladder L 0 (A + 1) 0)
      (whisk k (eRung L A 0 1) [] (thickSplit k L 0 R A 1) * passDown k L 0 R A 0)
      (pieceCell k L (.cap A 1) R * thickSplit k L 0 R (A + 1) 0)
  | 0, _ => .of_eq (by
      rw [pieceCell_eq_one L R (by simp [FoamPiece.labels])]
      simp [thickSplit, passDown])
  | A + 1, hA => by
    have ho : some (eraseZeros (L ++ [A + 1 + 1] ++ R)) = ladderLabels L 0 (A + 2) 0 R := by
      simp [ladderLabels, eraseZeros]
    have e₁ := thickSplit_mul_passDown (k := k) (n := n) (L := L) (A := 0) (R := R) (r := A)
      (f := 0) (by omega) (by omega)
    have hS := thickSplit_mem (k := k) (n := n) (L := L) (A := 0) (R := R) (r := A + 2) (f := 0)
      (by omega) (by omega)
    have e₂ := (rungsMerge_zero (k := k) (n := n) L (A + 1) 1 0 R (by omega)).mul_right
      (z := ladder L 0 (A + 2) 0)
      (by rw [eRung_empty] at hS
          simpa [ho, ladderLabels, eraseZeros] using hS)
    have u : ∀ P, pieceCell k L (.coassoc (A + 1) 1 0) P = 1 := fun P =>
      pieceCell_eq_one L P (by simp [FoamPiece.labels])
    simp only [digonSeam, u, map_one, one_mul, pieceCell_cons_zero, eRung_empty, Nat.add_zero,
      Nat.zero_add, splitWord_eq_nil _ _ _ (Or.inr rfl), whisk_nil] at e₁ e₂ ⊢
    rw [ho] at e₂ ⊢
    exact e₁.trans e₂

variable [IsDomain k]

/-- The splitting of a thick rung on empty uprights starts with a cup of the lowest rung. -/
theorem thickSplit_bottom_cup (x : ℕ) : ∀ {B : ℕ}, B + 1 ≤ n →
    FoamEq k n (ladderLabels (L ++ [x]) 0 (B + 1) 0 R) [] (ladder (L ++ [x]) 0 (B + 1) 0)
      (thickSplit k (L ++ [x]) 0 R (B + 1) 0)
      (pieceCell k (L ++ [x]) (.cup 1 B) R *
        whisk k [] (eRung (L ++ [x]) 0 B 1) (thickSplit k (L ++ [x]) 1 R B 0))
  | 0, _ => .of_eq (by
      rw [pieceCell_eq_one (L ++ [x]) R (by simp [FoamPiece.labels])]
      simp [thickSplit])
  | B + 1, hB => thickSplit_bottom (isUprights_one x) hB

omit [IsDomain k] in
/-- The two thick rungs under the rung of `E` are the rung of `F`. -/
theorem twoRungsWeb_one (A b : ℕ) : twoRungsWeb L 1 A b = fRung L A b 1 := by
  simp [twoRungsWeb, fRung, eRung, mergeWord_eq_nil, splitWord, eraseZeros]

omit [IsDomain k] in
/-- A thick crossing into a rung that fills the middle upright is an unzip. -/
theorem thickUp_zero (A b : ℕ) :
    thickUp k L A b 0 R = placed k (mergeWord L A 1) (L ++ [A]) (.unzip 1 b) R [] := by
  rw [thickUp, (swap_eq_one L (.merge A 1) [] (.split b 0) R (by simp [Vertex.labels])).1,
    mul_one, placed, placed, pieceCell_cons_zero, splitWord_eq_nil _ _ _ (Or.inr rfl)]

/-- The labels over the split of the rung of `F`. -/
theorem wordAct_cut_split (A b : ℕ) :
    wordAct (webAct n) (splitWord L A 1) (some (eraseZeros (L ++ [A + 1, b] ++ R))) =
      some (eraseZeros (L ++ [A, 1, b] ++ R)) := by
  simpa using wordAct_splitWord (n := n) L A 1 (b :: R)

/-- The crossings of the cap split into ladders. -/
theorem twoSplits_mul_capCross {A B : ℕ} (hA : A + 1 ≤ n) (hB : B + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A + 1, B + 1] ++ R)))
      (eRung L A (B + 1) 1 ++ fRung L A (B + 1) 1) (twoLadders L 0 (A + 1) (B + 1))
      (whisk k (eRung L A (B + 1) 1) [] (twoSplits k L 1 A (B + 1) R) *
        (whisk k [] (ladder L 0 A 1) (crossUpPass k L A R (B + 1) 0) *
          whisk k (ladder (L ++ [A + 1]) 0 (B + 1) 0) []
            (passDown k L 0 ((B + 1) :: R) A 0)))
      (capEFFoam k L A (B + 1) R * twoSplits k L 0 (A + 1) (B + 1) R) := by
  obtain ⟨b, hb⟩ : ∃ b, b = B + 1 := ⟨_, rfl⟩
  rw [← hb]
  set o := some (eraseZeros (L ++ [A + 1, b] ++ R)) with ho
  set o₁ := some (eraseZeros (L ++ [A, 1, b] ++ R)) with ho₁
  set E := eRung L A b 1 with hE
  set M := eRung (L ++ [A]) 1 0 b with hM
  set S₁ := splitWord L A 1 with hS₁
  set E₀ := eRung L A 0 1 with hE₀
  set ladB := ladder (L ++ [A + 1]) 0 b 0 with hladB
  set lad₀ := ladder L 0 A 1 with hlad₀
  set lad₁ := ladder (L ++ [A]) 1 b 0 with hlad₁
  set T₀ := thickSplit k L 0 (b :: R) A 1 with hT₀
  set T₁ := thickSplit k (L ++ [A]) 1 R b 0 with hT₁
  set T₁' := thickSplit k (L ++ [A + 1]) 0 R b 0 with hT₁'
  set U := thickUp k L A b 0 R with hU
  set PD := passDown k L 0 (b :: R) A 0 with hPD
  set W := thickSplit k L 0 (b :: R) (A + 1) 0 with hW
  set cap := pieceCell k L (.cap A 1) (b :: R) with hcap
  have hlad : ladder L 0 (A + 1) 0 = E₀ ++ lad₀ := by simp [ladder, hE₀, hlad₀]
  have hE₀' : eRung L 0 0 (A + 1) = [] := by simp [eRung_empty, splitWord_eq_nil]
  have hS₁e : eRung L 0 1 A = S₁ := eRung_empty L 1 A
  have hact : wordAct (webAct n) S₁ o = o₁ := wordAct_cut_split A b
  have hact' : wordAct (webAct n) lad₀ o = o₁ := by
    have h := wordAct_ladder (n := n) (L := L) (A := 0) (R := b :: R) (r := A) (f := 1) (by omega)
    simpa [ladderLabels, ho, ho₁, hlad₀, eraseZeros] using h
  have hE₀S₁ : wordAct (webAct n) (E₀ ++ S₁) o = o := by
    rw [wordAct_append, hact, hE₀, ho₁]
    have := wordAct_eRung (n := n) L A 0 1 (b :: R) hA
    simpa [ho, eraseZeros] using this
  have mT₀ : T₀ ∈ foamCells k n o S₁ lad₀ := by
    simpa [ladderLabels, ho, hT₀, hlad₀, hS₁e, eraseZeros] using
      thickSplit_mem (k := k) (n := n) (L := L) (A := 0) (R := b :: R) (r := A) (f := 1)
        (by omega) (by omega)
  have mT₁ : T₁ ∈ foamCells k n o₁ M lad₁ := by
    simpa [ladderLabels, ho₁, hT₁, hlad₁, hM] using
      thickSplit_mem (k := k) (n := n) (L := L ++ [A]) (A := 1) (R := R) (r := b) (f := 0)
        (by omega) (by omega)
  have mT₁' : T₁' ∈ foamCells k n o [] ladB := by
    simpa [ladderLabels, ho, hT₁', hladB, eRung_empty, splitWord_eq_nil, eraseZeros] using
      thickSplit_mem (k := k) (n := n) (L := L ++ [A + 1]) (A := 0) (R := R) (r := b) (f := 0)
        (by omega) (by omega)
  have mCUP : crossUpPass k L A R b 0 ∈ foamCells k n o₁ (E ++ lad₁) (ladB ++ E₀) :=
    crossUpPass_mem (r := b) (f := 0) hA (by omega) (by omega)
  have mU : whisk k [] S₁ U ∈ foamCells k n o (E ++ M ++ S₁) (E₀ ++ S₁) :=
    whisk_mem _ _ (thickUp_mem (k := k) (n := n) L A b 0 R hA (by omega) (by omega)) hact
      (by simp [hE, hM]) (by simp [hE₀, eRung, mergeWord_eq_nil, splitWord_eq_nil])
  have mPD : whisk k ladB [] PD ∈ foamCells k n o (ladB ++ ladder L 0 (A + 1) 0)
      (ladB ++ ladder L 0 (A + 1) 0) := by
    refine whisk_mem _ _ (passDown_mem (by omega)) ?_ (by simp) (by simp)
    simp [ladderLabels, ho, eraseZeros]
  have mE₀ : whisk k (ladB ++ E₀) [] T₀ ∈
      foamCells k n o (ladB ++ E₀ ++ S₁) (ladB ++ E₀ ++ lad₀) :=
    whisk_mem _ _ mT₀ rfl (by simp) (by simp)
  have mcap : cap ∈ foamCells k n o (E₀ ++ S₁) [] := by
    simpa [ho, hcap, hE₀, hS₁, eRung, mergeWord_eq_nil, splitWord_eq_nil, splitWord,
      eraseZeros] using pieceCell_cap_mem (k := k) (n := n) L A 1 (b :: R) hA
  have mW : whisk k ladB [] W ∈ foamCells k n o ladB (ladB ++ ladder L 0 (A + 1) 0) := by
    refine whisk_mem _ _ (thickSplit_mem (by omega) (by omega)) ?_ ?_ (by simp)
    · simp [ladderLabels, ho, eraseZeros]
    · simp [hE₀']
  have s₁ := (FoamEq.mul_left
    (whisk_mem E S₁ mT₁ hact (X := E ++ M ++ S₁) (Y := E ++ lad₁ ++ S₁) rfl rfl)
    (FoamEq.exchange mT₀ hact mCUP).symm).mul_right
      (p := whisk k ladB [] PD) (z := ladB ++ ladder L 0 (A + 1) 0)
      (by simpa [hlad] using mPD)
  have c : FoamEq k n o₁ (E ++ M) (ladB ++ E₀)
      (whisk k E [] T₁ * crossUpPass k L A R b 0) (U * whisk k [] E₀ T₁') := by
    have h := thickSplit_mul_crossUpPass (k := k) (n := n) (L := L) (R := R) (p := A) (r := B)
      (f := 0) hA hB (by omega)
    rwa [← hb] at h
  have s₂ := (c.whisk [] S₁ hact (X := E ++ M ++ S₁) (Y := ladB ++ E₀ ++ S₁) (by simp)
    (by simp)).mul_right (p := whisk k (ladB ++ E₀) [] T₀ * whisk k ladB [] PD)
      (z := ladB ++ ladder L 0 (A + 1) 0) (mul_mem_cells mE₀ (by simpa [hlad] using mPD))
  have d := (thickSplit_mul_passDown_empty (k := k) (n := n) (L := L) (R := b :: R) hA).whisk
    (o := o) ladB [] (by simp [ho]) (X := ladB ++ E₀ ++ S₁) (Y := ladB ++ ladder L 0 (A + 1) 0)
    (by simp [hE₀, hS₁e]) (by simp)
  have s₃ := FoamEq.mul_left mU (FoamEq.mul_left
    (whisk_mem [] (E₀ ++ S₁) mT₁' hE₀S₁ (X := E₀ ++ S₁) (Y := ladB ++ E₀ ++ S₁) (by simp)
      (by simp)) d)
  have s₄ := FoamEq.mul_left mU ((FoamEq.exchange mcap hE₀S₁ mT₁').mul_right
    (by simpa using mW))
  have r₁ : whisk k E [] (twoSplits k L 1 A b R) =
      whisk k E S₁ T₁ * whisk k (E ++ lad₁) [] T₀ := by
    simp [twoSplits, hT₁, hT₀, hlad₁, hS₁e, whisk_whisk]
  have r₂ : twoSplits k L 0 (A + 1) b R = T₁' * whisk k ladB [] W := by
    simp [twoSplits, hT₁', hW, hladB, hE₀', whisk_nil]
  have r₃ : capEFFoam k L A b R = whisk k [] S₁ U * cap := by
    simp [capEFFoam, hU, hcap, hS₁, thickUp_zero, placed, whisk_whisk, whisk_nil]
  simp only [map_mul, whisk_whisk, whisk_nil, List.nil_append, List.append_nil, List.append_assoc,
    mul_assoc, ← hT₀, ← hPD, ← hW, ← hcap] at s₁ s₂ s₃ s₄
  rw [r₁, r₂, r₃]
  simp only [mul_assoc]
  have key := s₁.trans (s₂.trans (s₃.trans s₄))
  simpa [twoLadders, twoRungsWeb_one, hladB, hlad, hM, hS₁, fRung, eRung, mergeWord_eq_nil,
    splitWord_eq_nil] using key

/-- The labels over the two thick rungs and over their ladders. -/
theorem wordAct_twoLadders {A b q : ℕ} (hA : A ≤ n) (hq : q + b ≤ n) :
    wordAct (webAct n) (twoRungsWeb L q A b) (ladderLabels L 0 A q (b :: R)) =
        some (eraseZeros (L ++ [A, q + b] ++ R)) ∧
      wordAct (webAct n) (twoLadders L q A b) (ladderLabels L 0 A q (b :: R)) =
        some (eraseZeros (L ++ [A, q + b] ++ R)) := by
  have hw := wordAct_lower (n := n) (L := L) (q := q) (B := b) (R := R) (A := A) hA
  refine ⟨?_, ?_⟩
  · rw [twoRungsWeb, wordAct_append, hw.1, wordAct_eRung_ladder hq]
    simp [eraseZeros, List.filter_cons]
  · rw [twoLadders, wordAct_append, hw.2, wordAct_ladder hq]
    simp [eraseZeros, List.filter_cons]

/-- **A dotted cap from `E F` split into ladders.** -/
theorem twoSplits_mul_cap {A B : ℕ} (hA : A + 1 ≤ n) (hB : B + 2 ≤ n) (l : ℕ) :
    FoamEq k n (some (eraseZeros (L ++ [A + 1, B + 1] ++ R)))
      (eRung L A (B + 1) 1 ++ fRung L A (B + 1) 1) (twoLadders L 0 (A + 1) (B + 1))
      (whisk k (eRung L A (B + 1) 1) [] (twoSplits k L 1 A (B + 1) R) *
        (whisk k [] (twoLadders L 1 A (B + 1)) (dotFoam k L A (B + 1) R) ^ l *
          (whisk k [] (ladder L 0 A 1) (crossUpPass k L A R (B + 1) 0) *
            whisk k (ladder (L ++ [A + 1]) 0 (B + 1) 0) []
              (passDown k L 0 ((B + 1) :: R) A 0))))
      (bentCap k L A (B + 1) R l * twoSplits k L 0 (A + 1) (B + 1) R) := by
  set E := eRung L A (B + 1) 1 with hE
  set o := some (eraseZeros (L ++ [A + 1, B + 1] ++ R)) with ho
  have eo : ladderLabels L 0 A 1 ((B + 1) :: R) = o := by
    simp [ladderLabels, ho, eraseZeros]
  have hlab := wordAct_twoLadders (n := n) (L := L) (R := R) (q := 1) (A := A) (b := B + 1)
    (by omega) (by omega)
  rw [eo, show 1 + (B + 1) = B + 1 + 1 by omega] at hlab
  have hdot : dotFoam k L A (B + 1) R ∈
      foamCells k n (some (eraseZeros (L ++ [A, B + 1 + 1] ++ R))) E E :=
    dotFoam_mem L A (B + 1) R
  have mι := twoSplits_mem (k := k) (n := n) (L := L) (q := 1) (A := A) (B := B + 1) (R := R)
    (by omega) (by omega)
  rw [eo] at mι
  have mCP : whisk k [] (ladder L 0 A 1) (crossUpPass k L A R (B + 1) 0) *
      whisk k (ladder (L ++ [A + 1]) 0 (B + 1) 0) [] (passDown k L 0 ((B + 1) :: R) A 0) ∈
        foamCells k n o (E ++ twoLadders L 1 A (B + 1)) (twoLadders L 0 (A + 1) (B + 1)) := by
    refine mul_mem_cells (y := twoLadders L 0 (A + 1) (B + 1))
      (whisk_mem _ _ (crossUpPass_mem (r := B + 1) (f := 0) hA (by omega) (by omega)) ?_
        (by simp [hE, twoLadders]) (by simp [twoLadders, ladder]))
      (whisk_mem _ _ (passDown_mem (by omega)) ?_ (by simp [twoLadders]) (by simp [twoLadders]))
    · have h := wordAct_ladder (n := n) (L := L) (A := 0) (R := (B + 1) :: R) (r := A) (f := 1)
        (by omega)
      simpa [ladderLabels, ho, eraseZeros] using h
    · simp [ladderLabels, ho, eraseZeros]
  have e₁ := (FoamEq.exchange mι hlab.1 (pow_mem_cells hdot l)).symm.mul_right mCP
  have e₂ := FoamEq.mul_left
    (whisk_mem [] (twoRungsWeb L 1 A (B + 1)) (pow_mem_cells hdot l) hlab.1
      (X := E ++ twoRungsWeb L 1 A (B + 1)) (Y := E ++ twoRungsWeb L 1 A (B + 1)) (by simp)
      (by simp))
    (by
      simpa [ho, hE, twoRungsWeb_one] using
        twoSplits_mul_capCross (k := k) (n := n) (L := L) (R := R) (A := A) (B := B) hA hB)
  simp only [bentCap, twoRungsWeb_one, map_pow, mul_assoc, ← hE] at e₁ e₂ ⊢
  exact e₁.trans e₂

omit [IsDomain k] in
/-- A thick crossing out of a rung that fills the middle upright is a zip. -/
theorem thickDown_zero (a B : ℕ) :
    thickDown k L a 0 B R =
      whisk k [] (splitWord (L ++ [a]) 1 B) (squareToI k L 1 a 0 (B :: R)) := by
  rw [thickDown, (swap_eq_one L (.split a 0) [] (.split 1 B) R (by simp [Vertex.labels])).2,
    map_one, one_mul, Nat.add_zero]

omit [IsDomain k] in
/-- The square that is all zip. -/
theorem squareToI_zero {a : ℕ} (h : a + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [a, 1] ++ R))) [] (splitWord L a 1 ++ mergeWord L a 1)
      (squareToI k L 1 a 0 R) (pieceCell k L (.zip a 1) R) := by
  have u₁ : ∀ A C, pieceCell k A (.cap a 0) C = 1 := fun A C =>
    pieceCell_eq_one A C (by simp [FoamPiece.labels])
  have u₂ : ∀ A C, pieceCell k A (.cup a 0) C = 1 := fun A C =>
    pieceCell_eq_one A C (by simp [FoamPiece.labels])
  have u₃ : ∀ A C, pieceCell k A (.assoc a 0 1) C = 1 := fun A C =>
    pieceCell_eq_one A C (by simp [FoamPiece.labels])
  have u₄ : ∀ A C, pieceCell k A (.unzip 0 1) C = 1 := fun A C =>
    pieceCell_eq_one A C (by simp [FoamPiece.labels])
  have z := (isWebAdjoint_split (k := k) (n := n) L a 1 R h).zigzag_right.whisk
    (o := some (eraseZeros (L ++ [a, 1] ++ R))) (splitWord L a 1) [] (by simp)
    (X := splitWord L a 1 ++ mergeWord L a 1) (Y := splitWord L a 1 ++ mergeWord L a 1)
    (by simp) (by simp)
  have e := FoamEq.mul_left (pieceCell_zip_mem L a 1 R h) z
  simp only [map_mul, map_one, whisk_whisk, List.append_nil, mul_one] at e
  simpa [squareToI, mergeAssoc, placed, squareI, squareN, mergeLeft, mergeRight, u₁, u₂, u₃, u₄,
    whisk_whisk, mergeWord_eq_nil, splitWord_eq_nil, mul_assoc] using e

/-- **A dotted cup into `F E` split into ladders.** -/
theorem twoSplits_mul_cup {A B : ℕ} (hA : A + 2 ≤ n) (hB : B + 1 ≤ n) (l : ℕ) :
    FoamEq k n (some (eraseZeros (L ++ [A + 1, B + 1] ++ R))) []
      (twoLadders L 1 (A + 1) B ++ eRung L (A + 1) B 1)
      (twoSplits k L 0 (A + 1) (B + 1) R *
        (whisk k (ladder (L ++ [A + 1]) 1 B 0) [] (crossDownPass k L B R (A + 1) 0) *
          whisk k (twoLadders L 1 (A + 1) B) [] (dotFoam k L (A + 1) B R) ^ l))
      (bentCup k L (A + 1) B R l *
        whisk k [] (eRung L (A + 1) B 1) (twoSplits k L 1 (A + 1) B R)) := by
  set o := some (eraseZeros (L ++ [A + 1, B + 1] ++ R)) with ho
  set M := eRung (L ++ [A + 1]) 1 0 B with hM
  set S₁ := splitWord L (A + 1) 1 with hS₁
  set E := eRung L (A + 1) B 1 with hE
  set E' := eRung (L ++ [A + 1]) 0 B 1 with hE'
  set lad₁ := ladder (L ++ [A + 1]) 1 B 0 with hlad₁
  set lad₀ := ladder L 0 (A + 1) 1 with hlad₀
  set T := thickSplit k (L ++ [A + 1]) 1 R B 0 with hT
  set T₀ := thickSplit k L 0 (B :: R) (A + 1) 1 with hT₀
  set W := thickSplit k L 0 ((B + 1) :: R) (A + 1) 0 with hW
  set D := thickDown k L (A + 1) 0 B R with hD
  set CDP := crossDownPass k L B R (A + 1) 0 with hCDP
  set cup := pieceCell k (L ++ [A + 1]) (.cup 1 B) R with hcup
  have hS₁e : eRung L 0 1 (A + 1) = S₁ := eRung_empty L 1 (A + 1)
  have hW₀ : eRung L 0 0 (A + 1) = [] := by simp [eRung_empty, splitWord_eq_nil]
  have hE'e : E' = splitWord (L ++ [A + 1]) 1 B := eRung_empty (L ++ [A + 1]) B 1
  have hladb : ladder (L ++ [A + 1]) 0 (B + 1) 0 = lad₁ ++ E' := by
    simpa [hlad₁, hE'] using ladder_bottom (L := L ++ [A + 1]) (A := 0) B 0
  have hactE : wordAct (webAct n) E o = some (eraseZeros (L ++ [A + 1 + 1, B] ++ R)) := by
    rw [hE, ho, Nat.add_comm B 1]
    exact wordAct_eRung L (A + 1) B 1 R (by omega)
  have hactE' : wordAct (webAct n) E' o = some (eraseZeros (L ++ [A + 1, 1, B] ++ R)) := by
    rw [hE'e, ho, Nat.add_comm B 1]
    simpa using wordAct_splitWord (n := n) (L ++ [A + 1]) 1 B R
  have hactS : wordAct (webAct n) (S₁ ++ E) o = some (eraseZeros (L ++ [A + 1, 1, B] ++ R)) := by
    rw [wordAct_append, hactE, hS₁]
    exact wordAct_cut_split (A + 1) B
  have mT : T ∈ foamCells k n (some (eraseZeros (L ++ [A + 1, 1, B] ++ R))) M lad₁ := by
    simpa [ladderLabels, hT, hlad₁, hM] using
      thickSplit_mem (k := k) (n := n) (L := L ++ [A + 1]) (A := 1) (R := R) (r := B) (f := 0)
        (by omega) (by omega)
  have mT₀ : T₀ ∈ foamCells k n (some (eraseZeros (L ++ [A + 1 + 1, B] ++ R))) S₁ lad₀ := by
    simpa [ladderLabels, hT₀, hlad₀, hS₁e, eraseZeros] using
      thickSplit_mem (k := k) (n := n) (L := L) (A := 0) (R := B :: R) (r := A + 1) (f := 1)
        (by omega) (by omega)
  have mD : D ∈ foamCells k n o E' (S₁ ++ E) := by
    have h := thickDown_mem (k := k) (n := n) L 0 (A + 1) B R hB (by omega)
    simpa [ho, hD, hE', hS₁, hE, splitWord_eq_nil] using h
  have mcup : cup ∈ foamCells k n o [] (M ++ E') := by
    simpa [ho, hcup, hM, hE'e, eRung, splitWord_eq_nil, Nat.add_comm 1 B] using
      pieceCell_cup_mem (k := k) (n := n) (L ++ [A + 1]) 1 B R (by omega)
  have mCDP : whisk k lad₁ [] CDP ∈
      foamCells k n o (lad₁ ++ (E' ++ ladder L 0 (A + 1) 0)) (lad₁ ++ lad₀ ++ E) := by
    refine whisk_mem _ _ (crossDownPass_mem hB (by omega)) rfl ?_ ?_
    · simp [hE']
    · simp [hlad₀, hE]
  have mW : whisk k (lad₁ ++ E') [] W ∈
      foamCells k n o (lad₁ ++ E') (lad₁ ++ (E' ++ ladder L 0 (A + 1) 0)) := by
    refine whisk_mem _ _ (thickSplit_mem (by omega) (by omega)) ?_ ?_ (by simp)
    · simp [ladderLabels, ho, eraseZeros]
    · simp [hW₀]
  have mTE : whisk k [] E' T ∈ foamCells k n o (M ++ E') (lad₁ ++ E') :=
    whisk_mem _ _ mT hactE' (by simp) (by simp)
  -- the cup, the crossings and the ladders
  have hbot := thickSplit_bottom_cup (k := k) (n := n) (L := L) (R := R) (A + 1) (B := B) hB
  have b : FoamEq k n o [] (lad₁ ++ E') (thickSplit k (L ++ [A + 1]) 0 R (B + 1) 0)
      (cup * whisk k [] E' T) := by
    simpa [ladderLabels, ho, hladb, eraseZeros] using hbot
  have s₁ := b.mul_right (mul_mem_cells mW mCDP)
  have c : FoamEq k n o E' (lad₀ ++ E) (whisk k E' [] W * CDP) (D * whisk k [] E T₀) := by
    have h := thickSplit_mul_crossDownPass (k := k) (n := n) (L := L) (R := R) (r := A) (q := 0)
      (c := B) hB (by omega)
    simpa [ho, hW₀, hE', hlad₀, hE, hW, hCDP, hD, hT₀] using h
  have s₂ := FoamEq.mul_left (mul_mem_cells mcup mTE)
    (c.whisk lad₁ [] (o := o) rfl (X := lad₁ ++ E') (Y := lad₁ ++ lad₀ ++ E) (by simp) (by simp))
  have mTT : whisk k lad₁ E T₀ ∈ foamCells k n o (lad₁ ++ (S₁ ++ E)) (lad₁ ++ lad₀ ++ E) :=
    whisk_mem _ _ mT₀ hactE (by simp) (by simp)
  have s₃ := FoamEq.mul_left mcup ((FoamEq.exchange mD hactE' mT).mul_right mTT)
  -- the dots
  have hdot : dotFoam k L (A + 1) B R ∈ foamCells k n o E E := dotFoam_mem L (A + 1) B R
  have mι := twoSplits_mem (k := k) (n := n) (L := L) (q := 1) (A := A + 1) (B := B) (R := R)
    (by omega) (by omega)
  have eo' : ladderLabels L 0 (A + 1) 1 (B :: R) =
      some (eraseZeros (L ++ [A + 1 + 1, B] ++ R)) := by
    simp [ladderLabels, eraseZeros]
  rw [eo'] at mι
  have hex := FoamEq.exchange (pow_mem_cells hdot l) hactE mι
  have mMD : cup * whisk k M [] D ∈ foamCells k n o [] (twoRungsWeb L 1 (A + 1) B ++ E) := by
    refine mul_mem_cells mcup (whisk_mem _ _ mD rfl (by simp) ?_)
    simp [twoRungsWeb, hM, hS₁e]
  have s₄ := FoamEq.mul_left mMD hex
  have mpow : whisk k (lad₁ ++ lad₀) [] (dotFoam k L (A + 1) B R ^ l) ∈
      foamCells k n o (lad₁ ++ lad₀ ++ E) (twoLadders L 1 (A + 1) B ++ E) :=
    whisk_mem _ _ (pow_mem_cells hdot l) rfl (by simp) (by simp [twoLadders, hlad₁, hlad₀])
  have s := (s₁.trans (by simpa [map_mul, whisk_whisk, mul_assoc] using s₂)).trans
    (by simpa [map_mul, whisk_whisk, mul_assoc] using s₃)
  have r₁ : twoSplits k L 0 (A + 1) (B + 1) R =
      thickSplit k (L ++ [A + 1]) 0 R (B + 1) 0 * whisk k (lad₁ ++ E') [] W := by
    simp [twoSplits, hW, hladb, hW₀, whisk_nil]
  have r₂ : whisk k [] E (twoSplits k L 1 (A + 1) B R) =
      whisk k [] (S₁ ++ E) T * whisk k lad₁ E T₀ := by
    simp [twoSplits, hT, hT₀, hlad₁, hS₁e, whisk_whisk]
  have r₃ : FoamEq k n o [] (M ++ (S₁ ++ E)) (cupFEFoam k L (A + 1) B R)
      (cup * whisk k M [] D) := by
    have hz := (squareToI_zero (k := k) (n := n) (L := L) (R := B :: R) (a := A + 1) hA).whisk
      (o := o) M E' (by simpa using hactE') (X := M ++ E') (Y := M ++ (S₁ ++ E))
      (by simp) (by simp [hS₁, hE, hE'e, eRung])
    simpa [cupFEFoam, hcup, hD, thickDown_zero, placed, hM, hE'e, eRung, splitWord_eq_nil,
      whisk_whisk, whisk_nil] using (FoamEq.mul_left mcup hz).symm
  have mF : whisk k [] E (twoSplits k L 1 (A + 1) B R) ∈ foamCells k n o
      (twoRungsWeb L 1 (A + 1) B ++ E) (twoLadders L 1 (A + 1) B ++ E) :=
    whisk_mem _ _ mι hactE (by simp) (by simp)
  have mFR : whisk k (twoRungsWeb L 1 (A + 1) B) [] (dotFoam k L (A + 1) B R ^ l) ∈
      foamCells k n o (twoRungsWeb L 1 (A + 1) B ++ E) (twoRungsWeb L 1 (A + 1) B ++ E) :=
    whisk_mem _ _ (pow_mem_cells hdot l) rfl (by simp) (by simp)
  have s₅ := (r₃.symm).mul_right (p := whisk k (twoRungsWeb L 1 (A + 1) B) []
      (dotFoam k L (A + 1) B R ^ l) * whisk k [] E (twoSplits k L 1 (A + 1) B R))
    (z := twoLadders L 1 (A + 1) B ++ E)
    (by simpa [twoRungsWeb, hM, hS₁e] using mul_mem_cells mFR mF)
  have s' := s.mul_right mpow
  rw [r₁]
  simp only [bentCup, twoRungsWeb_one, map_pow, mul_assoc, r₂, twoLadders, ← hlad₁, ← hlad₀]
    at s' s₄ s₅ ⊢
  exact s'.trans (s₄.trans s₅)

end FoamCat
