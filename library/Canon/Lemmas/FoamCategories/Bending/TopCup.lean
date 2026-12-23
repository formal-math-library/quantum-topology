/-
The cup into the square E F in thin ladders.
-/
import Canon.Lemmas.FoamCategories.Bending.ZipLift

/-!
# The cup into `E F` in thin ladders

Split into ladders, the cup into `E F` is the top rung of the left colour brought up through the
ladder of the right colour.

* `FoamCat.twoSplits_mul_crossUpBack`: the equation of foams.
* `FoamCat.exists_drawn_topCup`: the cup draws a word to the left.
-/

universe u

open CategoryTheory PresentedBicategory KacMoody KLRAlgebra FoamCat.Strands

noncomputable section

namespace FoamCat

variable {k : Type u} [CommRing k] [IsDomain k] {n : ℕ} {L R : List ℕ}

omit [IsDomain k] in
/-- A thick rung on empty uprights starts with the cup of its topmost rung. -/
theorem thickSplit_top_cup : ∀ {A : ℕ}, A + 1 ≤ n →
    FoamEq k n (some (eraseZeros (L ++ [A + 1] ++ R))) [] (eRung L A 0 1 ++ ladder L 0 A 1)
      (thickSplit k L 0 R (A + 1) 0)
      (pieceCell k L (.cup A 1) R * whisk k (eRung L A 0 1) [] (thickSplit k L 0 R A 1))
  | 0, _ => .of_eq (by
      rw [pieceCell_eq_one L R (by simp [FoamPiece.labels])]
      simp [thickSplit])
  | A + 1, hA => by
    have hS := thickSplit_mem (k := k) (n := n) (L := L) (A := 0) (R := R) (r := A + 1) (f := 1)
      (by omega) (by omega)
    have e := ((rungs_erased (k := k) (n := n) L (A + 1) R hA).1).mul_right
      (p := whisk k (eRung L (A + 1) 0 1) [] (thickSplit k L 0 R (A + 1) 1))
      (z := eRung L (A + 1) 0 1 ++ ladder L 0 (A + 1) 1)
      (whisk_mem _ _ hS (by simp [ladderLabels, eraseZeros])
        (by simp [eRung, mergeWord_eq_nil, splitWord, eraseZeros]) (by simp))
    simpa [thickSplit] using e

/-- **The cup into `E F` split into ladders.** -/
theorem twoSplits_mul_crossUpBack {A B : ℕ} (hA : A + 1 ≤ n) (hB : B + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A + 1, B + 1] ++ R))) []
      (eRung L A (B + 1) 1 ++ twoLadders L 1 A (B + 1))
      (twoSplits k L 0 (A + 1) (B + 1) R *
        whisk k [] (ladder L 0 A 1) (crossUpBack k L A R (B + 1) 0))
      (cupEFFoam k L A (B + 1) R *
        whisk k (eRung L A (B + 1) 1) [] (twoSplits k L 1 A (B + 1) R)) := by
  obtain ⟨b, hb⟩ : ∃ b, b = B + 1 := ⟨_, rfl⟩
  rw [← hb]
  set o := some (eraseZeros (L ++ [A + 1, b] ++ R)) with ho
  set o₁ := some (eraseZeros (L ++ [A, 1, b] ++ R)) with ho₁
  set Mp := mergeWord L A 1 with hMp
  set E₀ := eRung L A 0 1 with hE₀
  set E := eRung L A b 1 with hE
  set M := eRung (L ++ [A]) 1 0 b with hM
  set S₁ := splitWord L A 1 with hS₁
  set lad := ladder (L ++ [A + 1]) 0 b 0 with hlad
  set lad₀ := ladder L 0 A 1 with hlad₀
  set lad₁ := ladder (L ++ [A]) 1 b 0 with hlad₁
  set T' := thickSplit k (L ++ [A + 1]) 0 R b 0 with hT'
  set T₀ := thickSplit k L 0 (b :: R) A 1 with hT₀
  set T₁ := thickSplit k (L ++ [A]) 1 R b 0 with hT₁
  set C := crossUpBack k L A R b 0 with hC
  set cup := pieceCell k L (.cup A 1) (b :: R) with hcup
  set zip := pieceCell k (L ++ [A]) (.zip 1 b) R with hzip
  have eE₀ : E₀ = Mp := by simp [hE₀, hMp, eRung, splitWord_eq_nil]
  have hS₁e : eRung L 0 1 A = S₁ := eRung_empty L 1 A
  have hW₀ : eRung L 0 0 (A + 1) = [] := by simp [eRung_empty, splitWord_eq_nil]
  have hact : wordAct (webAct n) S₁ o = o₁ := wordAct_cut_split A b
  have hE₀S₁ : wordAct (webAct n) (E₀ ++ S₁) o = o := by
    rw [wordAct_append, hact, hE₀, ho₁]
    have := wordAct_eRung (n := n) L A 0 1 (b :: R) hA
    simpa [ho, eraseZeros] using this
  have mT' : T' ∈ foamCells k n o [] lad := by
    simpa [ladderLabels, ho, hT', hlad, eRung_empty, splitWord_eq_nil, eraseZeros] using
      thickSplit_mem (k := k) (n := n) (L := L ++ [A + 1]) (A := 0) (R := R) (r := b) (f := 0)
        (by omega) (by omega)
  have mT₀ : T₀ ∈ foamCells k n o S₁ lad₀ := by
    simpa [ladderLabels, ho, hT₀, hlad₀, hS₁e, eraseZeros] using
      thickSplit_mem (k := k) (n := n) (L := L) (A := 0) (R := b :: R) (r := A) (f := 1)
        (by omega) (by omega)
  have mC : C ∈ foamCells k n o₁ (lad ++ E₀) (E ++ lad₁) :=
    crossUpBack_mem (r := b) (f := 0) hA (by omega) (by omega)
  have mcup : cup ∈ foamCells k n o [] (E₀ ++ S₁) := by
    simpa [ho, hcup, eE₀, hMp, hS₁, eraseZeros] using
      pieceCell_cup_mem (k := k) (n := n) L A 1 (b :: R) hA
  have mCC : whisk k [] lad₀ C ∈ foamCells k n o (lad ++ E₀ ++ lad₀) (E ++ lad₁ ++ lad₀) := by
    refine whisk_mem _ _ mC ?_ (by simp) (by simp)
    have h := wordAct_ladder (n := n) (L := L) (A := 0) (R := b :: R) (r := A) (f := 1) (by omega)
    simpa [ladderLabels, ho, ho₁, hlad₀, eraseZeros] using h
  have mTT : whisk k (lad ++ E₀) [] T₀ ∈
      foamCells k n o (lad ++ E₀ ++ S₁) (lad ++ E₀ ++ lad₀) :=
    whisk_mem _ _ mT₀ rfl (by simp) (by simp)
  -- the top rung, and the ladders apart
  have b₁ := ((thickSplit_top_cup (k := k) (n := n) (L := L) (R := b :: R) hA).whisk (o := o)
    lad [] (by simp [ho]) (X := lad) (Y := lad ++ E₀ ++ lad₀) (by simp) (by simp [hE₀, hlad₀]))
  have s₁ := (FoamEq.mul_left mT' b₁).mul_right mCC
  have s₂ := (FoamEq.exchange mcup rfl mT').mul_right (p := whisk k (lad ++ E₀) [] T₀ *
    whisk k [] lad₀ C) (z := E ++ lad₁ ++ lad₀) (by simpa using mul_mem_cells mTT mCC)
  have s₃ := FoamEq.mul_left mcup (FoamEq.mul_left
    (whisk_mem [] (E₀ ++ S₁) mT' hE₀S₁ (X := E₀ ++ S₁) (Y := lad ++ E₀ ++ S₁) (by simp)
      (by simp))
    (FoamEq.exchange mT₀ hact mC).symm)
  -- the zip
  have c := thickSplit_mul_crossUpBack (k := k) (n := n) (L := L) (R := R) (p := A) B hA hB
  rw [← hb] at c
  have mE : whisk k (E ++ lad₁) [] T₀ ∈
      foamCells k n o (E ++ lad₁ ++ S₁) (E ++ lad₁ ++ lad₀) :=
    whisk_mem _ _ mT₀ rfl (by simp) (by simp)
  have s₄ := FoamEq.mul_left mcup ((c.whisk (o := o) [] S₁ (hact.trans ho₁) (X := E₀ ++ S₁)
    (Y := E ++ lad₁ ++ S₁) (by simp [hE₀]) (by simp [hE, hlad₁])).mul_right mE)
  have r₁ : twoSplits k L 0 (A + 1) b R =
      T' * whisk k lad [] (thickSplit k L 0 (b :: R) (A + 1) 0) := by
    simp [twoSplits, hT', hlad, hW₀, whisk_nil]
  have r₂ : whisk k E [] (twoSplits k L 1 A b R) =
      whisk k E S₁ T₁ * whisk k (E ++ lad₁) [] T₀ := by
    simp [twoSplits, hT₁, hT₀, hlad₁, hS₁e, whisk_whisk]
  have r₃ : cupEFFoam k L A b R = cup * whisk k Mp S₁ zip := by
    simp [cupEFFoam, hcup, hzip, hMp, hS₁, placed, whisk_nil]
  rw [r₁, r₂, r₃]
  simp only [map_mul, whisk_whisk, whisk_nil, List.nil_append, List.append_nil, mul_assoc,
    ← hT', ← hT₁, ← hT₀, ← hC, ← hE₀, ← hE, ← hMp, ← hzip] at s₁ s₂ s₃ s₄ ⊢
  have key := s₁.trans (s₂.trans (s₃.trans s₄))
  simpa [twoLadders, hlad₁, hlad₀] using key

/-- **The cup into `E F` draws the word that brings the rung of `E` to the top.** -/
theorem exists_drawn_topCup {A B : ℕ} (hA : A + 1 ≤ n) (hB : B + 2 ≤ n)
    {Q : Fin 2 → Fin 2 → MvPolynomial (Fin 2) k} {ν : Multiset (Fin 2)} [Fintype (WordOf ν)]
    {hR : ThinRelationsHold k n L R Q} {y z : WordOf ν}
    (hy : y.1 = List.replicate (B + 1) 1 ++ List.replicate (A + 1) 0)
    (hz : z.1 = 0 :: (List.replicate (B + 1) 1 ++ List.replicate A 0)) :
    ∃ X, IsDrawnAs (((0 : ℕ) : ℤ), ((A + 1 : ℕ) : ℤ), ((B + 1 : ℕ) : ℤ)) hR y z
        (tauWord Q (leftWord 0 (B + 1))) X ∧
      FoamEq k n (some (eraseZeros (L ++ [A + 1, B + 1] ++ R))) []
        (eRung L A (B + 1) 1 ++ twoLadders L 1 A (B + 1))
        (twoSplits k L 0 (A + 1) (B + 1) R * X)
        (cupEFFoam k L A (B + 1) R *
          whisk k (eRung L A (B + 1) 1) [] (twoSplits k L 1 A (B + 1) R)) := by
  refine ⟨_, ?_, twoSplits_mul_crossUpBack hA hB⟩
  let a : ℤ × ℤ × ℤ := (((0 : ℕ) : ℤ), ((A + 1 : ℕ) : ℤ), ((B + 1 : ℕ) : ℤ))
  have hU := isUprights_zero (k := k) (n := n) (L := L) (R := R) (B + 1)
  have hs : a + wordShift (List.replicate A 0) =
      ((A : ℤ), ((1 : ℕ) : ℤ), ((B + 1 + 0 : ℕ) : ℤ)) := by
    have h := hU.shift_replicate A 0 1
    simpa [a, Nat.add_comm 1 A] using h
  have hfit : WordFits n (List.replicate A (0 : Fin 2)) a := by
    simpa [a, Nat.add_comm 1 A] using
      hU.wordFits_replicate (r := A) (A := 0) (f := 1) (by omega) (by omega)
  have d := draws_crossUpBack (hR := hR) (p := A) (v := List.replicate A 0) (a := a) hfit
    (r := B + 1) (f := 0) (u := []) (y := y) (z := z)
    (by simp [hy, List.replicate_succ]) (by simp [hz]) hs hA hB (by omega)
  have hlow : thinWord n L (List.replicate A (0 : Fin 2)) a = ladder L 0 A 1 := by
    simpa [a, Nat.add_comm 1 A] using
      hU.thinWord_replicate (r := A) (A := 0) (f := 1) (by omega) (by omega)
  rw [hlow] at d
  simpa [a] using d

end FoamCat
