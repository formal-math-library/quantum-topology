/-
The term of the braid relation through `E_{i+1} E_{i+1} E_i`.
-/
import Canon.Lemmas.FoamCategories.FoamKLR.Braid.DownHalves

/-!
# The term of the braid relation through `E_{i+1} E_{i+1} E_i`

On `E_{i+1} E_i E_{i+1}`, cross the lower pair, cross the two rungs of colour `i + 1`, cross
back. In the web of the relation on three uprights this is the term `tripleSecondB` of `R3KLR2`.

* `FoamCat.braidSecondDown`: the composite of the three crossings.
* `FoamCat.braidSecondDown_eq`: it is `tripleSecondB` moved along `toNormalDown`.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The composite of three crossings on `E_{i+1} E_i E_{i+1}` through `E_{i+1} E_{i+1} E_i`. -/
noncomputable def braidSecondDown (k : Type u) [CommRing k] (L : List ℕ) (A f c : ℕ)
    (R : List ℕ) : FoamCell k :=
  whisk k (eRung (L ++ [A + 1]) (f + 1) c 1) [] (crossUpFoam k L A f (1 + c) R) *
    whisk k [] (eRung L A f 1) (eeCrossing k (L ++ [A + 1]) f c R) *
    whisk k (eRung (L ++ [A + 1]) (f + 1) c 1) [] (crossDownFoam k L A f (1 + c) R)

variable {L : List ℕ} {A f c : ℕ} {R : List ℕ}

/-- The labels above the lowest rung. -/
theorem wordAct_secondDownRung (hA : A + 1 ≤ n) :
    wordAct (webAct n) (eRung L A f 1) (some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))) =
      some (eraseZeros (L ++ [A + 1] ++ [f, c + 2] ++ R)) := by
  simpa using eRung_act (n := n) L A f ((c + 2) :: R) hA

/-- The webs of the three steps. -/
theorem secondDown_steps_mem (hA : A + 1 ≤ n) (hf : f + 2 ≤ n) :
    (whisk k (eRung (L ++ [A + 1]) (f + 1) c 1) [] (crossUpFoam k L A f (1 + c) R) ∈
        foamCells k n (some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
          (braidWebDown L A (f + 1) c) (eeWeb (L ++ [A + 1]) f c ++ eRung L A f 1)) ∧
      (whisk k [] (eRung L A f 1) (eeCrossing k (L ++ [A + 1]) f c R) ∈
        foamCells k n (some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
          (eeWeb (L ++ [A + 1]) f c ++ eRung L A f 1)
          (eeWeb (L ++ [A + 1]) f c ++ eRung L A f 1)) ∧
      whisk k (eRung (L ++ [A + 1]) (f + 1) c 1) [] (crossDownFoam k L A f (1 + c) R) ∈
        foamCells k n (some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
          (eeWeb (L ++ [A + 1]) f c ++ eRung L A f 1) (braidWebDown L A (f + 1) c) := by
  refine ⟨?_, ?_, ?_⟩
  · exact whisk_mem _ _ (crossUpFoam_mem _ _ _ _ _ hA hf)
      (by simp [show 1 + c + 1 = c + 2 by omega])
      (by simp [braidWebDown, downWeb, upWeb]) (by simp [downWeb, eeWeb])
  · exact whisk_mem _ _ (eeCrossing_mem hf) (wordAct_secondDownRung hA) rfl rfl
  · exact whisk_mem _ _ (crossDownFoam_mem _ _ _ _ _ hA hf)
      (by simp [show 1 + c + 1 = c + 2 by omega])
      (by simp [downWeb, eeWeb]) (by simp [braidWebDown, downWeb, upWeb])

/-- The labels below the squares of the normal web. -/
theorem wordAct_normalSquare :
    wordAct (webAct n) (splitWord (L ++ [A, f + 1]) 2 c)
        (some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))) =
      some (eraseZeros (L ++ [A] ++ [f + 1, 2] ++ c :: R)) := by
  rw [wordAct_splitWord' (L ++ [A, f + 1]) 2 c R (by simp [add_comm 2 c])]
  simp

/-- The lower crossing followed by the foam to the digon. -/
theorem crossUp_mul_eeToDigonDown (hA : A + 1 ≤ n) (hf : f + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))) (braidWebDown L A (f + 1) c)
      (digonWeb (L ++ [A + 1]) f c ++ eRung L A f 1)
      (whisk k (eRung (L ++ [A + 1]) (f + 1) c 1) [] (crossUpFoam k L A f (1 + c) R) *
        whisk k [] (eRung L A f 1) (eeToDigon k (L ++ [A + 1]) f c R))
      (toNormalDown k L A (f + 1) c R *
        whisk k (mergeWord L A 1) (splitWord (L ++ [A, f + 1]) 2 c)
          (whisk k (mergeWord (L ++ [A] ++ [1]) (f + 1) 1)
              (splitWord (L ++ [A] ++ [f + 1]) 1 1)
              (squareToN k (L ++ [A]) 1 1 f (1 :: c :: R)) *
            tripleMiddle k (L ++ [A]) f (c :: R)) *
        digonSlide k n L A f c R) := by
  have e₁ := (crossUpFoam_slide (k := k) (n := n) (L := L) (c := 1 + c) (R := R) hA hf).whisk
    (eRung (L ++ [A + 1]) (f + 1) c 1) [] (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
    (by simp [show 1 + c + 1 = c + 2 by omega]) rfl rfl
  have e₂ := (eeToDigon_rungLift (k := k) (n := n) (L := L ++ [A + 1]) (c := c) (R := R) hf).whisk
    [] (eRung L A f 1) (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
    (wordAct_secondDownRung hA) rfl rfl
  have mU := (secondDown_steps_mem (k := k) (L := L) (c := c) (R := R) hA hf).1
  have mE := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))) [] (eRung L A f 1)
    (eeToDigon_mem (k := k) (L := L ++ [A + 1]) (f := c) (R := R) hf)
    (wordAct_secondDownRung hA) rfl rfl
  have h₃ := downLift_normal (k := k) (L := L) (c := c) (R := R) hA hf
  have h₄ := squareToN_downConj (k := k) (L := L) (c := c) (R := R) hA hf
  have h₅ := toNormalDown_conj (k := k) (L := L) (c := c) (R := R) hA hf
  have mq := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
    (mergeWord (L ++ [A + 1]) (f + 1) 1 ++ splitWord (L ++ [A + 1, f + 1]) 1 c ++
      mergeWord L A 1) (splitWord (L ++ [A, f + 1]) 1 (1 + c))
    (squareToN_mem (k := k) (n := n) (L ++ [A]) 1 1 f ((c + 1) :: R) (by omega))
    (wordAct_conjBase.trans (by simp [add_comm 1 f])) rfl rfl
  have mM := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))) (mergeWord L A 1)
    (splitWord (L ++ [A, f + 1]) 2 c)
    (tripleMiddle_mem (k := k) (n := n) (L := L ++ [A]) (R := c :: R) hf).1 wordAct_normalSquare
    rfl rfl
  have mZ := (digonSlide_mem (k := k) (L := L) (c := c) (R := R) hA hf).1
  have mS := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
    (mergeWord L A 1 ++ mergeWord (L ++ [A, 1]) (f + 1) 1) (splitLeft (L ++ [A, f + 1]) 1 1 c)
    (squareToN_mem (k := k) (n := n) (L ++ [A]) 1 1 f (1 :: c :: R) (by omega))
    (by
      have := wordAct_splitLeft (n := n) (L ++ [A, f + 1]) 1 1 c R
      simpa [show 1 + 1 + c = c + 2 by omega, add_comm 1 f] using this) rfl rfl
  simp only [downLift, rungLift, squareExchange, braidWebDown, normalWebDown, downWeb, upWeb,
    eeWeb, digonWeb, eRung, squareI, squareN, splitLeft, placed, map_mul, whisk_whisk,
    Nat.reduceAdd, List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
    add_comm 1 c, add_comm 1 f, mul_assoc]
    at e₁ e₂ mU mE h₃ h₄ h₅ mq mM mZ mS ⊢
  have s₁ := (FoamEq.mul_left mU e₂).trans (e₁.mul_right (e₂.mem_cells mE))
  have s₂ := FoamEq.mul_left mq h₃
  have s₃ := h₄.mul_right (mul_mem_cells mM mZ)
  have s₄ := h₅.symm.mul_right (mul_mem_cells mS (mul_mem_cells mM mZ))
  simp only [mul_assoc] at s₁ s₂ s₃ s₄
  exact s₁.trans (s₂.trans (s₃.trans s₄))

/-- The foam from the digon followed by the crossing back. -/
theorem eeFromDigon_mul_crossDown (hA : A + 1 ≤ n) (hf : f + 2 ≤ n) (hc : c + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
      (digonWeb (L ++ [A + 1]) f c ++ eRung L A f 1) (braidWebDown L A (f + 1) c)
      (whisk k [] (eRung L A f 1) (eeFromDigon k (L ++ [A + 1]) f c R) *
        whisk k (eRung (L ++ [A + 1]) (f + 1) c 1) [] (crossDownFoam k L A f (1 + c) R))
      (digonSlideBack k n L A f c R *
        whisk k (mergeWord L A 1) (splitWord (L ++ [A, f + 1]) 2 c)
          (tripleMiddleBack k (L ++ [A]) f (c :: R) *
            whisk k (mergeWord (L ++ [A] ++ [1]) (f + 1) 1)
              (splitWord (L ++ [A] ++ [f + 1]) 1 1)
              (squareToI k (L ++ [A]) 1 1 f (1 :: c :: R))) *
        fromNormalDown k L A (f + 1) c R) := by
  have e₁ := (crossDownFoam_slide (k := k) (n := n) (L := L) (c := 1 + c) (R := R) hA hf).whisk
    (eRung (L ++ [A + 1]) (f + 1) c 1) [] (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
    (by simp [show 1 + c + 1 = c + 2 by omega]) rfl rfl
  have e₂ := (eeFromDigon_rungLower (k := k) (n := n) (L := L ++ [A + 1]) (c := c) (R := R)
    hf).whisk [] (eRung L A f 1) (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
    (wordAct_secondDownRung hA) rfl rfl
  have mD := (secondDown_steps_mem (k := k) (L := L) (c := c) (R := R) hA hf).2.2
  have mE := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))) [] (eRung L A f 1)
    (eeFromDigon_mem (k := k) (L := L ++ [A + 1]) (f := c) (R := R) hf)
    (wordAct_secondDownRung hA) rfl rfl
  have h₃ := downLiftBack_normal (k := k) (L := L) (R := R) hA hf hc
  have hI := wordAct_squareILocal (n := n) (A := A) hf
  have hN := wordAct_squareNLocal (n := n) (A := A) hf
  obtain ⟨mI, mI'⟩ := downConj_mem (k := k) (L := L) (c := c) (R := R) hA hf hI
  obtain ⟨mN, mN'⟩ := downConj_mem (k := k) (L := L) (c := c) (R := R) hA hf hN
  have iI := (downConj_mul_back (k := k) (L := L) (c := c) (R := R) hA hf hc hI).1
  have iN := (downConj_mul_back (k := k) (L := L) (c := c) (R := R) hA hf hc hN).2
  have h₄ := squareToI_downConj (k := k) (L := L) (c := c) (R := R) hA hf
  have h₅ := fromNormalDown_conj (k := k) (L := L) (c := c) (R := R) hA hf hc
  have mq := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
    (mergeWord (L ++ [A + 1]) (f + 1) 1 ++ splitWord (L ++ [A + 1, f + 1]) 1 c ++
      mergeWord L A 1) (splitWord (L ++ [A, f + 1]) 1 (1 + c))
    (squareToI_mem (k := k) (n := n) (L ++ [A]) 1 1 f ((c + 1) :: R) (by omega))
    (wordAct_conjBase.trans (by simp [add_comm 1 f])) rfl rfl
  have mS := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
    (mergeWord L A 1 ++ mergeWord (L ++ [A, 1]) (f + 1) 1) (splitLeft (L ++ [A, f + 1]) 1 1 c)
    (squareToI_mem (k := k) (n := n) (L ++ [A]) 1 1 f (1 :: c :: R) (by omega))
    (by
      have := wordAct_splitLeft (n := n) (L ++ [A, f + 1]) 1 1 c R
      simpa [show 1 + 1 + c = c + 2 by omega, add_comm 1 f] using this) rfl rfl
  have mM := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))) (mergeWord L A 1)
    (splitWord (L ++ [A, f + 1]) 2 c)
    (tripleMiddle_mem (k := k) (n := n) (L := L ++ [A]) (R := c :: R) hf).2 wordAct_normalSquare
    rfl rfl
  have mZ := (digonSlide_mem (k := k) (L := L) (c := c) (R := R) hA hf).2
  simp only [downLiftBack, rungLower, squareExchangeBack, braidWebDown, normalWebDown, downWeb,
    upWeb, eeWeb, digonWeb, eRung, squareI, squareN, splitLeft, placed, map_mul, whisk_whisk,
    Nat.reduceAdd, List.map_append, map_shift_mergeWord, map_shift_splitWord, List.append_assoc,
    List.cons_append, List.nil_append, List.append_nil, add_comm 1 c, add_comm 1 f, mul_assoc]
    at e₁ e₂ mD mE h₃ mI mI' mN mN' iI iN h₄ h₅ mq mS mM mZ ⊢
  have t := FoamEq.turn_square mN' mS mq mI' iN iI h₄
  have s₁ := (e₂.mul_right mD).trans (FoamEq.mul_left (e₂.mem_cells mE) e₁)
  have s₂ := h₃.mul_right mq
  have s₃ := FoamEq.mul_left (mul_mem_cells mZ mM) t.symm
  have s₄ := FoamEq.mul_left (mul_mem_cells mZ (mul_mem_cells mM mS)) h₅.symm
  simp only [mul_assoc] at s₁ s₂ s₃ s₄
  exact s₁.trans (s₂.trans (s₃.trans s₄))

/-- The composite of the three crossings is the second term of `R3KLR2` in the normal web. -/
theorem braidSecondDown_eq (hA : A + 1 ≤ n) (hf : f + 2 ≤ n) (hc : c + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))) (braidWebDown L A (f + 1) c)
      (braidWebDown L A (f + 1) c) (braidSecondDown k L A f c R)
      (toNormalDown k L A (f + 1) c R *
        whisk k (mergeWord L A 1) (splitWord (L ++ [A, f + 1]) 2 c)
          (tripleSecondB k (L ++ [A]) (f + 1) (c :: R)) *
        fromNormalDown k L A (f + 1) c R) := by
  have hU := crossUp_mul_eeToDigonDown (k := k) (L := L) (c := c) (R := R) hA hf
  have hL := eeFromDigon_mul_crossDown (k := k) (L := L) (R := R) hA hf hc
  have hcap := digonSlide_capCup (k := k) (L := L) (c := c) (R := R) hA hf
  have hinv := (digonSlide_mul_back (k := k) (L := L) (c := c) (R := R) hA hf).1
  obtain ⟨mN, mN'⟩ := toNormalDown_mem (k := k) (n := n) (L := L) (e := f + 1) (c := c) (R := R) hA
    (by omega)
  obtain ⟨h₁, -, h₃⟩ := secondDown_steps_mem (k := k) (L := L) (c := c) (R := R) hA hf
  have mT := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))) [] (eRung L A f 1)
    (eeToDigon_mem (k := k) (L := L ++ [A + 1]) (f := c) (R := R) hf)
    (wordAct_secondDownRung hA) rfl rfl
  have mF := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))) [] (eRung L A f 1)
    (eeFromDigon_mem (k := k) (L := L ++ [A + 1]) (f := c) (R := R) hf)
    (wordAct_secondDownRung hA) rfl rfl
  have mC := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))) [] (eRung L A f 1)
    (digonCapCup_mem (k := k) (L := L ++ [A + 1]) (f := c) (R := R) hf)
    (wordAct_secondDownRung hA) rfl rfl
  have hS := whisk_mem (mergeWord (L ++ [A] ++ [1]) (f + 1) 1) (splitWord (L ++ [A] ++ [f + 1]) 1 1)
    (squareToN_mem (k := k) (n := n) (L ++ [A]) 1 1 f (1 :: c :: R) (by omega))
    (o := some (eraseZeros (L ++ [A] ++ [f + 1, 2] ++ c :: R)))
    (by
      rw [wordAct_splitWord' (L ++ [A] ++ [f + 1]) 1 1 (c :: R) (by simp)]
      simp [add_comm 1 f]) rfl rfl
  have hS' := whisk_mem (mergeWord (L ++ [A] ++ [1]) (f + 1) 1)
    (splitWord (L ++ [A] ++ [f + 1]) 1 1)
    (squareToI_mem (k := k) (n := n) (L ++ [A]) 1 1 f (1 :: c :: R) (by omega))
    (o := some (eraseZeros (L ++ [A] ++ [f + 1, 2] ++ c :: R)))
    (by
      rw [wordAct_splitWord' (L ++ [A] ++ [f + 1]) 1 1 (c :: R) (by simp)]
      simp [add_comm 1 f]) rfl rfl
  obtain ⟨hM, hM'⟩ := tripleMiddle_mem (k := k) (n := n) (L := L ++ [A]) (R := c :: R) hf
  simp only [squareI, squareN, List.append_assoc, List.cons_append, List.nil_append,
    add_comm 1 f] at hS hS' hM hM'
  have hTop := mul_mem_cells hS hM
  have hBot := mul_mem_cells hM' hS'
  have mTop := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))) (mergeWord L A 1)
    (splitWord (L ++ [A, f + 1]) 2 c) hTop (wordAct_normalSquare.trans (by simp)) rfl rfl
  have mBot := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))) (mergeWord L A 1)
    (splitWord (L ++ [A, f + 1]) 2 c) hBot (wordAct_normalSquare.trans (by simp)) rfl rfl
  obtain ⟨mZ, mZ'⟩ := digonSlide_mem (k := k) (L := L) (c := c) (R := R) hA hf
  have mcc := whisk_mem (o := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
    (mergeWord L A 1 ++ mergeWord (L ++ [A, 1]) f 2)
    (splitWord (L ++ [A]) 1 f ++ splitWord (L ++ [A, f + 1]) 2 c)
    (mul_mem_cells (pieceCell_cap_mem (k := k) (n := n) (L ++ [A, 1, f]) 1 1 (c :: R) (by omega))
      (pieceCell_cup_mem (k := k) (n := n) (L ++ [A, 1, f]) 1 1 (c :: R) (by omega)))
    (by
      rw [wordAct_append, wordAct_normalSquare,
        wordAct_splitWord' (L ++ [A]) 1 f (2 :: c :: R) (by simp [add_comm 1 f])]
      simp) rfl rfl
  simp only [braidSecondDown, tripleSecondB, tripleMiddle, tripleMiddleBack, eeCrossing,
    braidWebDown, normalWebDown, downWeb, eeWeb, digonWeb, eRung, placed, map_mul, whisk_whisk,
    List.append_assoc, List.cons_append, List.nil_append, List.append_nil, add_comm 1 c,
    mul_assoc]
    at hU hL hcap hinv mN mN' h₁ h₃ mT mF mC mTop mBot mZ mZ' mcc ⊢
  have s₁ := hU.mul_right (mul_mem_cells mC (mul_mem_cells mF h₃))
  have s₂ := FoamEq.mul_left (mul_mem_cells mN (mul_mem_cells mTop (mul_mem_cells mZ mC))) hL
  have s₃ := (FoamEq.mul_left (mul_mem_cells mN mTop) hcap).mul_right
    (mul_mem_cells mZ' (mul_mem_cells mBot mN'))
  have s₄ := (FoamEq.mul_left (mul_mem_cells mN (mul_mem_cells mTop mcc)) hinv).mul_right
    (mul_mem_cells mBot mN')
  simp only [mul_assoc, one_mul] at s₁ s₂ s₃ s₄
  exact s₁.trans (s₂.trans (s₃.trans s₄))

end FoamCat
