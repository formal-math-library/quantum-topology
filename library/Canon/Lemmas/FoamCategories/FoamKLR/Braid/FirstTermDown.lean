/-
The term of the braid relation through `E_i E_{i+1} E_{i+1}`.
-/
import Canon.Lemmas.FoamCategories.FoamKLR.Braid.CrossingFoams
import Canon.Lemmas.FoamCategories.FoamKLR.Braid.NormalFormDown

/-!
# The term of the braid relation through `E_i E_{i+1} E_{i+1}`

On `E_{i+1} E_i E_{i+1}`, cross the upper pair, cross the two rungs of colour `i + 1`, cross
back. In the web of the relation on three uprights this is the term `tripleFirstB` of `R3KLR2`.

* `FoamCat.braidFirstDown`: the composite of the three crossings.
* `FoamCat.braidFirstDown_eq`: it is `tripleFirstB` moved along `toNormalDown`.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The composite of three crossings on `E_{i+1} E_i E_{i+1}` through `E_i E_{i+1} E_{i+1}`. -/
noncomputable def braidFirstDown (k : Type u) [CommRing k] (L : List ℕ) (A e c : ℕ) (R : List ℕ) :
    FoamCell k :=
  whisk k [] (eRung (L ++ [A]) e (1 + c) 1) (crossDownFoam k L A e c R) *
    whisk k (eRung L A (e + 1) 1) [] (eeCrossing k (L ++ [A]) e c R) *
    whisk k [] (eRung (L ++ [A]) e (1 + c) 1) (crossUpFoam k L A e c R)

variable {L : List ℕ} {A e c : ℕ} {R : List ℕ}

/-- The web `E_i E_{i+1} E_{i+1}` through which the composite goes. -/
theorem braidFirstDown_middle :
    upWeb L A e c ++ eRung (L ++ [A]) e (1 + c) 1 =
      eRung L A (e + 1) 1 ++ eeWeb (L ++ [A]) e c := by
  simp [upWeb, eeWeb]

/-- The labels above the lifted rung and the lowest split. -/
theorem wordAct_liftedBase (he : e + 1 ≤ n) :
    wordAct (webAct n) (splitWord (L ++ [A, e + 1]) 1 c ++ eRung (L ++ [A]) e (1 + c) 1)
        (some (eraseZeros (L ++ [A, e, c + 2] ++ R))) =
      some (eraseZeros (L ++ [A] ++ [1 + e, 1] ++ c :: R)) := by
  rw [wordAct_append, wordAct_downBase he, wordAct_squareBase]

/-- The labels above the lowered rung and the two splits. -/
theorem wordAct_loweredBase (he : e + 1 ≤ n) :
    wordAct (webAct n) (mergeWord (L ++ [A]) e 1 ++ splitLeft (L ++ [A, e]) 1 1 c)
        (some (eraseZeros (L ++ [A, e, c + 2] ++ R))) =
      some (eraseZeros (L ++ [A] ++ [1 + e, 1] ++ c :: R)) := by
  have := wordAct_splitLeft (n := n) (L ++ [A, e]) 1 1 c R
  simp only [show 1 + 1 + c = c + 2 by omega, List.append_assoc, List.cons_append,
    List.nil_append] at this
  simp only [List.append_assoc, List.cons_append, List.nil_append] at this ⊢
  rw [wordAct_append, this, wordAct_mergeWord' (L ++ [A]) e 1 (1 :: c :: R) (by simp) he]
  simp [add_comm 1 e]

/-- The upper crossing followed by the foam to the digon. -/
theorem crossDown_mul_eeToDigonDown (hA : A + 1 ≤ n) (he : e + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, e, c + 2] ++ R))) (braidWebDown L A e c)
      (eRung L A (e + 1) 1 ++ digonWeb (L ++ [A]) e c)
      (whisk k [] (eRung (L ++ [A]) e (1 + c) 1) (crossDownFoam k L A e c R) *
        whisk k (eRung L A (e + 1) 1) [] (eeToDigon k (L ++ [A]) e c R))
      (toNormalDown k L A e c R *
        whisk k (mergeWord L A 1) (splitWord (L ++ [A, e]) 2 c)
          (whisk k [] (mergeWord (L ++ [A]) e 1 ++ splitWord (L ++ [A] ++ [e]) 1 1)
              (squareToI k (L ++ [A]) 1 1 e (c :: R)) *
            whisk k (splitWord (L ++ [A]) 1 (e + 1)) (splitWord (L ++ [A] ++ [e]) 1 1)
              (mergeCoassoc k (L ++ [A]) e 1 1 (c :: R)))) := by
  obtain ⟨hl, hl'⟩ := rungLift_mem (k := k) (n := n) (L := L ++ [A]) (e := e) (c := c) (R := R)
    (by omega)
  have hq := whisk_mem (mergeWord L A 1) [] (squareToI_mem (k := k) (n := n) (L ++ [A]) 1 1 e
    (c :: R) (by omega)) (o := some (eraseZeros (L ++ [A] ++ [1 + e, 1] ++ c :: R))) rfl rfl rfl
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hl hl'
  have hw := wordAct_liftedBase (n := n) (L := L) (A := A) (c := c) (R := R)
    (show e + 1 ≤ n by omega)
  have ex := FoamEq.exchange hl (by simpa using hw) hq
  have md := whisk_mem (o := some (eraseZeros (L ++ [A, e, c + 2] ++ R))) []
    (eRung (L ++ [A]) e (1 + c) 1) (downExchanges_mem (k := k) (n := n) (L := L) (a := A) (b := e)
      (c := c) (R := R) hA (by omega)) (wordAct_downBase (by omega)) rfl rfl
  have mc := whisk_mem (o := some (eraseZeros (L ++ [A, e, c + 2] ++ R))) (eRung L A (e + 1) 1)
    (splitLeft (L ++ [A] ++ [e]) 1 1 c) (mergeCoassoc_mem (k := k) (n := n) (L ++ [A]) e 1 1
      (c :: R) (by omega))
    (by
      have := wordAct_splitLeft (n := n) (L ++ [A] ++ [e]) 1 1 c R
      simpa [show 1 + 1 + c = c + 2 by omega] using this) rfl rfl
  have et := (eeToDigon_rungLift (k := k) (n := n) (L := L ++ [A]) (c := c) (R := R) he).whisk
    (eRung L A (e + 1) 1) [] (o := some (eraseZeros (L ++ [A, e, c + 2] ++ R))) (by simp) rfl rfl
  have m₀ := whisk_mem (o := some (eraseZeros (L ++ [A, e, c + 2] ++ R))) []
    (eRung (L ++ [A]) e (1 + c) 1) (crossDownFoam_mem (k := k) L A e c R hA he)
    (wordAct_downBase (by omega)) rfl rfl
  simp only [crossDownFoam_eq, toNormalDown, braidWebDown, upWeb, upSquareWeb, eeWeb, digonWeb,
    eRung, squareI, squareN, mergeLeft, mergeRight, splitLeft, map_mul, whisk_whisk,
    List.append_assoc, List.cons_append, List.nil_append, List.append_nil, add_comm 1 e,
    Nat.reduceAdd, mul_assoc] at ex md mc et m₀ ⊢
  have s₁ := FoamEq.mul_left m₀ et
  have s₂ := (FoamEq.mul_left md ex).mul_right mc
  simp only [mul_assoc] at s₁ s₂
  exact s₁.trans s₂

/-- The foam from the digon followed by the crossing back. -/
theorem eeFromDigon_mul_crossUpDown (hA : A + 1 ≤ n) (he : e + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, e, c + 2] ++ R)))
      (eRung L A (e + 1) 1 ++ digonWeb (L ++ [A]) e c) (braidWebDown L A e c)
      (whisk k (eRung L A (e + 1) 1) [] (eeFromDigon k (L ++ [A]) e c R) *
        whisk k [] (eRung (L ++ [A]) e (1 + c) 1) (crossUpFoam k L A e c R))
      (whisk k (mergeWord L A 1) (splitWord (L ++ [A, e]) 2 c)
          (whisk k (splitWord (L ++ [A]) 1 (e + 1)) (splitWord (L ++ [A] ++ [e]) 1 1)
              (mergeAssoc k (L ++ [A]) e 1 1 (c :: R)) *
            whisk k [] (mergeWord (L ++ [A]) e 1 ++ splitWord (L ++ [A] ++ [e]) 1 1)
              (squareToN k (L ++ [A]) 1 1 e (c :: R))) *
        fromNormalDown k L A e c R) := by
  obtain ⟨hl, hl'⟩ := rungLift_mem (k := k) (n := n) (L := L ++ [A]) (e := e) (c := c) (R := R)
    (by omega)
  have hq := whisk_mem (mergeWord L A 1) [] (squareToN_mem (k := k) (n := n) (L ++ [A]) 1 1 e
    (c :: R) (by omega)) (o := some (eraseZeros (L ++ [A] ++ [1 + e, 1] ++ c :: R))) rfl rfl rfl
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hl hl'
  have hw := wordAct_loweredBase (n := n) (L := L) (A := A) (c := c) (R := R)
    (show e + 1 ≤ n by omega)
  have ex := (FoamEq.exchange hl' (by simpa using hw) hq).symm
  have mu := whisk_mem (o := some (eraseZeros (L ++ [A, e, c + 2] ++ R))) []
    (eRung (L ++ [A]) e (1 + c) 1) (upExchanges_mem (k := k) (n := n) (L := L) (a := A) (b := e)
      (c := c) (R := R) hA (by omega)) (wordAct_downBase (by omega)) rfl rfl
  have mc := whisk_mem (o := some (eraseZeros (L ++ [A, e, c + 2] ++ R))) (eRung L A (e + 1) 1)
    (splitLeft (L ++ [A] ++ [e]) 1 1 c) (mergeAssoc_mem (k := k) (n := n) (L ++ [A]) e 1 1
      (c :: R) (by omega))
    (by
      have := wordAct_splitLeft (n := n) (L ++ [A] ++ [e]) 1 1 c R
      simpa [show 1 + 1 + c = c + 2 by omega] using this) rfl rfl
  have et := (eeFromDigon_rungLower (k := k) (n := n) (L := L ++ [A]) (c := c) (R := R) he).whisk
    (eRung L A (e + 1) 1) [] (o := some (eraseZeros (L ++ [A, e, c + 2] ++ R))) (by simp) rfl rfl
  have m₀ := whisk_mem (o := some (eraseZeros (L ++ [A, e, c + 2] ++ R))) []
    (eRung (L ++ [A]) e (1 + c) 1) (crossUpFoam_mem (k := k) L A e c R hA he)
    (wordAct_downBase (by omega)) rfl rfl
  simp only [crossUpFoam_eq, fromNormalDown, braidWebDown, upWeb, upSquareWeb, eeWeb, digonWeb,
    eRung, squareI, squareN, mergeLeft, mergeRight, splitLeft, map_mul, whisk_whisk,
    List.append_assoc, List.cons_append, List.nil_append, List.append_nil, add_comm 1 e,
    Nat.reduceAdd, mul_assoc] at ex mu mc et m₀ ⊢
  have s₁ := et.mul_right m₀
  have s₂ := (FoamEq.mul_left mc ex).mul_right mu
  simp only [mul_assoc] at s₁ s₂
  exact s₁.trans s₂

/-- The composite of the three crossings is the first term of `R3KLR2` in the normal web. -/
theorem braidFirstDown_eq (hA : A + 1 ≤ n) (he : e + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, e, c + 2] ++ R))) (braidWebDown L A e c)
      (braidWebDown L A e c) (braidFirstDown k L A e c R)
      (toNormalDown k L A e c R *
        whisk k (mergeWord L A 1) (splitWord (L ++ [A, e]) 2 c)
          (tripleFirstB k n (L ++ [A]) e (c :: R)) *
        fromNormalDown k L A e c R) := by
  have hdown := crossDown_mul_eeToDigonDown (k := k) (L := L) (c := c) (R := R) hA he
  have hup := eeFromDigon_mul_crossUpDown (k := k) (L := L) (c := c) (R := R) hA he
  have hd := whisk_mem (o := some (eraseZeros (L ++ [A, e, c + 2] ++ R))) (eRung L A (e + 1) 1) []
    (digonCapCup_mem (k := k) (L := L ++ [A]) (f := c) (R := R) he) (by simp) rfl rfl
  have hdown' : whisk k [] (eRung (L ++ [A]) e (1 + c) 1) (crossDownFoam k L A e c R) *
      whisk k (eRung L A (e + 1) 1) [] (eeToDigon k (L ++ [A]) e c R) ∈
      foamCells k n (some (eraseZeros (L ++ [A, e, c + 2] ++ R))) (braidWebDown L A e c)
        (eRung L A (e + 1) 1 ++ digonWeb (L ++ [A]) e c) :=
    mul_mem_cells (y := upWeb L A e c ++ eRung (L ++ [A]) e (1 + c) 1)
      (whisk_mem _ _ (crossDownFoam_mem _ _ _ _ _ hA he) (wordAct_downBase (by omega))
        (by simp [braidWebDown]) (by simp))
      (whisk_mem _ _ (eeToDigon_mem he) (by simp) (by simp [braidFirstDown_middle]) (by simp))
  have hup' : whisk k (eRung L A (e + 1) 1) [] (eeFromDigon k (L ++ [A]) e c R) *
      whisk k [] (eRung (L ++ [A]) e (1 + c) 1) (crossUpFoam k L A e c R) ∈
      foamCells k n (some (eraseZeros (L ++ [A, e, c + 2] ++ R)))
        (eRung L A (e + 1) 1 ++ digonWeb (L ++ [A]) e c) (braidWebDown L A e c) :=
    mul_mem_cells (y := upWeb L A e c ++ eRung (L ++ [A]) e (1 + c) 1)
      (whisk_mem _ _ (eeFromDigon_mem he) (by simp) (by simp) (by simp [braidFirstDown_middle]))
      (whisk_mem _ _ (crossUpFoam_mem _ _ _ _ _ hA he) (wordAct_downBase (by omega)) (by simp)
        (by simp [braidWebDown]))
  simp only [List.append_nil] at hd
  have s := (hdown.mul_right (mul_mem_cells hd hup')).trans
    (FoamEq.mul_left (hdown.mem_cells hdown') (FoamEq.mul_left hd hup))
  rw [tripleFirstB, if_pos he]
  simp only [braidFirstDown, eeCrossing, digonCapCup, placed, eRung, whisk_whisk, map_mul,
    List.append_assoc, List.cons_append, List.nil_append, List.append_nil, mul_assoc] at s ⊢
  exact s

end FoamCat
