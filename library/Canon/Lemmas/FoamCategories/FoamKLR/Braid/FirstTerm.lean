/-
The term of the braid relation through two rungs of the colour `i` below.
-/
import Canon.Lemmas.FoamCategories.FoamKLR.Braid.CrossingFoams

/-!
# The term of the braid relation through `E_i E_i E_{i+1}`

On `E_i E_{i+1} E_i`, cross the lower pair, cross the two rungs of colour `i`, cross back. In
the web of the relation on three uprights this is the term `tripleFirstA` of `R3KLR1`.

* `FoamCat.braidFirst`: the composite of the three crossings.
* `FoamCat.braidFirst_eq`: it is `tripleFirstA` moved along `toNormal`.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The composite of three crossings on `E_i E_{i+1} E_i` through `E_i E_i E_{i+1}`. -/
noncomputable def braidFirst (k : Type u) [CommRing k] (L : List ℕ) (A e c : ℕ) (R : List ℕ) :
    FoamCell k :=
  whisk k (eRung L (A + 1) e 1) [] (crossDownFoam k L A e c R) *
    whisk k [] (eRung (L ++ [A]) (e + 1) c 1) (eeCrossing k L A e (c :: R)) *
    whisk k (eRung L (A + 1) e 1) [] (crossUpFoam k L A e c R)

variable {L : List ℕ} {A e c : ℕ} {R : List ℕ}

/-- The web `E_i E_i E_{i+1}` through which the composite goes. -/
theorem braidFirst_middle :
    eRung L (A + 1) e 1 ++ upWeb L A e c = eeWeb L A e ++ eRung (L ++ [A]) (e + 1) c 1 := by
  simp [upWeb, eeWeb, add_comm 1 e]

/-- The labels below the two rungs of colour `i`. -/
theorem wordAct_lowerRung (he : e + 2 ≤ n) :
    wordAct (webAct n) (eRung (L ++ [A]) (e + 1) c 1)
        (some (eraseZeros (L ++ [A, e + 1, c + 1] ++ R))) =
      some (eraseZeros (L ++ [A, e + 2] ++ c :: R)) := by
  rw [eRung, wordAct_append, wordAct_splitWord' (L ++ [A] ++ [e + 1]) 1 c R
      (by simp [add_comm 1 c]),
    wordAct_mergeWord' (L ++ [A]) (e + 1) 1 (c :: R) (by simp) (by omega)]
  simp

/-- The labels above the square `I` of the lower pair. -/
theorem wordAct_upperSquare (he : e + 2 ≤ n) :
    wordAct (webAct n) (squareI (L ++ [A]) 1 1 e ++ splitWord (L ++ [A, e + 1]) 1 c)
        (some (eraseZeros (L ++ [A, e + 1, c + 1] ++ R))) =
      some (eraseZeros (L ++ [A, 1, e + 1] ++ c :: R)) := by
  rw [wordAct_append, wordAct_squareBase, squareI, wordAct_append,
    wordAct_mergeWord' (L ++ [A]) (1 + e) 1 (c :: R) (by simp) (by omega),
    wordAct_splitWord' (L ++ [A]) 1 (1 + e) (c :: R) (by simp [add_comm, add_left_comm])]
  simp [add_comm 1 e]

/-- The seam crossing of splits between the rungs of colour `i` is a foam. -/
theorem lowerCoassoc_mem (he : e + 2 ≤ n) :
    whisk k (mergeRight L A 1 1) (eRung (L ++ [A]) (e + 1) c 1)
        (pieceCell k (L ++ [A]) (.coassoc 1 1 e) (c :: R)) ∈
      foamCells k n (some (eraseZeros (L ++ [A, e + 1, c + 1] ++ R)))
        (mergeRight L A 1 1 ++ splitWord (L ++ [A, 1]) 1 e ++
          (squareI (L ++ [A]) 1 1 e ++ splitWord (L ++ [A, e + 1]) 1 c))
        (digonWeb L A e ++ eRung (L ++ [A]) (e + 1) c 1) ∧
    whisk k (mergeRight L A 1 1) (eRung (L ++ [A]) (e + 1) c 1)
        (pieceCell k (L ++ [A]) (.assoc 1 1 e) (c :: R)) ∈
      foamCells k n (some (eraseZeros (L ++ [A, e + 1, c + 1] ++ R)))
        (digonWeb L A e ++ eRung (L ++ [A]) (e + 1) c 1)
        (mergeRight L A 1 1 ++ splitWord (L ++ [A, 1]) 1 e ++
          (squareI (L ++ [A]) 1 1 e ++ splitWord (L ++ [A, e + 1]) 1 c)) := by
  have ho : wordAct (webAct n) (eRung (L ++ [A]) (e + 1) c 1)
      (some (eraseZeros (L ++ [A, e + 1, c + 1] ++ R))) =
      some (eraseZeros (L ++ [A] ++ [1 + 1 + e] ++ c :: R)) := by
    rw [wordAct_lowerRung he]
    simp [show 1 + 1 + e = e + 2 by omega]
  constructor
  · exact whisk_mem _ _ (pieceCell_coassoc_mem (L ++ [A]) 1 1 e (c :: R)) ho
      (by simp [squareI, eRung, splitRight, add_comm 1 e]) (by simp [← digonWeb_eq])
  · exact whisk_mem _ _ (pieceCell_assoc_mem (L ++ [A]) 1 1 e (c :: R)) ho
      (by simp [← digonWeb_eq]) (by simp [squareI, eRung, splitRight, add_comm 1 e])

/-- The lower crossing followed by the foam to the digon. -/
theorem crossDown_mul_eeToDigon (hA : A + 2 ≤ n) (he : e + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, e + 1, c + 1] ++ R))) (braidWeb L A e c)
      (digonWeb L A e ++ eRung (L ++ [A]) (e + 1) c 1)
      (whisk k (eRung L (A + 1) e 1) [] (crossDownFoam k L A e c R) *
        whisk k [] (eRung (L ++ [A]) (e + 1) c 1) (eeToDigon k L A e (c :: R)))
      (toNormal k L A e c R *
        whisk k (mergeWord L A 2) (splitWord (L ++ [A, e + 1]) 1 c)
          (whisk k (mergeWord (L ++ [A]) 1 1 ++ splitWord (L ++ [A] ++ [1]) 1 e) []
              (squareToI k (L ++ [A]) 1 1 e (c :: R)) *
            placed k (mergeWord (L ++ [A]) 1 1) (L ++ [A]) (.coassoc 1 1 e) (c :: R)
              (mergeWord (L ++ [A]) (e + 1) 1))) := by
  have hI := whisk_mem (o := some (eraseZeros (L ++ [A, e + 1, c + 1] ++ R))) []
    (splitWord (L ++ [A, e + 1]) 1 c) (squareToI_mem (k := k) (n := n) (L ++ [A]) 1 1 e (c :: R)
      (by omega)) wordAct_squareBase rfl rfl
  have mD := whisk_mem (eRung L (A + 1) e 1) [] (downExchanges_mem (k := k) (n := n) (L := L)
      (a := A) (b := e) (c := c) (R := R) (by omega) (by omega)) rfl
    (X := braidWeb L A e c) (Y := eRung L (A + 1) e 1 ++ mergeWord L A 1 ++
      (squareN (L ++ [A]) 1 1 e ++ splitWord (L ++ [A, e + 1]) 1 c))
    (by simp [braidWeb]) (by simp [upSquareWeb])
  have s := (FoamEq.mul_left mD (FoamEq.exchange hI (wordAct_lowerSquare (R := R) (by omega))
    (eeLift_mem hA).1).symm).mul_right (lowerCoassoc_mem he).1
  simp only [crossDownFoam_eq, toNormal, eeToDigon_eq, placed, squareI, squareN, eRung,
    mergeRight, whisk_whisk, map_mul, List.append_assoc, List.cons_append, List.nil_append,
    List.append_nil, add_comm 1 e, Nat.reduceAdd, mul_assoc] at s ⊢
  exact s

/-- The foam from the digon followed by the crossing back. -/
theorem eeFromDigon_mul_crossUp (hA : A + 2 ≤ n) (he : e + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, e + 1, c + 1] ++ R)))
      (digonWeb L A e ++ eRung (L ++ [A]) (e + 1) c 1) (braidWeb L A e c)
      (whisk k [] (eRung (L ++ [A]) (e + 1) c 1) (eeFromDigon k L A e (c :: R)) *
        whisk k (eRung L (A + 1) e 1) [] (crossUpFoam k L A e c R))
      (whisk k (mergeWord L A 2) (splitWord (L ++ [A, e + 1]) 1 c)
          (placed k (mergeWord (L ++ [A]) 1 1) (L ++ [A]) (.assoc 1 1 e) (c :: R)
              (mergeWord (L ++ [A]) (e + 1) 1) *
            whisk k (mergeWord (L ++ [A]) 1 1 ++ splitWord (L ++ [A] ++ [1]) 1 e) []
              (squareToN k (L ++ [A]) 1 1 e (c :: R))) *
        fromNormal k L A e c R) := by
  have hN := whisk_mem (o := some (eraseZeros (L ++ [A, e + 1, c + 1] ++ R))) []
    (splitWord (L ++ [A, e + 1]) 1 c) (squareToN_mem (k := k) (n := n) (L ++ [A]) 1 1 e (c :: R)
      (by omega)) wordAct_squareBase rfl rfl
  have mU := whisk_mem (eRung L (A + 1) e 1) [] (upExchanges_mem (k := k) (n := n) (L := L)
      (a := A) (b := e) (c := c) (R := R) (by omega) (by omega)) rfl
    (X := eRung L (A + 1) e 1 ++ mergeWord L A 1 ++
      (squareN (L ++ [A]) 1 1 e ++ splitWord (L ++ [A, e + 1]) 1 c)) (Y := braidWeb L A e c)
    (by simp [upSquareWeb]) (by simp [braidWeb])
  have s := (FoamEq.mul_left (lowerCoassoc_mem he).2
    (FoamEq.exchange hN (wordAct_upperSquare (R := R) he) (eeLift_mem hA).2)).mul_right mU
  simp only [crossUpFoam_eq, fromNormal, eeFromDigon_eq, placed, squareI, squareN, eRung,
    mergeRight, whisk_whisk, map_mul, List.append_assoc, List.cons_append, List.nil_append,
    List.append_nil, add_comm 1 e, Nat.reduceAdd, mul_assoc] at s ⊢
  exact s

/-- The composite of the three crossings is the first term of `R3KLR1` in the normal web. -/
theorem braidFirst_eq (hA : A + 2 ≤ n) (he : e + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, e + 1, c + 1] ++ R))) (braidWeb L A e c)
      (braidWeb L A e c) (braidFirst k L A e c R)
      (toNormal k L A e c R *
        whisk k (mergeWord L A 2) (splitWord (L ++ [A, e + 1]) 1 c)
          (tripleFirstA k n (L ++ [A]) e (c :: R)) *
        fromNormal k L A e c R) := by
  have hdown := crossDown_mul_eeToDigon (k := k) (L := L) (c := c) (R := R) hA he
  have hup := eeFromDigon_mul_crossUp (k := k) (L := L) (c := c) (R := R) hA he
  have hd := whisk_mem (o := some (eraseZeros (L ++ [A, e + 1, c + 1] ++ R))) []
    (eRung (L ++ [A]) (e + 1) c 1) (digonCapCup_mem (k := k) (R := c :: R) hA)
    (wordAct_lowerRung he) (List.nil_append _) (List.nil_append _)
  have hdown' : whisk k (eRung L (A + 1) e 1) [] (crossDownFoam k L A e c R) *
      whisk k [] (eRung (L ++ [A]) (e + 1) c 1) (eeToDigon k L A e (c :: R)) ∈
      foamCells k n (some (eraseZeros (L ++ [A, e + 1, c + 1] ++ R))) (braidWeb L A e c)
        (digonWeb L A e ++ eRung (L ++ [A]) (e + 1) c 1) :=
    mul_mem_cells (y := eRung L (A + 1) e 1 ++ upWeb L A e c)
      (whisk_mem _ _ (crossDownFoam_mem _ _ _ _ _ (by omega) he) rfl (by simp [braidWeb]) (by simp))
      (whisk_mem _ _ (eeToDigon_mem hA) (wordAct_lowerRung he) (by simp [braidFirst_middle]) rfl)
  have hup' : whisk k [] (eRung (L ++ [A]) (e + 1) c 1) (eeFromDigon k L A e (c :: R)) *
      whisk k (eRung L (A + 1) e 1) [] (crossUpFoam k L A e c R) ∈
      foamCells k n (some (eraseZeros (L ++ [A, e + 1, c + 1] ++ R)))
        (digonWeb L A e ++ eRung (L ++ [A]) (e + 1) c 1) (braidWeb L A e c) :=
    mul_mem_cells (y := eRung L (A + 1) e 1 ++ upWeb L A e c)
      (whisk_mem _ _ (eeFromDigon_mem hA) (wordAct_lowerRung he) rfl
        (by simp [braidFirst_middle]))
      (whisk_mem _ _ (crossUpFoam_mem _ _ _ _ _ (by omega) he) rfl (by simp) (by simp [braidWeb]))
  have s := (hdown.mul_right (mul_mem_cells hd hup')).trans
    (FoamEq.mul_left (hdown.mem_cells hdown') (FoamEq.mul_left hd hup))
  rw [tripleFirstA, if_pos he]
  simp only [braidFirst, eeCrossing, digonCapCup, placed, eRung, whisk_whisk, map_mul,
    List.append_assoc, List.cons_append, List.nil_append, List.append_nil, mul_assoc] at s ⊢
  exact s

end FoamCat
