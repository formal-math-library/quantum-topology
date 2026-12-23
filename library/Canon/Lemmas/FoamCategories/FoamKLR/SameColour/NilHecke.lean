/-
The nilHecke relations for two rungs of the same colour.
-/
import Canon.Lemmas.FoamCategories.FoamCalculus.Dots
import Canon.Lemmas.FoamCategories.FoamKLR.SameColour.Crossing

/-!
# The nilHecke relations for two rungs of the same colour

* `FoamCat.eeFirstDot`, `FoamCat.eeLastDot`: dots on the rung met first and on the one met last.
* `FoamCat.lastDot_mul_eeToDigon`, `FoamCat.firstDot_mul_eeToDigon`: they are the dots in front
  and at the back of the digon.
* `FoamCat.eeCrossing_dot`, `FoamCat.eeCrossing_dot'`: the two dot slides.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable (k : Type u) [CommRing k] {n : ℕ}

/-- A dot on the rung that is met first. -/
noncomputable def eeFirstDot (L : List ℕ) (A f : ℕ) (R : List ℕ) : FoamCell k :=
  placed k (eRung L (A + 1) f 1 ++ mergeWord L A 1) (L ++ [A]) (.dot 1 0) ((1 + f) :: R)
    (splitWord (L ++ [A]) 1 (1 + f))

/-- A dot on the rung that is met last. -/
noncomputable def eeLastDot (L : List ℕ) (A f : ℕ) (R : List ℕ) : FoamCell k :=
  placed k (mergeWord L (A + 1) 1) (L ++ [A + 1]) (.dot 1 0) (f :: R)
    (splitWord (L ++ [A + 1]) 1 f ++ eRung L A (1 + f) 1)

variable {k} {L : List ℕ} {A f : ℕ} {R : List ℕ}

/-- A foam between the two 1-edges passes both seam crossings. -/
theorem middle_mul_seams {m : FoamCell k}
    (hm : m ∈ foamCells k n (some (eraseZeros (L ++ [A, 1, 1] ++ f :: R))) [] [])
    (h : A + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, f + 2] ++ R)))
      (mergeLeft L A 1 1 ++ splitRight (L ++ [A]) 1 1 f) (digonWeb L A f)
      (whisk k (mergeLeft L A 1 1) (splitRight (L ++ [A]) 1 1 f) m *
        (whisk k [] (splitRight (L ++ [A]) 1 1 f) (mergeCoassoc k L A 1 1 (f :: R)) *
          whisk k (mergeRight L A 1 1) [] (pieceCell k (L ++ [A]) (.coassoc 1 1 f) R)))
      (whisk k [] (splitRight (L ++ [A]) 1 1 f) (mergeCoassoc k L A 1 1 (f :: R)) *
        whisk k (mergeRight L A 1 1) [] (pieceCell k (L ++ [A]) (.coassoc 1 1 f) R) *
        whisk k (mergeRight L A 1 1) (splitLeft (L ++ [A]) 1 1 f) m) := by
  have hM := mergeCoassoc_mem (k := k) (n := n) L A 1 1 (f :: R) (by omega)
  have hC := pieceCell_coassoc_mem (k := k) (n := n) (L ++ [A]) 1 1 f R
  have hSR := wordAct_splitRight_ee (n := n) L A f R
  have hSL : wordAct (webAct n) (splitLeft (L ++ [A]) 1 1 f)
      (some (eraseZeros (L ++ [A, f + 2] ++ R))) =
        some (eraseZeros (L ++ [A, 1, 1] ++ f :: R)) := by
    simpa [show f + 2 = 1 + 1 + f by omega] using
      wordAct_splitLeft (n := n) (L ++ [A]) 1 1 f R
  have e₁ := (FoamEq.exchange hm (wordAct_nil _) hM).whisk
    (o := some (eraseZeros (L ++ [A, f + 2] ++ R))) [] (splitRight (L ++ [A]) 1 1 f)
    (X := mergeLeft L A 1 1 ++ splitRight (L ++ [A]) 1 1 f)
    (Y := mergeRight L A 1 1 ++ splitRight (L ++ [A]) 1 1 f) hSR (by simp) (by simp)
  have e₂ := (FoamEq.exchange (m := pieceCell k (L ++ [A]) (.coassoc 1 1 f) R)
      (o := some (eraseZeros (L ++ [A, f + 2] ++ R)))
      (o' := some (eraseZeros (L ++ [A, 1, 1] ++ f :: R)))
      (x := splitRight (L ++ [A]) 1 1 f) (y := splitLeft (L ++ [A]) 1 1 f)
      (by simpa [show f + 2 = 1 + 1 + f by omega] using hC) hSR hm).whisk
    (mergeRight L A 1 1) [] rfl
    (X := mergeRight L A 1 1 ++ splitRight (L ++ [A]) 1 1 f) (Y := digonWeb L A f)
    (by simp) (by simp [digonWeb_eq])
  have mC : whisk k (mergeRight L A 1 1) [] (pieceCell k (L ++ [A]) (.coassoc 1 1 f) R) ∈
      foamCells k n (some (eraseZeros (L ++ [A, f + 2] ++ R)))
        (mergeRight L A 1 1 ++ splitRight (L ++ [A]) 1 1 f) (digonWeb L A f) :=
    whisk_mem _ _ hC (by simp [show f + 2 = 1 + 1 + f by omega]) (by simp)
      (by simp [digonWeb_eq])
  have mM : whisk k [] (splitRight (L ++ [A]) 1 1 f) (mergeCoassoc k L A 1 1 (f :: R)) ∈
      foamCells k n (some (eraseZeros (L ++ [A, f + 2] ++ R)))
        (mergeLeft L A 1 1 ++ splitRight (L ++ [A]) 1 1 f)
        (mergeRight L A 1 1 ++ splitRight (L ++ [A]) 1 1 f) :=
    whisk_mem _ _ hM hSR (by simp) (by simp)
  simp only [map_mul, whisk_whisk, List.append_nil, List.nil_append] at e₁ e₂
  have s₁ := e₁.symm.mul_right mC
  have s₂ := FoamEq.mul_left mM e₂
  simp only [mul_assoc] at s₁ s₂ ⊢
  exact s₁.trans s₂

/-- The dot of the rung met last is the dot in front on the digon. -/
theorem lastDot_mul_eeToDigon (h : A + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, f + 2] ++ R))) (eeWeb L A f) (digonWeb L A f)
      (eeLastDot k L A f R * eeToDigon k L A f R)
      (eeToDigon k L A f R *
        whisk k (mergeWord L A 2) (splitWord (L ++ [A]) 2 f) (digonDot (L ++ [A]) (f :: R) k)) := by
  have hI := (interchange_merge_split_mem (k := k) (n := n) L A f R (by omega)).2
  have hW : wordAct (webAct n) (splitWord (L ++ [A + 1]) 1 f ++ mergeWord L A 1)
      (some (eraseZeros (L ++ [A, 1, 1 + f] ++ R))) =
        some (eraseZeros (L ++ [A + 1] ++ [1] ++ f :: R)) := by
    rw [wordAct_append, wordAct_mergeWord' L A 1 ((1 + f) :: R) (by simp) (by omega),
      wordAct_splitWord' (L ++ [A + 1]) 1 f R (by simp)]
    simp
  have hD := pieceCell_dot_mem (k := k) (n := n) (L ++ [A + 1]) 1 0 (f :: R)
  have hm : pieceCell k (L ++ [A, 1]) (.dot 1 0) (f :: R) ∈
      foamCells k n (some (eraseZeros (L ++ [A, 1, 1] ++ f :: R))) [] [] := by
    simpa using pieceCell_dot_mem (k := k) (n := n) (L ++ [A, 1]) 1 0 (f :: R)
  have e₁ := (FoamEq.exchange hI hW hD).whisk (o := some (eraseZeros (L ++ [A, f + 2] ++ R)))
    (mergeWord L (A + 1) 1) (splitWord (L ++ [A]) 1 (1 + f)) (wordAct_splitWord_ee L A f R)
    (X := eeWeb L A f) (Y := mergeLeft L A 1 1 ++ splitRight (L ++ [A]) 1 1 f)
    (by simp [eeWeb_eq]) (by rw [← exchanged_eq]; simp)
  have e₂ := (dot_past_mergeWord (k := k) (n := n) L A 1 [] 1 0 (f :: R) (by omega)).whisk
    (o := some (eraseZeros (L ++ [A, f + 2] ++ R))) (mergeWord L (A + 1) 1)
    (splitRight (L ++ [A]) 1 1 f) ((wordAct_splitRight_ee L A f R).trans (by simp))
    (X := mergeLeft L A 1 1 ++ splitRight (L ++ [A]) 1 1 f)
    (Y := mergeLeft L A 1 1 ++ splitRight (L ++ [A]) 1 1 f)
    (by simp [mergeLeft]) (by simp [mergeLeft])
  have e₃ := middle_mul_seams (n := n) hm h
  have mI := placed_mem (k := k) (mergeWord L (A + 1) 1) (splitWord (L ++ [A]) 1 (1 + f)) hI
    (o := some (eraseZeros (L ++ [A, f + 2] ++ R))) (wordAct_splitWord_ee L A f R)
    (eeWeb_eq L A f).symm (exchanged_eq L A f)
  have mS : whisk k [] (splitRight (L ++ [A]) 1 1 f) (mergeCoassoc k L A 1 1 (f :: R)) *
      whisk k (mergeRight L A 1 1) [] (pieceCell k (L ++ [A]) (.coassoc 1 1 f) R) ∈
      foamCells k n (some (eraseZeros (L ++ [A, f + 2] ++ R)))
        (mergeLeft L A 1 1 ++ splitRight (L ++ [A]) 1 1 f) (digonWeb L A f) :=
    mul_mem_cells (y := mergeRight L A 1 1 ++ splitRight (L ++ [A]) 1 1 f)
      (whisk_mem _ _ (mergeCoassoc_mem L A 1 1 (f :: R) (by omega))
        (wordAct_splitRight_ee L A f R) (by simp) (by simp))
      (whisk_mem _ _ (pieceCell_coassoc_mem (L ++ [A]) 1 1 f R)
        (by simp [show f + 2 = 1 + 1 + f by omega]) (by simp) (by simp [digonWeb_eq]))
  simp only [map_mul, whisk_whisk, List.append_nil, List.nil_append] at e₁ e₂
  have s₁ := e₁.mul_right mS
  have s₂ := (FoamEq.mul_left mI e₂.symm).mul_right mS
  have s₃ := FoamEq.mul_left mI e₃
  simp only [eeLastDot, eeToDigon, placed, digonDot, eRung, whisk_whisk, splitRight, mergeLeft,
    mergeRight, splitLeft, List.append_assoc, List.cons_append, List.nil_append, mul_assoc]
    at s₁ s₂ s₃ ⊢
  exact s₁.trans (s₂.trans s₃)

/-- The dot of the rung met first is the dot at the back on the digon. -/
theorem firstDot_mul_eeToDigon (h : A + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, f + 2] ++ R))) (eeWeb L A f) (digonWeb L A f)
      (eeFirstDot k L A f R * eeToDigon k L A f R)
      (eeToDigon k L A f R * whisk k (mergeWord L A 2) (splitWord (L ++ [A]) 2 f)
        (digonDotBack (L ++ [A]) (f :: R) k)) := by
  have hI := (interchange_merge_split_mem (k := k) (n := n) L A f R (by omega)).2
  have hD : pieceCell k (L ++ [A]) (.dot 1 0) ((1 + f) :: R) ∈
      foamCells k n (some (eraseZeros (L ++ [A, 1, 1 + f] ++ R))) [] [] := by
    simpa using pieceCell_dot_mem (k := k) (n := n) (L ++ [A]) 1 0 ((1 + f) :: R)
  have hm : pieceCell k (L ++ [A]) (.dot 1 0) (1 :: f :: R) ∈
      foamCells k n (some (eraseZeros (L ++ [A, 1, 1] ++ f :: R))) [] [] := by
    simpa using pieceCell_dot_mem (k := k) (n := n) (L ++ [A]) 1 0 (1 :: f :: R)
  have e₁ := (FoamEq.exchange hD (wordAct_nil _) hI).whisk
    (o := some (eraseZeros (L ++ [A, f + 2] ++ R))) (mergeWord L (A + 1) 1)
    (splitWord (L ++ [A]) 1 (1 + f)) (wordAct_splitWord_ee L A f R)
    (X := eeWeb L A f) (Y := mergeLeft L A 1 1 ++ splitRight (L ++ [A]) 1 1 f)
    (by simp [eeWeb_eq]) (by rw [← exchanged_eq]; simp)
  have e₂ := (dot_past_splitWord_right (k := k) (n := n) (L ++ [A]) 1 f [] 1 0 R).whisk
    (o := some (eraseZeros (L ++ [A, f + 2] ++ R))) (mergeLeft L A 1 1)
    (splitWord (L ++ [A]) 1 (1 + f)) ((wordAct_splitWord_ee L A f R).trans (by simp))
    (X := mergeLeft L A 1 1 ++ splitRight (L ++ [A]) 1 1 f)
    (Y := mergeLeft L A 1 1 ++ splitRight (L ++ [A]) 1 1 f)
    (by simp [splitRight]) (by simp [splitRight])
  have e₃ := middle_mul_seams (n := n) hm h
  have mI := placed_mem (k := k) (mergeWord L (A + 1) 1) (splitWord (L ++ [A]) 1 (1 + f)) hI
    (o := some (eraseZeros (L ++ [A, f + 2] ++ R))) (wordAct_splitWord_ee L A f R)
    (eeWeb_eq L A f).symm (exchanged_eq L A f)
  have mS : whisk k [] (splitRight (L ++ [A]) 1 1 f) (mergeCoassoc k L A 1 1 (f :: R)) *
      whisk k (mergeRight L A 1 1) [] (pieceCell k (L ++ [A]) (.coassoc 1 1 f) R) ∈
      foamCells k n (some (eraseZeros (L ++ [A, f + 2] ++ R)))
        (mergeLeft L A 1 1 ++ splitRight (L ++ [A]) 1 1 f) (digonWeb L A f) :=
    mul_mem_cells (y := mergeRight L A 1 1 ++ splitRight (L ++ [A]) 1 1 f)
      (whisk_mem _ _ (mergeCoassoc_mem L A 1 1 (f :: R) (by omega))
        (wordAct_splitRight_ee L A f R) (by simp) (by simp))
      (whisk_mem _ _ (pieceCell_coassoc_mem (L ++ [A]) 1 1 f R)
        (by simp [show f + 2 = 1 + 1 + f by omega]) (by simp) (by simp [digonWeb_eq]))
  simp only [map_mul, whisk_whisk, List.append_nil, List.nil_append] at e₁ e₂
  have s₁ := e₁.symm.mul_right mS
  have s₂ := (FoamEq.mul_left mI e₂).mul_right mS
  have s₃ := FoamEq.mul_left mI e₃
  simp only [eeFirstDot, eeToDigon, placed, digonDotBack, eRung, whisk_whisk, splitRight, mergeLeft,
    mergeRight, splitLeft, List.append_assoc, List.cons_append, List.nil_append, mul_assoc]
    at s₁ s₂ s₃ ⊢
  exact s₁.trans (s₂.trans s₃)

/-- The dot of the rung met first is a foam. -/
theorem eeFirstDot_mem :
    eeFirstDot k L A f R ∈ foamCells k n (some (eraseZeros (L ++ [A, f + 2] ++ R)))
      (eeWeb L A f) (eeWeb L A f) :=
  placed_mem _ _ (pieceCell_dot_mem (L ++ [A]) 1 0 ((1 + f) :: R))
    ((wordAct_splitWord_ee L A f R).trans (by simp))
    (by simp [eeWeb, eRung]) (by simp [eeWeb, eRung])

/-- The dot of the rung met last is a foam. -/
theorem eeLastDot_mem (h : A + 1 ≤ n) :
    eeLastDot k L A f R ∈ foamCells k n (some (eraseZeros (L ++ [A, f + 2] ++ R)))
      (eeWeb L A f) (eeWeb L A f) := by
  refine placed_mem _ _ (pieceCell_dot_mem (L ++ [A + 1]) 1 0 (f :: R)) ?_
    (by simp [eeWeb, eRung]) (by simp [eeWeb, eRung])
  have e := wordAct_eRung (n := n) L A (1 + f) 1 R h
  rw [show 1 + (1 + f) = f + 2 by omega] at e
  rw [wordAct_append, e, wordAct_splitWord' (L ++ [A + 1]) 1 f R (by simp)]
  simp

/-- A foam on the digon that corresponds to one on the rungs passes the foam back likewise. -/
theorem eeFromDigon_mul_of_comm {d d' : FoamCell k} (h : A + 2 ≤ n) (hf : f + 2 ≤ n)
    (hd : d ∈ foamCells k n (some (eraseZeros (L ++ [A, f + 2] ++ R))) (eeWeb L A f) (eeWeb L A f))
    (hd' : d' ∈ foamCells k n (some (eraseZeros (L ++ [A, f + 2] ++ R)))
      (digonWeb L A f) (digonWeb L A f))
    (hc : FoamEq k n (some (eraseZeros (L ++ [A, f + 2] ++ R))) (eeWeb L A f) (digonWeb L A f)
      (d * eeToDigon k L A f R) (eeToDigon k L A f R * d')) :
    FoamEq k n (some (eraseZeros (L ++ [A, f + 2] ++ R))) (digonWeb L A f) (eeWeb L A f)
      (eeFromDigon k L A f R * d) (d' * eeFromDigon k L A f R) := by
  have hP := eeToDigon_mem (k := k) (L := L) (f := f) (R := R) h
  have hQ := eeFromDigon_mem (k := k) (L := L) (f := f) (R := R) h
  have s₁ := FoamEq.mul_left (mul_mem_cells hQ hd) (eeToDigon_mul_eeFromDigon h hf).symm
  have s₂ := (FoamEq.mul_left hQ hc).mul_right hQ
  have s₃ := (eeFromDigon_mul_eeToDigon h hf).mul_right (mul_mem_cells hd' hQ)
  simp only [mul_assoc, mul_one, one_mul] at s₁ s₂ s₃ ⊢
  exact s₁.trans (s₂.trans s₃)

/-- The first dot slide. -/
theorem eeCrossing_dot (h : A + 2 ≤ n) (hf : f + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, f + 2] ++ R))) (eeWeb L A f) (eeWeb L A f)
      (eeLastDot k L A f R * eeCrossing k L A f R -
        eeCrossing k L A f R * eeFirstDot k L A f R) 1 := by
  have hw : wordAct (webAct n) (splitWord (L ++ [A]) 2 f)
      (some (eraseZeros (L ++ [A, f + 2] ++ R))) =
      some (eraseZeros (L ++ [A] ++ [2] ++ f :: R)) := by
    rw [wordAct_splitWord' (L ++ [A]) 2 f R (by simp [Nat.add_comm 2 f])]
    simp
  have hP := eeToDigon_mem (k := k) (L := L) (f := f) (R := R) h
  have hX := digonCapCup_mem (k := k) (L := L) (f := f) (R := R) h
  have hQ := eeFromDigon_mem (k := k) (L := L) (f := f) (R := R) h
  have hb : whisk k (mergeWord L A 2) (splitWord (L ++ [A]) 2 f)
      (digonDotBack (L ++ [A]) (f :: R) k) ∈ foamCells k n
        (some (eraseZeros (L ++ [A, f + 2] ++ R))) (digonWeb L A f) (digonWeb L A f) :=
    whisk_mem _ _ (digonDotBack_mem _ _) hw rfl rfl
  have s₁ := (lastDot_mul_eeToDigon (k := k) (L := L) (f := f) (R := R) h).mul_right
    (mul_mem_cells hX hQ)
  have s₂ := FoamEq.mul_left (mul_mem_cells hP hX) (eeFromDigon_mul_of_comm h hf eeFirstDot_mem hb
    (firstDot_mul_eeToDigon h))
  have hd := (FoamEq.mul_left hP (((digon_eq (k := k) (n := n) (L ++ [A]) (f :: R)
    (by omega)).whisk (mergeWord L A 2) (splitWord (L ++ [A]) 2 f) hw
    (X := digonWeb L A f) (Y := digonWeb L A f) rfl rfl).symm)).mul_right hQ
  simp only [eeCrossing, digonCapCup, map_mul, map_sub, map_one, mul_assoc, mul_one, mul_sub,
    sub_mul] at s₁ s₂ hd ⊢
  exact (s₁.sub s₂).trans (hd.trans (eeToDigon_mul_eeFromDigon h hf))

/-- The second dot slide. -/
theorem eeCrossing_dot' (h : A + 2 ≤ n) (hf : f + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, f + 2] ++ R))) (eeWeb L A f) (eeWeb L A f)
      (eeCrossing k L A f R * eeLastDot k L A f R -
        eeFirstDot k L A f R * eeCrossing k L A f R) 1 := by
  have hw : wordAct (webAct n) (splitWord (L ++ [A]) 2 f)
      (some (eraseZeros (L ++ [A, f + 2] ++ R))) =
      some (eraseZeros (L ++ [A] ++ [2] ++ f :: R)) := by
    rw [wordAct_splitWord' (L ++ [A]) 2 f R (by simp [Nat.add_comm 2 f])]
    simp
  have hP := eeToDigon_mem (k := k) (L := L) (f := f) (R := R) h
  have hX := digonCapCup_mem (k := k) (L := L) (f := f) (R := R) h
  have hQ := eeFromDigon_mem (k := k) (L := L) (f := f) (R := R) h
  have hd₀ : whisk k (mergeWord L A 2) (splitWord (L ++ [A]) 2 f)
      (digonDot (L ++ [A]) (f :: R) k) ∈ foamCells k n
        (some (eraseZeros (L ++ [A, f + 2] ++ R))) (digonWeb L A f) (digonWeb L A f) :=
    whisk_mem _ _ (digonDot_mem _ _) hw rfl rfl
  have s₁ := (firstDot_mul_eeToDigon (k := k) (L := L) (f := f) (R := R) h).mul_right
    (mul_mem_cells hX hQ)
  have s₂ := FoamEq.mul_left (mul_mem_cells hP hX) (eeFromDigon_mul_of_comm h hf
    (eeLastDot_mem (by omega)) hd₀ (lastDot_mul_eeToDigon h))
  have hd := (FoamEq.mul_left hP (((digon_eq' (k := k) (n := n) (L ++ [A]) (f :: R)
    (by omega)).whisk (mergeWord L A 2) (splitWord (L ++ [A]) 2 f) hw
    (X := digonWeb L A f) (Y := digonWeb L A f) rfl rfl).symm)).mul_right hQ
  simp only [eeCrossing, digonCapCup, map_mul, map_sub, map_one, mul_assoc, mul_one, mul_sub,
    sub_mul] at s₁ s₂ hd ⊢
  exact (s₂.sub s₁).trans (hd.trans (eeToDigon_mul_eeFromDigon h hf))

end FoamCat
