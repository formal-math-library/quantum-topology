/-
Splitting a rung off a thick rung.
-/
import Canon.Lemmas.FoamCategories.Foamation.BlisterLow
import Canon.Lemmas.FoamCategories.FoamKLR.SameColour.RungDigon

/-!
# Splitting a rung off a thick rung

* `FoamCat.rungsSplit`: from the rung `r + 1` to the two rungs `r` and `1`.
* `FoamCat.rungsSplit_mul_dot_mul_rungsMerge`: with `r` dots on the rung `1`, splitting and
  merging is the identity; with fewer it is zero.
* `FoamCat.twoRungs_eq_sum`: the identity of the two rungs is a combination of mergings under
  at most `r` dots, the one with `r` dots being followed by the splitting.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable (k : Type u) [CommRing k] {n : ℕ}

/-- From the rung `r + 1` to the two rungs `r` (met first) and `1`. -/
noncomputable def rungsSplit (L : List ℕ) (A r f : ℕ) (R : List ℕ) : FoamCell k :=
  whisk k (mergeWord L A (r + 1)) (splitWord (L ++ [A]) (r + 1) f)
      (pieceCell k (L ++ [A]) (.cup r 1) (f :: R)) *
    rungsFromDigon k L A r f R

variable {k} {L : List ℕ} {A r f : ℕ} {R : List ℕ}

/-- The labels over the split of the rung `r + 1`. -/
theorem wordAct_splitWord_rungs :
    wordAct (webAct n) (splitWord (L ++ [A]) (r + 1) f)
        (some (eraseZeros (L ++ [A, r + (1 + f)] ++ R))) =
      some (eraseZeros (L ++ [A] ++ [r + 1] ++ f :: R)) :=
  (wordAct_splitWord' (L ++ [A]) (r + 1) f R (by simp [Nat.add_assoc])).trans (by simp)

/-- The splitting is a foam. -/
theorem rungsSplit_mem (h : A + r + 1 ≤ n) (hf : r + 1 + f ≤ n) :
    rungsSplit k L A r f R ∈ foamCells k n (some (eraseZeros (L ++ [A, r + (1 + f)] ++ R)))
      (eRung L A f (r + 1)) (eRung L (A + r) f 1 ++ eRung L A (1 + f) r) :=
  mul_mem_cells (whisk_mem _ _ (pieceCell_cup_mem (L ++ [A]) r 1 (f :: R) (by omega))
      wordAct_splitWord_rungs (by simp [eRung]) (by simp [mergeRight, splitLeft]))
    (rungsFromDigon_mem h hf)

/-- The foam from the digon followed by the one to it is the identity of the digon. -/
theorem rungsFromDigon_mul_rungsToDigon (h : A + r + 1 ≤ n) (hf : r + 1 + f ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, r + (1 + f)] ++ R)))
      (mergeRight L A r 1 ++ splitLeft (L ++ [A]) r 1 f)
      (mergeRight L A r 1 ++ splitLeft (L ++ [A]) r 1 f)
      (rungsFromDigon k L A r f R * rungsToDigon k L A r f R) 1 := by
  have hu : (Vertex.merge A r).input.sum ≤ n := by simp [Vertex.input]; omega
  have hv : (Vertex.split 1 f).input.sum ≤ n := by simp [Vertex.input]; omega
  have hS : wordAct (webAct n) (splitWord (L ++ [A]) r (1 + f))
      (some (eraseZeros (L ++ [A, r + (1 + f)] ++ R))) =
      some (eraseZeros (L ++ A :: r :: (1 + f) :: R)) := by
    simpa using wordAct_splitWord (n := n) (L ++ [A]) r (1 + f) R
  have i₁ := (assoc_mul_coassoc (k := k) (n := n) (L ++ [A]) r 1 f R hf).whisk
    (o := some (eraseZeros (L ++ [A, r + (1 + f)] ++ R))) (mergeRight L A r 1) []
    (by simp [Nat.add_assoc]) (X := mergeRight L A r 1 ++ splitLeft (L ++ [A]) r 1 f)
    (Y := mergeRight L A r 1 ++ splitLeft (L ++ [A]) r 1 f) (by simp) (by simp)
  have i₂ := (mergeAssoc_mul_mergeCoassoc (k := k) (n := n) L A r 1 (f :: R) h).whisk
    (o := some (eraseZeros (L ++ [A, r + (1 + f)] ++ R))) [] (splitRight (L ++ [A]) r 1 f)
    (wordAct_splitRight_rungs.trans (by simp))
    (X := mergeRight L A r 1 ++ splitRight (L ++ [A]) r 1 f)
    (Y := mergeRight L A r 1 ++ splitRight (L ++ [A]) r 1 f) (by simp) (by simp)
  have i₃ := (swapDown_mul_swapUp (k := k) L (.merge A r) [] (.split 1 f) R hu hv).whisk
    (o := some (eraseZeros (L ++ [A, r + (1 + f)] ++ R))) (mergeWord L (A + r) 1)
    (splitWord (L ++ [A]) r (1 + f)) (hS.trans (by simp [Vertex.input]))
    (X := mergeLeft L A r 1 ++ splitRight (L ++ [A]) r 1 f)
    (Y := mergeLeft L A r 1 ++ splitRight (L ++ [A]) r 1 f)
    (by simp [mergeLeft, splitRight, Vertex.input]) (by simp [mergeLeft, splitRight, Vertex.input])
  rw [map_mul, map_one] at i₁ i₂ i₃
  exact mul_three_inverse
    (whisk_mem _ _ (pieceCell_assoc_mem (L ++ [A]) r 1 f R) (by simp [Nat.add_assoc])
      (by simp) (by simp))
    (whisk_mem _ _ (mergeAssoc_mem L A r 1 (f :: R) h) (wordAct_splitRight_rungs.trans (by simp))
      (by simp) (by simp))
    (whisk_mem _ _ (pieceCell_coassoc_mem (L ++ [A]) r 1 f R) (by simp [Nat.add_assoc])
      (by simp) (by simp))
    (whisk_mem _ _ (mergeCoassoc_mem L A r 1 (f :: R) h) (wordAct_splitRight_rungs.trans (by simp))
      (by simp) (by simp)) i₁ i₂ i₃

variable (L A r f R) in
/-- The dot in front on the digon of a rung. -/
noncomputable def rungDigonDot (k : Type u) [CommRing k] : FoamCell k :=
  whisk k (mergeRight L A r 1) (splitLeft (L ++ [A]) r 1 f)
    (pieceCell k (L ++ [A, r]) (.dot 1 0) (f :: R))

/-- The dot in front on the digon of a rung is a foam. -/
theorem rungDigonDot_mem :
    rungDigonDot L A r f R k ∈ foamCells k n (some (eraseZeros (L ++ [A, r + (1 + f)] ++ R)))
      (mergeRight L A r 1 ++ splitLeft (L ++ [A]) r 1 f)
      (mergeRight L A r 1 ++ splitLeft (L ++ [A]) r 1 f) :=
  whisk_mem _ _ (pieceCell_dot_mem (L ++ [A, r]) 1 0 (f :: R))
    (by simpa [Nat.add_assoc] using wordAct_splitLeft (n := n) (L ++ [A]) r 1 f R)
    (by simp) (by simp)

/-- Dots slide from the thin rung to the digon. -/
theorem rungDot_pow_mul_rungsToDigon (h : A + r + 1 ≤ n) (hf : r + 1 + f ≤ n) : ∀ j : ℕ,
    FoamEq k n (some (eraseZeros (L ++ [A, r + (1 + f)] ++ R)))
      (eRung L (A + r) f 1 ++ eRung L A (1 + f) r)
      (mergeRight L A r 1 ++ splitLeft (L ++ [A]) r 1 f)
      (rungDot k L A r f R ^ j * rungsToDigon k L A r f R)
      (rungsToDigon k L A r f R * rungDigonDot L A r f R k ^ j)
  | 0 => by simp [FoamEq.refl]
  | j + 1 => by
    have e₁ := FoamEq.mul_left
      (pow_mem_cells (rungDot_mem (k := k) (L := L) (f := f) (R := R) (A := A) (r := r) (n := n)
        (by omega)) j)
      (rungDot_mul_rungsToDigon (k := k) (L := L) (f := f) (R := R) h hf)
    have e₂ := (rungDot_pow_mul_rungsToDigon h hf j).mul_right
      (rungDigonDot_mem (k := k) (n := n) (L := L) (A := A) (r := r) (f := f) (R := R))
    rw [pow_succ, pow_succ]
    simp only [rungDigonDot, mul_assoc] at e₁ e₂ ⊢
    exact e₁.trans e₂

/-- **A blister of rungs.** Splitting, dots and merging is a blister on the rung `r + 1`. -/
theorem rungsSplit_mul_dots_mul_rungsMerge (h : A + r + 1 ≤ n) (hf : r + 1 + f ≤ n) (l : ℕ) :
    FoamEq k n (some (eraseZeros (L ++ [A, r + (1 + f)] ++ R))) (eRung L A f (r + 1))
      (eRung L A f (r + 1))
      (rungsSplit k L A r f R * rungDot k L A r f R ^ l * rungsMerge k L A r 1 f R)
      (whisk k (mergeWord L A (r + 1)) (splitWord (L ++ [A]) (r + 1) f)
        (blisterFoam (L ++ [A]) r 1 (f :: R)
          (pieceCell k (L ++ [A, r]) (.dot 1 0) (f :: R) ^ l))) := by
  have hcup := whisk_mem (k := k) (mergeWord L A (r + 1)) (splitWord (L ++ [A]) (r + 1) f)
    (pieceCell_cup_mem (k := k) (L ++ [A]) r 1 (f :: R) (n := n) (by omega))
    (wordAct_splitWord_rungs (R := R)) (X := eRung L A f (r + 1))
    (Y := mergeRight L A r 1 ++ splitLeft (L ++ [A]) r 1 f)
    (by simp [eRung]) (by simp [mergeRight, splitLeft])
  have hcap := whisk_mem (k := k) (mergeWord L A (r + 1)) (splitWord (L ++ [A]) (r + 1) f)
    (pieceCell_cap_mem (k := k) (L ++ [A]) r 1 (f :: R) (n := n) (by omega))
    (wordAct_splitWord_rungs (R := R)) (Y := eRung L A f (r + 1))
    (X := mergeRight L A r 1 ++ splitLeft (L ++ [A]) r 1 f)
    (by simp [mergeRight, splitLeft]) (by simp [eRung])
  have hD := pow_mem_cells
    (rungDigonDot_mem (k := k) (n := n) (L := L) (A := A) (r := r) (f := f) (R := R)) l
  have s₁ := (FoamEq.mul_left
    (mul_mem_cells hcup (rungsFromDigon_mem (k := k) (R := R) h hf))
    (rungDot_pow_mul_rungsToDigon (k := k) (R := R) h hf l)).mul_right hcap
  have s₂ := (FoamEq.mul_left hcup
    (rungsFromDigon_mul_rungsToDigon (k := k) (R := R) h hf)).mul_right (mul_mem_cells hD hcap)
  simp only [← rungsToDigon_mul_cap, rungsSplit, rungDigonDot, blisterFoam, map_mul, map_pow,
    mul_one, whisk_whisk, mergeRight, splitLeft, List.append_assoc, List.cons_append,
    List.nil_append, mul_assoc] at s₁ s₂ ⊢
  exact s₁.trans s₂

/-- Splitting, `r` dots and merging is the identity. -/
theorem rungsSplit_mul_dot_mul_rungsMerge (h : A + r + 1 ≤ n) (hf : r + 1 + f ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, r + (1 + f)] ++ R))) (eRung L A f (r + 1))
      (eRung L A f (r + 1))
      (rungsSplit k L A r f R * rungDot k L A r f R ^ r * rungsMerge k L A r 1 f R) 1 := by
  refine (rungsSplit_mul_dots_mul_rungsMerge (k := k) (L := L) (R := R) h hf r).trans ?_
  have e := (blisterFoam_top_front (k := k) (n := n) (L ++ [A]) r (f :: R) (by omega)).whisk
    (o := some (eraseZeros (L ++ [A, r + (1 + f)] ++ R))) (mergeWord L A (r + 1))
    (splitWord (L ++ [A]) (r + 1) f) wordAct_splitWord_rungs
    (X := eRung L A f (r + 1)) (Y := eRung L A f (r + 1)) (by simp [eRung]) (by simp [eRung])
  simpa using e

/-- Splitting, fewer than `r` dots and merging is zero. -/
theorem rungsSplit_mul_dot_lt_mul_rungsMerge (h : A + r + 1 ≤ n) (hf : r + 1 + f ≤ n) {l : ℕ}
    (hl : l < r) :
    FoamEq k n (some (eraseZeros (L ++ [A, r + (1 + f)] ++ R))) (eRung L A f (r + 1))
      (eRung L A f (r + 1))
      (rungsSplit k L A r f R * rungDot k L A r f R ^ l * rungsMerge k L A r 1 f R) 0 := by
  refine (rungsSplit_mul_dots_mul_rungsMerge (k := k) (L := L) (R := R) h hf l).trans ?_
  have e := (blisterFoam_low_front (k := k) (n := n) r (L ++ [A]) (f :: R) l (by omega) hl).whisk
    (o := some (eraseZeros (L ++ [A, r + (1 + f)] ++ R))) (mergeWord L A (r + 1))
    (splitWord (L ++ [A]) (r + 1) f) wordAct_splitWord_rungs
    (X := eRung L A f (r + 1)) (Y := eRung L A f (r + 1)) (by simp [eRung]) (by simp [eRung])
  simpa using e

/-- **The identity of two rungs.** It is a combination of mergings under at most `r` dots on the
rung `1`; the one with `r` dots is followed by the splitting. -/
theorem twoRungs_eq_sum (h : A + r + 1 ≤ n) (hf : r + 1 + f ≤ n) :
    ∃ Z : ℕ → FoamCell k, Z r = rungsSplit k L A r f R ∧
      (∀ j, Z j ∈ foamCells k n (some (eraseZeros (L ++ [A, r + (1 + f)] ++ R)))
        (eRung L A f (r + 1)) (eRung L (A + r) f 1 ++ eRung L A (1 + f) r)) ∧
      FoamEq k n (some (eraseZeros (L ++ [A, r + (1 + f)] ++ R)))
        (eRung L (A + r) f 1 ++ eRung L A (1 + f) r) (eRung L (A + r) f 1 ++ eRung L A (1 + f) r) 1
        (∑ j ∈ Finset.range (r + 1), rungDot k L A r f R ^ j * rungsMerge k L A r 1 f R * Z j) := by
  let o : Option (List ℕ) := some (eraseZeros (L ++ [A, r + (1 + f)] ++ R))
  let D : ℕ → FoamCell k := fun j => facetDecor k (L ++ [A]) r (1 :: f :: R)
    (elemSymm k r ((r - j : ℕ) : ℤ))
  have hP := rungsToDigon_mem (k := k) (L := L) (f := f) (R := R) h hf
  have hQ := rungsFromDigon_mem (k := k) (L := L) (f := f) (R := R) h hf
  have hcap := whisk_mem (k := k) (mergeWord L A (r + 1)) (splitWord (L ++ [A]) (r + 1) f)
    (pieceCell_cap_mem (k := k) (L ++ [A]) r 1 (f :: R) (n := n) (by omega))
    (wordAct_splitWord_rungs (R := R)) (Y := eRung L A f (r + 1))
    (X := mergeRight L A r 1 ++ splitLeft (L ++ [A]) r 1 f)
    (by simp [mergeRight, splitLeft]) (by simp [eRung])
  have hfd : ∀ j, D j ∈ foamCells k n (some (eraseZeros (L ++ [A, r, 1, f] ++ R))) [] [] :=
    fun j => by
      simpa [D] using facetDecor_mem (k := k) (n := n) (L ++ [A]) r (1 :: f :: R)
        (elemSymm k r ((r - j : ℕ) : ℤ))
  have hin : ∀ j, pieceCell k (L ++ [A]) (.cup r 1) (f :: R) *
      whisk k (mergeWord (L ++ [A]) r 1) (splitWord (L ++ [A]) r 1) (D j) ∈
        foamCells k n (some (eraseZeros (L ++ [A] ++ [r + 1] ++ f :: R))) []
          (mergeWord (L ++ [A]) r 1 ++ splitWord (L ++ [A]) r 1) := fun j =>
    mul_mem_cells (pieceCell_cup_mem (L ++ [A]) r 1 (f :: R) (by omega))
      (whisk_mem _ _ (hfd j) ((wordAct_splitWord (L ++ [A]) r 1 (f :: R)).trans (by simp))
        (by simp) (by simp))
  have hZ : ∀ j, ((-1 : k) ^ (r - j)) •
      (whisk k (mergeWord L A (r + 1)) (splitWord (L ++ [A]) (r + 1) f)
        (pieceCell k (L ++ [A]) (.cup r 1) (f :: R) *
          whisk k (mergeWord (L ++ [A]) r 1) (splitWord (L ++ [A]) r 1) (D j)) *
        rungsFromDigon k L A r f R) ∈ foamCells k n o
        (eRung L A f (r + 1)) (eRung L (A + r) f 1 ++ eRung L A (1 + f) r) := fun j =>
    Submodule.smul_mem _ _ (mul_mem_cells (whisk_mem _ _ (hin j) wordAct_splitWord_rungs
      (by simp [eRung]) (by simp [mergeRight, splitLeft])) hQ)
  refine ⟨_, ?_, hZ, ?_⟩
  · simp only [D, Nat.sub_self, pow_zero, one_smul, Nat.cast_zero, rungsSplit, elemSymm, if_true,
      facetDecor_one, map_one, mul_one]
  have eW := ((digon_eq_sum_left (k := k) (n := n) (L := L ++ [A]) (R := f :: R) (r := r)
    (by omega)).whisk (o := o) (mergeWord L A (r + 1)) (splitWord (L ++ [A]) (r + 1) f)
    wordAct_splitWord_rungs
    (X := mergeRight L A r 1 ++ splitLeft (L ++ [A]) r 1 f)
    (Y := mergeRight L A r 1 ++ splitLeft (L ++ [A]) r 1 f) (by simp [mergeRight, splitLeft])
    (by simp [mergeRight, splitLeft]))
  have s₁ := (FoamEq.mul_left hP ((FoamEq.of_eq (map_one _).symm).trans eW)).mul_right hQ
  have s₀ := (rungsToDigon_mul_rungsFromDigon (k := k) (L := L) (R := R) h hf).symm
  rw [mul_one] at s₁
  refine s₀.trans (s₁.trans (.trans (.of_eq ?_) (FoamEq.sum _ fun j _ =>
    ((rungDot_pow_mul_rungsToDigon (k := k) (L := L) (R := R) h hf j).symm.mul_right
      (mul_mem_cells hcap (hZ j))).trans (.of_eq ?_))))
  · rw [map_sum, Finset.mul_sum, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range
      (fun j => rungsToDigon k L A r f R * rungDigonDot L A r f R k ^ j * _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [D, rungDigonDot, map_smul, map_mul, map_pow, whisk_whisk, mergeRight, splitLeft,
      mul_smul_comm, smul_mul_assoc, List.append_assoc, List.cons_append, List.nil_append,
      mul_assoc]
  · rw [← rungsToDigon_mul_cap]
    simp only [mul_assoc]

end FoamCat
