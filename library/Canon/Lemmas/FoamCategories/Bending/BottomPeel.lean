/-
The bottom rung of a thick rung.
-/
import Canon.Lemmas.FoamCategories.Bending.RungPass
import Canon.Lemmas.FoamCategories.Bending.DigonSeam

/-!
# The bottom rung of a thick rung

* `FoamCat.thickMerge_bottom`: merging may take the lowest rung last.
* `FoamCat.rungsMerge_empty`: with nothing to the left and right, merging a rung `1` with a
  thick one is the cap of their digon.
* `FoamCat.eq_zero_of_dots_cap`: a foam into a digon `1`, `r` is zero if it dies under every
  `j ≤ r` dots on the edge `1` and the cap.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ} {L : List ℕ} {A : ℕ} {R : List ℕ}

/-- A ladder, by its lowest rung. -/
theorem ladder_bottom : ∀ (r f : ℕ),
    ladder L A (r + 1) f = ladder L (A + 1) r f ++ eRung L A (r + f) 1
  | 0, f => by simp [ladder]
  | r + 1, f => by
    rw [ladder, ladder_bottom r (1 + f), ladder, Nat.add_right_comm A 1 r, Nat.add_assoc A r 1,
      Nat.add_assoc r 1 f, List.append_assoc]

/-- The labels over the lowest rung. -/
theorem wordAct_bottom_rung {r f : ℕ} (hA : A + 1 ≤ n) :
    wordAct (webAct n) (eRung L A (r + f) 1) (ladderLabels L A (r + 1) f R) =
      ladderLabels L (A + 1) r f R := by
  rw [ladderLabels, show r + 1 + f = 1 + (r + f) by omega, wordAct_eRung L A (r + f) 1 R hA]
  rfl

/-- A foam on the upper rungs is a foam on all. -/
theorem over_bottom_mem {r f : ℕ} (hA : A + 1 ≤ n) {y z : List WebStep} {m : FoamCell k}
    (hm : m ∈ foamCells k n (ladderLabels L (A + 1) r f R) y z) :
    whisk k [] (eRung L A (r + f) 1) m ∈ foamCells k n (ladderLabels L A (r + 1) f R)
      (y ++ eRung L A (r + f) 1) (z ++ eRung L A (r + f) 1) :=
  whisk_mem _ _ hm (wordAct_bottom_rung hA) rfl rfl

/-- **Merging by the lowest rung last.** -/
theorem thickMerge_bottom : ∀ {r f : ℕ}, A + (r + 2) ≤ n → r + 2 + f ≤ n →
    FoamEq k n (ladderLabels L A (r + 2) f R) (ladder L A (r + 2) f) (eRung L A f (r + 2))
      (thickMerge k L A R (r + 2) f)
      (whisk k [] (eRung L A (r + 1 + f) 1) (thickMerge k L (A + 1) R (r + 1) f) *
        rungsMerge k L A 1 (r + 1) f R)
  | 0, f, _, _ => .of_eq (by simp [thickMerge])
  | r + 1, f, hA, hf => by
    let top := eRung L (A + (r + 2)) f 1
    let bot := eRung L A (r + 1 + (1 + f)) 1
    have ih := (thickMerge_bottom (r := r) (f := 1 + f) (by omega) (by omega)).under_top
    have hm : rungsMerge k L A (r + 2) 1 f R ∈ foamCells k n (ladderLabels L A (r + 3) f R)
        (top ++ eRung L A (1 + f) (r + 2)) (eRung L A f (r + 3)) :=
      rungsMerge_mem' (r := r + 2) (by omega) hf
    have e₁ := ih.mul_right hm
    have hM : whisk k [] bot (whisk k top [] (thickMerge k L (A + 1) R (r + 1) (1 + f))) ∈
        foamCells k n (ladderLabels L A (r + 3) f R) (ladder L A (r + 3) f)
          (top ++ (eRung L (A + 1) (1 + f) (r + 1) ++ bot)) := by
      have h := over_bottom_mem (A := A) (r := r + 2) (f := f) (by omega)
        (under_top_mem (r := r + 1) (f := f) (thickMerge_mem (k := k) (n := n) (L := L)
          (A := A + 1) (R := R) (r := r + 1) (f := 1 + f) (by omega) (by omega)))
      rw [show A + 1 + (r + 1) = A + (r + 2) by omega,
        show r + 2 + f = r + 1 + (1 + f) by omega] at h
      rw [ladder_bottom, ladder, show A + 1 + (r + 1) = A + (r + 2) by omega,
        show r + 2 + f = r + 1 + (1 + f) by omega]
      simpa [top, bot] using h
    have e := rungsMerge_assoc (k := k) (n := n) L A 1 (r + 1) 1 f R (by omega) (by omega)
    rw [show 1 + (r + 1 + (1 + f)) = r + 3 + f by omega, show A + (1 + (r + 1)) = A + (r + 2) by
        omega, show 1 + (r + 1 + 1) = r + 3 by omega, show 1 + (r + 1) = r + 2 by omega,
      show L ++ A :: (r + 3 + f) :: R = L ++ [A, r + 3 + f] ++ R by simp, ← ladderLabels] at e
    have e₂ := FoamEq.mul_left hM e
    simp only [thickMerge, top, bot, map_mul, whisk_whisk, List.append_nil, List.nil_append,
      mul_assoc, show A + 1 + (r + 1) = A + (r + 2) by omega, show r + 2 + f = r + 1 + (1 + f) by
        omega, show r + 1 + 1 = r + 2 from rfl] at e₁ e₂ ⊢
    exact e₁.trans e₂

/-- With nothing to the left and to the right, merging a rung `1` with a thick one is the cap
of their digon. -/
theorem rungsMerge_empty (g : ℕ) (h : 1 + g ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [1 + g] ++ R)))
      (mergeWord L 1 g ++ splitWord L 1 g) [] (rungsMerge k L 0 1 g 0 R)
      (pieceCell k L (.cap 1 g) R) := by
  have e := rungsMerge_zero (k := k) (n := n) L 1 g 0 R (by omega)
  have u : ∀ P, pieceCell k L (.coassoc 1 g 0) P = 1 := fun P => by
    simp [pieceCell, FoamPiece.labels]
  have u' : pieceCell k L (.cap 1 g) (0 :: R) = pieceCell k L (.cap 1 g) R := by
    simp [pieceCell, eraseZeros]
  simpa [digonSeam, eRung, splitWord_eq_nil, whisk_nil, u, u'] using e

/-- A dot on a rung out of an empty upright is a dot behind its digon. -/
theorem dotFoam_zero (g : ℕ) :
    dotFoam k L 0 g R = whisk k [] (splitWord L 1 g) (pieceCell k L (.dot 1 0) (g :: R)) := by
  simp [dotFoam, placed, mergeWord_eq_nil, splitWord, pieceCell, eraseZeros]

/-- **A test for zero.** A foam into the digon `1`, `r` that dies under `j ≤ r` dots on the edge
`1` and the cap is zero. -/
theorem eq_zero_of_dots_cap {r : ℕ} (h : 1 + r ≤ n) {x : List WebStep} {D : FoamCell k}
    (hD : D ∈ foamCells k n (some (eraseZeros (L ++ [1 + r] ++ R))) x
      (mergeWord L 1 r ++ splitWord L 1 r))
    (hkill : ∀ j ≤ r, FoamEq k n (some (eraseZeros (L ++ [1 + r] ++ R))) x []
      (D * (whisk k (mergeWord L 1 r) (splitWord L 1 r)
          (pieceCell k L (.dot 1 0) (r :: R) ^ j) * pieceCell k L (.cap 1 r) R)) 0) :
    FoamEq k n (some (eraseZeros (L ++ [1 + r] ++ R))) x (mergeWord L 1 r ++ splitWord L 1 r)
      D 0 := by
  let o := some (eraseZeros (L ++ [1 + r] ++ R))
  let dot := pieceCell k L (.dot 1 0) (r :: R)
  let W : FoamCell k →ₐ[k] FoamCell k := whisk k (mergeWord L 1 r) (splitWord L 1 r)
  let u : ℕ → FoamCell k := fun m =>
    W (facetDecor k (L ++ [1]) r R (elemSymm k r (m : ℤ))) * pieceCell k L (.cap 1 r) R
  have hdot : dot ∈ foamCells k n (some (eraseZeros (L ++ [1, r] ++ R))) [] [] := by
    simpa [dot] using pieceCell_dot_mem (k := k) (n := n) L 1 0 (r :: R)
  have hW : ∀ {p}, p ∈ foamCells k n (some (eraseZeros (L ++ [1, r] ++ R))) [] [] →
      W p ∈ foamCells k n o (mergeWord L 1 r ++ splitWord L 1 r)
        (mergeWord L 1 r ++ splitWord L 1 r) := fun hp =>
    whisk_mem _ _ hp (wordAct_splitWord L 1 r R) (by simp) (by simp)
  have hcap := pieceCell_cap_mem (k := k) (n := n) L 1 r R h
  have hcup := pieceCell_cup_mem (k := k) (n := n) L 1 r R h
  have hu : ∀ m, u m ∈ foamCells k n o (mergeWord L 1 r ++ splitWord L 1 r) [] := fun m => by
    refine mul_mem_cells (hW ?_) hcap
    have hf := facetDecor_mem (k := k) (n := n) (L ++ [1]) r R (elemSymm k r (m : ℤ))
    rwa [show L ++ [1] ++ [r] ++ R = L ++ [1, r] ++ R by simp] at hf
  have hv : ∀ m, pieceCell k L (.cup 1 r) R * W (dot ^ m) ∈
      foamCells k n o [] (mergeWord L 1 r ++ splitWord L 1 r) := fun m =>
    mul_mem_cells hcup (hW (pow_mem_cells hdot m))
  have hsum : FoamEq k n o (mergeWord L 1 r ++ splitWord L 1 r)
      (mergeWord L 1 r ++ splitWord L 1 r) 1
      (∑ m : Fin (r + 1), ((-1 : k) ^ (r - (m : ℕ))) •
        (u m * (pieceCell k L (.cup 1 r) R * W (dot ^ (r - (m : ℕ)))))) := by
    simpa [u, W, dot, o, mul_assoc] using digon_eq_sum_right (k := k) (n := n) (L := L) (R := R) h
  have hb : ∀ p, pieceCell k L (.cup 1 r) R * W (dot ^ p) * pieceCell k L (.cap 1 r) R =
      blisterFoam L 1 r R (dot ^ p) := fun p => rfl
  have hDu : ∀ j ≤ r, FoamEq k n o x [] (D * u j) 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      have hp := mul_mem_cells (hW (pow_mem_cells hdot j)) hcap
      have e₁ := FoamEq.mul_left hD (hsum.mul_right hp)
      have key : ∀ m : Fin (r + 1), FoamEq k n o x []
          (D * (u m * (pieceCell k L (.cup 1 r) R * W (dot ^ (r - (m : ℕ)))) *
            (W (dot ^ j) * pieceCell k L (.cap 1 r) R)))
          (if (m : ℕ) = j then (-1 : k) ^ r • (D * u j) else 0) := by
        intro m
        have hm := Nat.le_of_lt_succ m.2
        have e : D * (u m * (pieceCell k L (.cup 1 r) R * W (dot ^ (r - (m : ℕ)))) *
            (W (dot ^ j) * pieceCell k L (.cap 1 r) R)) =
            D * u m * blisterFoam L 1 r R (dot ^ (r - (m : ℕ) + j)) := by
          rw [← hb, pow_add, map_mul]
          simp only [mul_assoc]
        rw [e]
        split_ifs with hmj
        · subst hmj
          rw [Nat.sub_add_cancel hm]
          have := FoamEq.mul_left (mul_mem_cells hD (hu m)) (blister_top_right (k := k) (n := n)
            (L := L) (R := R) h)
          rw [mul_smul_comm, mul_one] at this
          exact this
        · rcases Nat.lt_or_gt_of_ne hmj with hlt | hgt
          · have hbl := blisterFoam_mem (L := L) (R := R) h
              (pow_mem_cells hdot (r - (m : ℕ) + j))
            simpa using (ih m hlt hm).mul_right hbl
          · have := FoamEq.mul_left (mul_mem_cells hD (hu m)) (blisterFoam_low_back (k := k)
              (n := n) L r R (r - (m : ℕ) + j) h (by omega))
            simpa [dot, o] using this
      have e₂ := FoamEq.sum (Finset.univ : Finset (Fin (r + 1)))
        fun m _ => (key m).smul ((-1 : k) ^ (r - (m : ℕ)))
      rw [Finset.sum_eq_single (⟨j, by omega⟩ : Fin (r + 1))
        (f := fun m : Fin (r + 1) => (-1 : k) ^ (r - (m : ℕ)) •
          if (m : ℕ) = j then (-1 : k) ^ r • (D * u j) else 0)
        (fun m _ hm => by rw [if_neg fun e => hm (Fin.ext e), smul_zero])
        (fun hn => absurd (Finset.mem_univ _) hn), if_pos rfl, smul_smul] at e₂
      simp only [one_mul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm] at e₁
      have e₃ := (e₁.trans e₂).symm.trans (hkill j hj)
      have e₄ := e₃.smul ((-1 : k) ^ r * (-1) ^ (r - j))
      rwa [smul_smul, smul_zero, show (-1 : k) ^ r * (-1) ^ (r - j) * ((-1) ^ (r - j) * (-1) ^ r) =
        ((-1) ^ r * (-1) ^ r) * ((-1) ^ (r - j) * (-1) ^ (r - j)) by ring,
        ← mul_pow, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_pow, mul_one, one_smul] at e₄
  have e₁ := FoamEq.mul_left hD hsum
  have e₂ := FoamEq.sum (Finset.univ : Finset (Fin (r + 1))) fun m _ =>
    ((hDu m (Nat.le_of_lt_succ m.2)).mul_right (hv (r - (m : ℕ)))).smul ((-1 : k) ^ (r - (m : ℕ)))
  simp only [mul_one, Finset.mul_sum, mul_smul_comm, zero_mul, smul_zero,
    Finset.sum_const_zero, ← mul_assoc] at e₁ e₂ ⊢
  exact e₁.trans e₂

end FoamCat
