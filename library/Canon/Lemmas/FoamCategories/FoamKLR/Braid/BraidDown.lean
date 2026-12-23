/-
The braid relation on `E_{i+1} E_i E_{i+1}`.
-/
import Canon.Lemmas.FoamCategories.FoamKLR.Braid.FirstTermDown
import Canon.Lemmas.FoamCategories.FoamKLR.Braid.SecondTermDown

/-!
# The braid relation on `E_{i+1} E_i E_{i+1}`

The composites of three crossings through `E_i E_{i+1} E_{i+1}` and through
`E_{i+1} E_{i+1} E_i` differ by the identity. Where one of these webs does not exist its
composite is left out.

* `FoamCat.tripleFirstB_mem`, `FoamCat.tripleSecondB_mem`: the terms of `R3KLR2` are foams.
* `FoamCat.braidDown`: both composites exist.
* `FoamCat.braidDown_top`: the upright in the middle carries `n - 1`.
* `FoamCat.braidDown_bottom`: the upright in the middle carries `0`.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The web of the relation `R3KLR2` on the points `e`, `2`. -/
def tripleWebB (L : List ℕ) (e : ℕ) : List WebStep :=
  mergeWord (L ++ [1]) e 1 ++ splitWord L 1 e ++ mergeWord L e 1 ++ splitWord (L ++ [e]) 1 1

/-- The web of `R3KLR2` exists when its merges do. -/
theorem wordAct_tripleWebB {L : List ℕ} {e : ℕ} {R : List ℕ} (he : e + 1 ≤ n) :
    wordAct (webAct n) (tripleWebB L e) (some (eraseZeros (L ++ [e, 2] ++ R))) =
      some (eraseZeros (L ++ [1, e + 1] ++ R)) := by
  rw [tripleWebB, wordAct_append, wordAct_splitWord' (L ++ [e]) 1 1 R (by simp), wordAct_append,
    wordAct_mergeWord' L e 1 (1 :: R) (by simp) he, wordAct_append,
    wordAct_splitWord' L 1 e (1 :: R) (by simp [add_comm 1 e]),
    wordAct_mergeWord' (L ++ [1]) e 1 R (by simp) he]
  simp

/-- The first term of `R3KLR2` is a foam. -/
theorem tripleFirstB_mem {L : List ℕ} {e : ℕ} {R : List ℕ} :
    tripleFirstB k n L e R ∈ foamCells k n (some (eraseZeros (L ++ [e, 2] ++ R)))
      (tripleWebB L e) (tripleWebB L e) := by
  rw [tripleFirstB]
  split_ifs with he
  swap
  · exact zero_mem _
  have w₀ : wordAct (webAct n) (splitWord (L ++ [e]) 1 1)
      (some (eraseZeros (L ++ [e, 2] ++ R))) = some (eraseZeros (L ++ [e, 1, 1] ++ R)) := by
    rw [wordAct_splitWord' (L ++ [e]) 1 1 R (by simp)]
    simp
  have w₁ : wordAct (webAct n) (mergeWord L e 1 ++ splitWord (L ++ [e]) 1 1)
      (some (eraseZeros (L ++ [e, 2] ++ R))) = some (eraseZeros (L ++ [1 + e, 1] ++ R)) := by
    rw [wordAct_append, w₀, wordAct_mergeWord' L e 1 (1 :: R) (by simp) (by omega)]
    simp [add_comm 1 e]
  refine mul_mem_cells (y := squareI L 1 1 e ++ (mergeWord L e 1 ++ splitWord (L ++ [e]) 1 1))
    (mul_mem_cells (y := splitWord L 1 (e + 1) ++ mergeWord L e 2 ++ mergeWord (L ++ [e]) 1 1 ++
        splitWord (L ++ [e]) 1 1)
      (mul_mem_cells (y := splitWord L 1 (e + 1) ++ mergeWord L e 2)
        (mul_mem_cells (y := splitWord L 1 (e + 1) ++ mergeWord L e 2 ++
            mergeWord (L ++ [e]) 1 1 ++ splitWord (L ++ [e]) 1 1)
          (mul_mem_cells (y := squareI L 1 1 e ++ (mergeWord L e 1 ++ splitWord (L ++ [e]) 1 1))
            ?_ ?_) ?_) ?_) ?_) ?_
  · exact whisk_mem _ _ (squareToI_mem L 1 1 e R (by omega)) w₁
      (by simp [tripleWebB, squareN]) (by simp)
  · exact whisk_mem _ _ (mergeCoassoc_mem L e 1 1 R (by omega)) w₀
      (by simp [mergeLeft, squareI, add_comm 1 e]) (by simp [mergeRight])
  · exact placed_mem _ _ (pieceCell_cap_mem (L ++ [e]) 1 1 R (by omega)) (by simp) (by simp)
      (by simp)
  · exact placed_mem _ _ (pieceCell_cup_mem (L ++ [e]) 1 1 R (by omega)) (by simp) (by simp)
      (by simp)
  · exact whisk_mem _ _ (mergeAssoc_mem L e 1 1 R (by omega)) w₀ (by simp [mergeRight])
      (by simp [mergeLeft, squareI, add_comm 1 e])
  · exact whisk_mem _ _ (squareToN_mem L 1 1 e R (by omega)) w₁ (by simp)
      (by simp [tripleWebB, squareN])

/-- The second term of `R3KLR2` is a foam. -/
theorem tripleSecondB_mem {L : List ℕ} {f : ℕ} {R : List ℕ} (hf : f + 2 ≤ n) :
    tripleSecondB k L (f + 1) R ∈ foamCells k n (some (eraseZeros (L ++ [f + 1, 2] ++ R)))
      (tripleWebB L (f + 1)) (tripleWebB L (f + 1)) := by
  obtain ⟨hM, hM'⟩ := tripleMiddle_mem (k := k) (n := n) (L := L) (R := R) hf
  have w₀ : wordAct (webAct n) (splitWord (L ++ [f + 1]) 1 1)
      (some (eraseZeros (L ++ [f + 1, 2] ++ R))) =
      some (eraseZeros (L ++ [1 + f, 1] ++ 1 :: R)) := by
    rw [wordAct_splitWord' (L ++ [f + 1]) 1 1 R (by simp)]
    simp [add_comm 1 f]
  have w₁ : wordAct (webAct n) (splitWord L 1 f) (some (eraseZeros (L ++ [f + 1, 2] ++ R))) =
      some (eraseZeros (L ++ [1, f] ++ [1 + 1] ++ R)) := by
    rw [wordAct_splitWord' L 1 f (2 :: R) (by simp [add_comm 1 f])]
    simp
  have m₁ := whisk_mem (mergeWord (L ++ [1]) (f + 1) 1) (splitWord (L ++ [f + 1]) 1 1)
    (squareToN_mem (k := k) (n := n) L 1 1 f (1 :: R) (by omega)) w₀ rfl rfl
  have m₈ := whisk_mem (mergeWord (L ++ [1]) (f + 1) 1) (splitWord (L ++ [f + 1]) 1 1)
    (squareToI_mem (k := k) (n := n) L 1 1 f (1 :: R) (by omega)) w₀ rfl rfl
  have m₄ := whisk_mem (mergeWord (L ++ [1]) f 2) (splitWord L 1 f)
    (mul_mem_cells (pieceCell_cap_mem (k := k) (n := n) (L ++ [1, f]) 1 1 R (by omega))
      (pieceCell_cup_mem (k := k) (n := n) (L ++ [1, f]) 1 1 R (by omega)))
    (o := some (eraseZeros (L ++ [f + 1, 2] ++ R))) w₁ rfl rfl
  simp only [tripleSecondB, tripleMiddle, tripleMiddleBack, tripleWebB, squareI, squareN, placed,
    map_mul, List.append_assoc, List.cons_append, List.nil_append, add_comm 1 f, mul_assoc]
    at hM hM' m₁ m₈ m₄ ⊢
  have h := mul_mem_cells m₁ (mul_mem_cells hM (mul_mem_cells m₄ (mul_mem_cells hM' m₈)))
  simp only [mul_assoc] at h
  exact h

variable {L : List ℕ} {A e c : ℕ} {R : List ℕ}

/-- The relation `R3KLR2` in the normal web. -/
theorem normalDown_relation (he : e + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, e, c + 2] ++ R))) (normalWebDown L A e c)
      (normalWebDown L A e c)
      (whisk k (mergeWord L A 1) (splitWord (L ++ [A, e]) 2 c)
          (tripleFirstB k n (L ++ [A]) e (c :: R)) -
        whisk k (mergeWord L A 1) (splitWord (L ++ [A, e]) 2 c)
          (tripleSecondB k (L ++ [A]) e (c :: R))) 1 := by
  have m₁ := tripleFirstB_mem (k := k) (n := n) (L := L ++ [A]) (e := e) (R := c :: R)
  have m₂ : tripleSecondB k (L ++ [A]) e (c :: R) ∈
      foamCells k n (some (eraseZeros ((L ++ [A]) ++ [e, 2] ++ c :: R)))
        (tripleWebB (L ++ [A]) e) (tripleWebB (L ++ [A]) e) := by
    cases e with
    | zero => exact zero_mem _
    | succ f => exact tripleSecondB_mem (by omega)
  have h : FoamEq k n (some (eraseZeros ((L ++ [A]) ++ [e, 2] ++ c :: R)))
      (tripleWebB (L ++ [A]) e) (tripleWebB (L ++ [A]) e)
      (tripleFirstB k n (L ++ [A]) e (c :: R) - tripleSecondB k (L ++ [A]) e (c :: R)) 1 :=
    FoamEq.of_rel_sub (.inl (.inr ⟨fun h0 => Option.some_ne_none _ ((wordAct_tripleWebB he).symm.trans h0),
      .inr (.inr (.inr (.inr ⟨L ++ [A], e, c :: R, rfl, rfl, rfl, rfl⟩)))⟩))
      (sub_mem m₁ m₂) (one_mem_cells _ _)
  have w : wordAct (webAct n) (splitWord (L ++ [A, e]) 2 c)
      (some (eraseZeros (L ++ [A, e, c + 2] ++ R))) =
      some (eraseZeros ((L ++ [A]) ++ [e, 2] ++ c :: R)) := by
    rw [wordAct_splitWord' (L ++ [A, e]) 2 c R (by simp [add_comm 2 c])]
    simp
  simpa only [map_sub, map_one] using h.whisk (mergeWord L A 1) (splitWord (L ++ [A, e]) 2 c) w
    (X := normalWebDown L A e c) rfl (Y := normalWebDown L A e c) rfl

/-- The braid relation where both composites exist. -/
theorem braidDown {f : ℕ} (hA : A + 1 ≤ n) (hf : f + 3 ≤ n) (hc : c + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))) (braidWebDown L A (f + 1) c)
      (braidWebDown L A (f + 1) c)
      (braidFirstDown k L A (f + 1) c R - braidSecondDown k L A f c R) 1 := by
  obtain ⟨mN, mN'⟩ := toNormalDown_mem (k := k) (n := n) (L := L) (e := f + 1) (c := c) (R := R) hA
    (by omega)
  have h := (FoamEq.mul_left mN (normalDown_relation (k := k) (L := L) (A := A) (e := f + 1)
    (c := c) (R := R) (by omega))).mul_right mN'
  have s := (braidFirstDown_eq (k := k) (L := L) (e := f + 1) (c := c) (R := R) hA (by omega)).sub
    (braidSecondDown_eq (k := k) (L := L) (R := R) hA (show f + 2 ≤ n by omega) hc)
  simp only [mul_sub, sub_mul, mul_one] at h
  exact s.trans (h.trans (toNormalDown_mul_fromNormalDown hA (by omega) hc))

/-- The braid relation where the middle upright carries `n - 1`. -/
theorem braidDown_top {f : ℕ} (hA : A + 1 ≤ n) (hf : f + 2 = n) (hc : c + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))) (braidWebDown L A (f + 1) c)
      (braidWebDown L A (f + 1) c) (braidSecondDown k L A f c R) (-1) := by
  obtain ⟨mN, mN'⟩ := toNormalDown_mem (k := k) (n := n) (L := L) (e := f + 1) (c := c) (R := R) hA
    (by omega)
  have h := (FoamEq.mul_left mN (normalDown_relation (k := k) (L := L) (A := A) (e := f + 1)
    (c := c) (R := R) (by omega))).mul_right mN'
  rw [tripleFirstB, if_neg (by omega)] at h
  simp only [map_zero, zero_sub, mul_neg, neg_mul, mul_one] at h
  have hb := braidSecondDown_eq (k := k) (L := L) (R := R) hA (show f + 2 ≤ n by omega) hc
  have s := (h.trans (toNormalDown_mul_fromNormalDown hA (by omega) hc)).smul (-1 : k)
  simp only [neg_smul, one_smul, neg_neg] at s
  exact hb.trans s

/-- The braid relation where the middle upright carries `0`. -/
theorem braidDown_bottom (hA : A + 1 ≤ n) (hn : 2 ≤ n) (hc : c + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, 0, c + 2] ++ R))) (braidWebDown L A 0 c)
      (braidWebDown L A 0 c) (braidFirstDown k L A 0 c R) 1 := by
  obtain ⟨mN, mN'⟩ := toNormalDown_mem (k := k) (n := n) (L := L) (e := 0) (c := c) (R := R) hA
    (by omega)
  have h := (FoamEq.mul_left mN (normalDown_relation (k := k) (L := L) (A := A) (e := 0) (c := c)
    (R := R) (by omega))).mul_right mN'
  rw [show tripleSecondB k (L ++ [A]) 0 (c :: R) = 0 from rfl] at h
  simp only [map_zero, sub_zero, mul_one] at h
  have hb := braidFirstDown_eq (k := k) (L := L) (e := 0) (c := c) (R := R) hA
    (by omega : 0 + 2 ≤ n)
  exact hb.trans (h.trans (toNormalDown_mul_fromNormalDown hA (by omega) hc))

end FoamCat
