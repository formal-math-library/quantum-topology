/-
The braid relation on `E_i E_{i+1} E_i`.
-/
import Canon.Lemmas.FoamCategories.FoamKLR.Braid.FirstTerm
import Canon.Lemmas.FoamCategories.FoamKLR.Braid.SecondTerm

/-!
# The braid relation on `E_i E_{i+1} E_i`

The composites of three crossings through `E_i E_i E_{i+1}` and through `E_{i+1} E_i E_i` differ
by the identity. Where one of these webs does not exist its composite is left out.

* `FoamCat.braidUp`: both composites exist.
* `FoamCat.braidUp_top`: the upright in the middle carries `n`.
* `FoamCat.braidUp_bottom`: the upright in the middle carries `1`.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ} {L : List ℕ} {A e c : ℕ} {R : List ℕ}

/-- The labels above the lowest split of the normal web. -/
theorem wordAct_normalBase :
    wordAct (webAct n) (splitWord (L ++ [A, e + 1]) 1 c)
        (some (eraseZeros (L ++ [A, e + 1, c + 1] ++ R))) =
      some (eraseZeros ((L ++ [A]) ++ [e + 1, 1] ++ c :: R)) := by
  rw [wordAct_splitWord' (L ++ [A, e + 1]) 1 c R (by simp [add_comm 1 c])]
  simp

/-- The relation `R3KLR1` in the normal web. -/
theorem normal_relation (hA : A + 2 ≤ n) (he : e + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, e + 1, c + 1] ++ R))) (normalWeb L A e c)
      (normalWeb L A e c)
      (whisk k (mergeWord L A 2) (splitWord (L ++ [A, e + 1]) 1 c)
          (tripleFirstA k n (L ++ [A]) e (c :: R)) -
        whisk k (mergeWord L A 2) (splitWord (L ++ [A, e + 1]) 1 c)
          (tripleSecondA k (L ++ [A]) e (c :: R))) 1 := by
  have m₁ := tripleFirstA_mem (k := k) (L := L ++ [A]) (R := c :: R) (e := e)
    (show 2 ≤ n by omega)
  have m₂ : tripleSecondA k (L ++ [A]) e (c :: R) ∈
      foamCells k n (some (eraseZeros ((L ++ [A]) ++ [e + 1, 1] ++ c :: R)))
        (tripleWebA (L ++ [A]) e) (tripleWebA (L ++ [A]) e) := by
    cases e with
    | zero => exact zero_mem _
    | succ f => exact tripleSecondA_mem (by omega)
  have h : FoamEq k n (some (eraseZeros ((L ++ [A]) ++ [e + 1, 1] ++ c :: R)))
      (tripleWebA (L ++ [A]) e) (tripleWebA (L ++ [A]) e)
      (tripleFirstA k n (L ++ [A]) e (c :: R) - tripleSecondA k (L ++ [A]) e (c :: R)) 1 :=
    FoamEq.of_rel_sub (.inl (.inr ⟨fun h0 =>
        Option.some_ne_none _ ((wordAct_tripleWebA (show 2 ≤ n by omega) he).symm.trans h0),
      .inr (.inr (.inr (.inl ⟨L ++ [A], e, c :: R, rfl, rfl, rfl, rfl⟩)))⟩))
      (sub_mem m₁ m₂) (one_mem_cells _ _)
  simpa only [map_sub, map_one] using h.whisk (mergeWord L A 2)
    (splitWord (L ++ [A, e + 1]) 1 c) wordAct_normalBase
    (X := normalWeb L A e c) rfl (Y := normalWeb L A e c) rfl

/-- The braid relation where both composites exist. -/
theorem braidUp {f : ℕ} (hA : A + 2 ≤ n) (hf : f + 3 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, f + 2, c + 1] ++ R))) (braidWeb L A (f + 1) c)
      (braidWeb L A (f + 1) c)
      (braidFirst k L A (f + 1) c R - braidSecond k L A f c R) 1 := by
  obtain ⟨mN, mN'⟩ := toNormal_mem (k := k) (n := n) (L := L) (e := f + 1) (c := c) (R := R) hA
    (by omega)
  have h := (FoamEq.mul_left mN (normal_relation (k := k) (L := L) (e := f + 1) (c := c) (R := R)
    hA (by omega))).mul_right mN'
  have s := (braidFirst_eq (k := k) (L := L) (e := f + 1) (c := c) (R := R) hA (by omega)).sub
    (braidSecond_eq (k := k) (L := L) (c := c) (R := R) hA (by omega))
  simp only [mul_sub, sub_mul, mul_one] at h
  exact s.trans (h.trans (toNormal_mul_fromNormal hA (by omega)))

/-- The braid relation where the middle upright carries `n`. -/
theorem braidUp_top {f : ℕ} (hA : A + 2 ≤ n) (hf : f + 2 = n) :
    FoamEq k n (some (eraseZeros (L ++ [A, f + 2, c + 1] ++ R))) (braidWeb L A (f + 1) c)
      (braidWeb L A (f + 1) c) (braidSecond k L A f c R) (-1) := by
  obtain ⟨mN, mN'⟩ := toNormal_mem (k := k) (n := n) (L := L) (e := f + 1) (c := c) (R := R) hA
    (by omega)
  have h := (FoamEq.mul_left mN (normal_relation (k := k) (L := L) (e := f + 1) (c := c) (R := R)
    hA (by omega))).mul_right mN'
  rw [tripleFirstA, if_neg (by omega)] at h
  simp only [map_zero, zero_sub, mul_neg, neg_mul, mul_one] at h
  have hb := braidSecond_eq (k := k) (L := L) (c := c) (R := R) hA (by omega : f + 2 ≤ n)
  have s := (h.trans (toNormal_mul_fromNormal hA (by omega))).smul (-1 : k)
  simp only [neg_smul, one_smul, neg_neg] at s
  exact hb.trans s

/-- The braid relation where the middle upright carries `1`. -/
theorem braidUp_bottom (hA : A + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, 1, c + 1] ++ R))) (braidWeb L A 0 c)
      (braidWeb L A 0 c) (braidFirst k L A 0 c R) 1 := by
  obtain ⟨mN, mN'⟩ := toNormal_mem (k := k) (n := n) (L := L) (e := 0) (c := c) (R := R) hA
    (by omega)
  have h := (FoamEq.mul_left mN (normal_relation (k := k) (L := L) (e := 0) (c := c) (R := R)
    hA (by omega))).mul_right mN'
  rw [show tripleSecondA k (L ++ [A]) 0 (c :: R) = 0 from rfl] at h
  simp only [map_zero, sub_zero, mul_one] at h
  have hb := braidFirst_eq (k := k) (L := L) (e := 0) (c := c) (R := R) hA (by omega)
  exact hb.trans (h.trans (toNormal_mul_fromNormal hA (by omega)))

end FoamCat
