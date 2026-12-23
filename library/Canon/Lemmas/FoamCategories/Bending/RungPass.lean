/-
A rung of label `1` passing a block of such rungs.
-/
import Canon.Lemmas.FoamCategories.Bending.ThickRung
import Canon.Lemmas.FoamCategories.FoamKLR.SameColour.NilHecke

/-!
# A rung passing a block

* `FoamCat.split_topCross_merge`: a crossing between a splitting and a merging is a merging
  followed by a splitting.
* `FoamCat.passUp`, `FoamCat.passDown`: the crossings of one rung with all of a block.
* `FoamCat.passUp_mul_thickMerge`, `FoamCat.thickSplit_mul_passDown`: on the thick rung they are
  merging and splitting.
* `FoamCat.longCross`, `FoamCat.thickMerge_mul_thickSplit`: merging followed by splitting is the
  product of crossings along a longest word.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ} {L : List ℕ} {A : ℕ} {R : List ℕ}

/-- A foam with a slide slides past powers. -/
theorem FoamEq.pow_slide {o : Option (List ℕ)} {x : List WebStep} {t d d' : FoamCell k}
    (hd : d ∈ foamCells k n o x x) (hd' : d' ∈ foamCells k n o x x)
    (h : FoamEq k n o x x (t * d) (d' * t + 1)) : ∀ j : ℕ,
    FoamEq k n o x x (t * d ^ j)
      (d' ^ j * t + ∑ i ∈ Finset.range j, d' ^ i * d ^ (j - 1 - i))
  | 0 => by simp [FoamEq.refl]
  | j + 1 => by
    have e₁ := (FoamEq.pow_slide hd hd' h j).mul_right hd
    have e₂ := (FoamEq.mul_left (pow_mem_cells hd' j) h).add
      (FoamEq.refl (k := k) (n := n) (o := o) (x := x) (y := x)
        (∑ i ∈ Finset.range j, d' ^ i * d ^ (j - i)))
    have hs : (∑ i ∈ Finset.range j, d' ^ i * d ^ (j - 1 - i)) * d =
        ∑ i ∈ Finset.range j, d' ^ i * d ^ (j - i) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [mul_assoc, ← pow_succ,
        show j - 1 - i + 1 = j - i by have := Finset.mem_range.1 hi; omega]
    rw [add_mul, hs, mul_assoc, ← pow_succ, mul_assoc] at e₁
    refine e₁.trans (e₂.trans (.of_eq ?_))
    rw [Finset.sum_range_succ, mul_add, mul_one, ← mul_assoc, ← pow_succ,
      show j + 1 - 1 = j from rfl, Nat.sub_self, pow_zero, mul_one]
    abel

/-- The upper of two crossing rungs, its dot. -/
theorem eeLastDot_eq (r f : ℕ) :
    whisk k [] (eRung L A (1 + (1 + f)) (r + 1)) (eeLastDot k L (A + (r + 1)) f R) =
      whisk k [] (eRung L (A + (r + 1)) (1 + f) 1 ++ eRung L A (1 + (1 + f)) (r + 1))
        (dotFoam k L (A + (r + 2)) f R) := by
  simp [eeLastDot, dotFoam, placed, whisk_whisk, Nat.add_assoc]

/-- The lower of two crossing rungs, its dot. -/
theorem eeFirstDot_eq (r f : ℕ) :
    whisk k [] (eRung L A (1 + (1 + f)) (r + 1)) (eeFirstDot k L (A + (r + 1)) f R) =
      whisk k (eRung L (A + (r + 2)) f 1) [] (rungDot k L A (r + 1) (1 + f) R) := by
  simp [eeFirstDot, rungDot, placed, whisk_whisk, Nat.add_assoc]

/-- The rungs `1` and `r + 1` over a rung. -/
theorem rungs_mem {r f : ℕ} {m : FoamCell k} {y z : List WebStep}
    (hm : m ∈ foamCells k n (some (eraseZeros (L ++ [A, r + (1 + f)] ++ R))) y z) :
    m ∈ foamCells k n (ladderLabels L A (r + 1) f R) y z := by
  rwa [ladderLabels_succ]

/-- Merging a rung `1` onto a rung `r`. -/
theorem rungsMerge_mem' {r f : ℕ} (hA : A + r + 1 ≤ n) (hf : r + 1 + f ≤ n) :
    rungsMerge k L A r 1 f R ∈ foamCells k n (ladderLabels L A (r + 1) f R)
      (eRung L (A + r) f 1 ++ eRung L A (1 + f) r) (eRung L A f (r + 1)) :=
  rungsMerge_mem hA hf

/-- **A crossing between a splitting and a merging.** It is a merging and a splitting. -/
theorem split_topCross_merge {r f : ℕ} (hA : A + (r + 3) ≤ n) (hf : r + 3 + f ≤ n) :
    FoamEq k n (ladderLabels L A (r + 3) f R)
      (eRung L (A + (r + 2)) f 1 ++ eRung L A (1 + f) (r + 2))
      (eRung L (A + (r + 2)) f 1 ++ eRung L A (1 + f) (r + 2))
      (whisk k (eRung L (A + (r + 2)) f 1) [] (rungsSplit k L A (r + 1) (1 + f) R) *
        whisk k [] (eRung L A (1 + (1 + f)) (r + 1)) (eeCrossing k L (A + (r + 1)) f R) *
        whisk k (eRung L (A + (r + 2)) f 1) [] (rungsMerge k L A (r + 1) 1 (1 + f) R))
      (rungsMerge k L A (r + 2) 1 f R * rungsSplit k L A (r + 2) f R) := by
  let o := ladderLabels L A (r + 3) f R
  let low := eRung L A (1 + (1 + f)) (r + 1)
  let top := eRung L (A + (r + 2)) f 1
  let mid := eRung L (A + (r + 1)) (1 + f) 1
  let d : FoamCell k := whisk k [] (mid ++ low) (dotFoam k L (A + (r + 2)) f R)
  let d' : FoamCell k := whisk k top [] (rungDot k L A (r + 1) (1 + f) R)
  let D := rungDot k L A (r + 2) f R
  let t : FoamCell k := whisk k [] low (eeCrossing k L (A + (r + 1)) f R)
  let S : FoamCell k := whisk k top [] (rungsSplit k L A (r + 1) (1 + f) R)
  let M : FoamCell k := whisk k top [] (rungsMerge k L A (r + 1) 1 (1 + f) R)
  let μ := rungsMerge k L A (r + 2) 1 f R
  have hlow : wordAct (webAct n) low o =
      some (eraseZeros (L ++ [A + (r + 1), f + 2] ++ R)) := by
    simp only [o, low]
    rw [ladderLabels_succ, ladderLabels_succ, wordAct_eRung_ladder (by omega),
      show 1 + (1 + f) = f + 2 by omega]
  have hmid : wordAct (webAct n) (mid ++ low) o =
      some (eraseZeros (L ++ [A + (r + 2), f + 1] ++ R)) := by
    rw [wordAct_append, hlow, show f + 2 = 1 + (1 + f) by omega,
      wordAct_eRung L (A + (r + 1)) (1 + f) 1 R (by omega), Nat.add_comm 1 f, Nat.add_assoc]
  have hW : eeWeb L (A + (r + 1)) f ++ low = top ++ (mid ++ low) := by
    simp [eeWeb, top, mid, Nat.add_assoc]
  have hd : d ∈ foamCells k n o (top ++ (mid ++ low)) (top ++ (mid ++ low)) :=
    whisk_mem _ _ (dotFoam_mem L (A + (r + 2)) f R) hmid rfl rfl
  have hd' : d' ∈ foamCells k n o (top ++ (mid ++ low)) (top ++ (mid ++ low)) :=
    under_top_mem (rungs_mem (rungDot_mem (by omega)))
  have ht : t ∈ foamCells k n o (top ++ (mid ++ low)) (top ++ (mid ++ low)) := by
    rw [← hW]
    exact whisk_mem _ _ (eeCrossing_mem (by omega)) hlow rfl rfl
  have hS : S ∈ foamCells k n o (top ++ eRung L A (1 + f) (r + 2)) (top ++ (mid ++ low)) :=
    under_top_mem (rungs_mem (rungsSplit_mem (by omega) (by omega)))
  have hM : M ∈ foamCells k n o (top ++ (mid ++ low)) (top ++ eRung L A (1 + f) (r + 2)) :=
    under_top_mem (r := r + 2) (rungsMerge_mem' (r := r + 1) (by omega) (by omega))
  have hD : D ∈ foamCells k n o (top ++ eRung L A (1 + f) (r + 2))
      (top ++ eRung L A (1 + f) (r + 2)) := rungs_mem (rungDot_mem (by omega))
  have hμ : μ ∈ foamCells k n o (top ++ eRung L A (1 + f) (r + 2)) (eRung L A f (r + 3)) :=
    rungsMerge_mem' (r := r + 2) (by omega) hf
  -- the slide
  have slide : FoamEq k n o (top ++ (mid ++ low)) (top ++ (mid ++ low)) (t * d) (d' * t + 1) := by
    have e := (eeCrossing_dot' (k := k) (L := L) (R := R) (A := A + (r + 1)) (f := f) (n := n)
      (by omega) (by omega)).whisk [] low hlow (X := top ++ (mid ++ low))
      (Y := top ++ (mid ++ low)) hW hW
    rw [map_sub, map_mul, map_mul, map_one, eeLastDot_eq, eeFirstDot_eq] at e
    simpa [t, d, d', low, mid, top, add_comm] using
      e.add (FoamEq.refl (k := k) (n := n) (o := o) (x := top ++ (mid ++ low))
        (y := top ++ (mid ++ low)) (d' * t))
  -- dots pass the merging below
  have pass : ∀ m, FoamEq k n o (top ++ (mid ++ low)) (top ++ eRung L A (1 + f) (r + 2))
      (d ^ m * M) (M * D ^ m) := fun m => by
    have hdf : dotFoam k L (A + (r + 2)) f R ∈ foamCells k n
        (some (eraseZeros (L ++ [A + (r + 2), 1 + f] ++ R))) (eRung L (A + (r + 2)) f 1)
        (eRung L (A + (r + 2)) f 1) := by
      rw [Nat.add_comm 1 f]
      exact dotFoam_mem L _ f R
    have e := FoamEq.top_exchange (k := k) (n := n) (L := L) (A := A) (R := R) (r := r + 2)
      (f := f) (pow_mem_cells hdf m)
      (rungsMerge_mem' (k := k) (r := r + 1) (f := 1 + f) (by omega) (by omega))
      (by rw [← ladderLabels_succ, hmid, Nat.add_comm 1 f])
    simp only [map_pow, ← rungDot_eq] at e
    exact e
  -- the crossing dies on the three rungs
  have kill : FoamEq k n o (top ++ (mid ++ low)) (eRung L A f (r + 3)) (t * (M * μ)) 0 := by
    have e := topCross_mul_merges (k := k) (n := n) (L := L) (A := A) (R := R) (r := r) (f := f)
      (by omega) (by omega)
    rw [← hW]
    exact e
  have blister : ∀ i ≤ r + 1, FoamEq k n o (top ++ eRung L A (1 + f) (r + 2))
      (top ++ eRung L A (1 + f) (r + 2)) (S * d' ^ i * M) (if i = r + 1 then 1 else 0) := by
    intro i hi
    split_ifs with h
    · subst h
      have e := rungsSplit_mul_dot_mul_rungsMerge (k := k) (n := n) (L := L) (A := A) (R := R)
        (r := r + 1) (f := 1 + f) (by omega) (by omega)
      rw [show some (eraseZeros (L ++ [A, r + 1 + (1 + (1 + f))] ++ R)) =
        ladderLabels L A (r + 2) (1 + f) R by rw [ladderLabels_succ]; rfl] at e
      simpa only [S, M, d', map_mul, map_pow, map_one] using e.under_top
    · have e := rungsSplit_mul_dot_lt_mul_rungsMerge (k := k) (n := n) (L := L) (A := A) (R := R)
        (r := r + 1) (f := 1 + f) (by omega) (by omega) (l := i) (by omega)
      rw [show some (eraseZeros (L ++ [A, r + 1 + (1 + (1 + f))] ++ R)) =
        ladderLabels L A (r + 2) (1 + f) R by rw [ladderLabels_succ]; rfl] at e
      simpa only [S, M, d', map_mul, map_pow, map_zero] using e.under_top
  have term : ∀ j ≤ r + 2, FoamEq k n o (top ++ eRung L A (1 + f) (r + 2)) (eRung L A f (r + 3))
      (S * t * M * (D ^ j * μ)) (if j = r + 2 then μ else 0) := by
    intro j hj
    have e₁ := (FoamEq.mul_left (mul_mem_cells hS ht) (pass j).symm).mul_right hμ
    have e₂ := (FoamEq.mul_left hS (FoamEq.pow_slide hd hd' slide j)).mul_right
      (mul_mem_cells hM hμ)
    have e₃ := FoamEq.mul_left (mul_mem_cells hS (pow_mem_cells hd' j)) kill
    have e₄ : ∀ i ∈ Finset.range j, FoamEq k n o (top ++ eRung L A (1 + f) (r + 2))
        (eRung L A f (r + 3)) (S * (d' ^ i * d ^ (j - 1 - i)) * (M * μ))
        ((if i = r + 1 then 1 else 0) * (D ^ (j - 1 - i) * μ)) := fun i hi => by
      have a := (FoamEq.mul_left (mul_mem_cells hS (pow_mem_cells hd' i))
        (pass (j - 1 - i))).mul_right hμ
      have b := (blister i (by have := Finset.mem_range.1 hi; omega)).mul_right
        (mul_mem_cells (pow_mem_cells hD (j - 1 - i)) hμ)
      simp only [mul_assoc] at a b ⊢
      exact a.trans b
    have e₅ := (e₃.add (FoamEq.sum _ e₄))
    simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, mul_zero, zero_add, mul_assoc]
      at e₁ e₂ e₅ ⊢
    refine e₁.trans (e₂.trans (e₅.trans (.of_eq ?_)))
    split_ifs with h
    · subst h
      rw [Finset.sum_eq_single_of_mem (r + 1) (by simp) fun i _ h => by simp [h]]
      simp
    · exact Finset.sum_eq_zero fun i hi => by
        rw [if_neg (by have := Finset.mem_range.1 hi; omega), zero_mul]
  obtain ⟨Z, hZr, hZ, hsum⟩ := twoRungs_eq_sum (k := k) (n := n) (L := L) (A := A) (r := r + 2)
    (f := f) (R := R) (by omega) hf
  have ho : o = some (eraseZeros (L ++ [A, r + 2 + (1 + f)] ++ R)) := by
    simp only [o]
    rw [ladderLabels_succ]
    rfl
  rw [← ho] at hZ hsum
  have s₁ := FoamEq.mul_left (mul_mem_cells (mul_mem_cells hS ht) hM) hsum
  have s₂ := FoamEq.sum (Finset.range (r + 2 + 1)) fun j hj =>
    (term j (by have := Finset.mem_range.1 hj; omega)).mul_right (hZ j)
  rw [mul_one, Finset.mul_sum] at s₁
  simp only [S, t, M, D, μ, o, low, top, mul_assoc] at s₁ s₂ ⊢
  refine s₁.trans (s₂.trans (.of_eq ?_))
  rw [Finset.sum_eq_single_of_mem (r + 2) (by simp) fun j _ h => by simp [h], if_pos rfl, hZr]

variable (k L A R)

/-- The bottom rung of `r + 1` is moved to the top by crossings. -/
noncomputable def passUp : ℕ → ℕ → FoamCell k
  | 0, _ => 1
  | r + 1, f =>
    whisk k (eRung L (A + (r + 1)) f 1) [] (passUp r (1 + f)) * topCross k L A R r f

/-- The top rung of `r + 1` is moved to the bottom by crossings. -/
noncomputable def passDown : ℕ → ℕ → FoamCell k
  | 0, _ => 1
  | r + 1, f =>
    topCross k L A R r f * whisk k (eRung L (A + (r + 1)) f 1) [] (passDown r (1 + f))

/-- The crossings along a longest word of a ladder. -/
noncomputable def longCross : ℕ → ℕ → FoamCell k
  | 0, _ => 1
  | r + 1, f => passUp k L A R r f * whisk k (eRung L (A + r) f 1) [] (longCross r (1 + f))

variable {k L A R}

/-- Moving a rung up is a foam. -/
theorem passUp_mem : ∀ {r f : ℕ}, A + (r + 1) ≤ n →
    passUp k L A R r f ∈ foamCells k n (ladderLabels L A (r + 1) f R) (ladder L A (r + 1) f)
      (ladder L A (r + 1) f)
  | 0, _, _ => one_mem_cells _ _
  | r + 1, f, hA => by
    rw [passUp]
    exact mul_mem_cells (under_top_mem (passUp_mem (by omega))) (topCross_mem hA)

/-- Moving a rung down is a foam. -/
theorem passDown_mem : ∀ {r f : ℕ}, A + (r + 1) ≤ n →
    passDown k L A R r f ∈ foamCells k n (ladderLabels L A (r + 1) f R) (ladder L A (r + 1) f)
      (ladder L A (r + 1) f)
  | 0, _, _ => one_mem_cells _ _
  | r + 1, f, hA => by
    rw [passDown]
    exact mul_mem_cells (topCross_mem hA) (under_top_mem (passDown_mem (by omega)))

/-- The crossing of two rungs is merging and splitting. -/
theorem topCross_zero (f : ℕ) :
    topCross k L A R 0 f = rungsMerge k L A 1 1 f R * rungsSplit k L A 1 f R := by
  simp [topCross, ladder, eeCrossing_eq_rungsMerge, eeSplit, rungsSplit, rungsFromDigon,
    eeFromDigon, swapDown, placed, eraseZeros]

/-- **A rung passing up through a block.** -/
theorem passUp_mul_thickMerge : ∀ {r f : ℕ}, A + (r + 2) ≤ n → r + 2 + f ≤ n →
    FoamEq k n (ladderLabels L A (r + 2) f R) (ladder L A (r + 2) f)
      (eRung L (A + (r + 1)) f 1 ++ eRung L A (1 + f) (r + 1))
      (passUp k L A R (r + 1) f *
        whisk k (eRung L (A + (r + 1)) f 1) [] (thickMerge k L A R (r + 1) (1 + f)))
      (thickMerge k L A R (r + 2) f * rungsSplit k L A (r + 1) f R)
  | 0, f, hA, hf => .of_eq (by simp [passUp, thickMerge, topCross_zero])
  | r + 1, f, hA, hf => by
    let top := eRung L (A + (r + 2)) f 1
    let low := eRung L A (1 + (1 + f)) (r + 1)
    have hM := thickMerge_mem (k := k) (n := n) (L := L) (A := A) (R := R) (r := r + 1)
      (f := 1 + (1 + f)) (by omega) (by omega)
    have hτ : eeCrossing k L (A + (r + 1)) f R ∈ foamCells k n
        (some (eraseZeros (L ++ [A + (r + 1), 1 + (1 + f)] ++ R))) (eeWeb L (A + (r + 1)) f)
        (eeWeb L (A + (r + 1)) f) := by
      rw [show 1 + (1 + f) = f + 2 by omega]
      exact eeCrossing_mem (by omega)
    have ex := FoamEq.exchange hM (wordAct_ladder (by omega)) hτ
    rw [← ladderLabels_succ, ← ladderLabels_succ] at ex
    have hm : whisk k top [] (rungsMerge k L A (r + 1) 1 (1 + f) R) ∈ foamCells k n
        (ladderLabels L A (r + 3) f R) (eeWeb L (A + (r + 1)) f ++ low)
        (top ++ eRung L A (1 + f) (r + 2)) := by
      have h := under_top_mem (r := r + 2) (f := f) (L := L) (A := A) (R := R)
        (rungs_mem (r := r + 1) (f := 1 + f) (A := A) (L := L) (R := R) (m := rungsMerge k L A
          (r + 1) 1 (1 + f) R) (n := n)
          (y := eRung L (A + (r + 1)) (1 + f) 1 ++ low) (z := eRung L A (1 + f) (r + 2)) (by
          have h := rungsMerge_mem (k := k) (n := n) (L := L) (A := A) (r := r + 1) (s := 1)
            (f := 1 + f) (R := R) (by omega) (by omega)
          rw [Nat.add_assoc (r + 1)] at h
          exact h))
      simpa [top, low, eeWeb, Nat.add_assoc] using h
    have hU := under_top_mem (r := r + 2) (f := f)
      (passUp_mem (k := k) (n := n) (L := L) (A := A) (R := R) (r := r + 1) (f := 1 + f)
        (by omega))
    have e₁ := (FoamEq.mul_left (p := whisk k top [] (passUp k L A R (r + 1) (1 + f)))
      (x := ladder L A (r + 3) f)
      (y := eeWeb L (A + (r + 1)) f ++ ladder L A (r + 1) (1 + (1 + f)))
      (by simpa [top, ladder, eeWeb, Nat.add_assoc] using hU) ex).mul_right hm
    have ih := (passUp_mul_thickMerge (r := r) (f := 1 + f) (by omega) (by omega)).under_top
    have hX : whisk k [] low (eeCrossing k L (A + (r + 1)) f R) *
        whisk k top [] (rungsMerge k L A (r + 1) 1 (1 + f) R) ∈ foamCells k n
          (ladderLabels L A (r + 3) f R) (eeWeb L (A + (r + 1)) f ++ low)
          (top ++ eRung L A (1 + f) (r + 2)) := by
      refine mul_mem_cells (whisk_mem _ _ hτ ?_ rfl rfl) hm
      rw [ladderLabels_succ, ladderLabels_succ, wordAct_eRung_ladder (by omega)]
    have e₂ := ih.mul_right (p := whisk k [] low (eeCrossing k L (A + (r + 1)) f R) *
        whisk k top [] (rungsMerge k L A (r + 1) 1 (1 + f) R)) (by
      simpa [top, low, eeWeb, Nat.add_assoc] using hX)
    have e₃ := FoamEq.mul_left (under_top_mem (r := r + 2) (f := f) (thickMerge_mem (k := k)
      (n := n) (L := L) (A := A) (R := R) (r := r + 2) (f := 1 + f) (by omega) (by omega)))
      (split_topCross_merge (k := k) (n := n) (L := L) (A := A) (R := R) hA hf)
    simp only [passUp, thickMerge, topCross, ladder, eeWeb, top, low, map_mul, whisk_whisk,
      List.append_nil, Nat.add_assoc, Nat.reduceAdd,
      mul_assoc] at e₁ e₂ e₃ ⊢
    exact e₁.trans (e₂.trans e₃)

/-- **A rung passing down through a block.** -/
theorem thickSplit_mul_passDown : ∀ {r f : ℕ}, A + (r + 2) ≤ n → r + 2 + f ≤ n →
    FoamEq k n (ladderLabels L A (r + 2) f R)
      (eRung L (A + (r + 1)) f 1 ++ eRung L A (1 + f) (r + 1)) (ladder L A (r + 2) f)
      (whisk k (eRung L (A + (r + 1)) f 1) [] (thickSplit k L A R (r + 1) (1 + f)) *
        passDown k L A R (r + 1) f)
      (rungsMerge k L A (r + 1) 1 f R * thickSplit k L A R (r + 2) f)
  | 0, f, hA, hf => .of_eq (by simp [passDown, thickSplit, topCross_zero])
  | r + 1, f, hA, hf => by
    let top := eRung L (A + (r + 2)) f 1
    let low := eRung L A (1 + (1 + f)) (r + 1)
    have hS := thickSplit_mem (k := k) (n := n) (L := L) (A := A) (R := R) (r := r + 1)
      (f := 1 + (1 + f)) (by omega) (by omega)
    have hτ : eeCrossing k L (A + (r + 1)) f R ∈ foamCells k n
        (some (eraseZeros (L ++ [A + (r + 1), 1 + (1 + f)] ++ R))) (eeWeb L (A + (r + 1)) f)
        (eeWeb L (A + (r + 1)) f) := by
      rw [show 1 + (1 + f) = f + 2 by omega]
      exact eeCrossing_mem (by omega)
    have ex := FoamEq.exchange hS (wordAct_eRung_ladder (by omega)) hτ
    rw [← ladderLabels_succ, ← ladderLabels_succ] at ex
    have hs : whisk k top [] (rungsSplit k L A (r + 1) (1 + f) R) ∈ foamCells k n
        (ladderLabels L A (r + 3) f R) (top ++ eRung L A (1 + f) (r + 2))
        (eeWeb L (A + (r + 1)) f ++ low) := by
      have h := under_top_mem (r := r + 2) (f := f) (rungs_mem (r := r + 1) (f := 1 + f)
        (rungsSplit_mem (k := k) (n := n) (L := L) (A := A) (r := r + 1) (f := 1 + f) (R := R)
          (by omega) (by omega)))
      simpa [top, low, eeWeb, Nat.add_assoc] using h
    have hD := under_top_mem (r := r + 2) (f := f)
      (passDown_mem (k := k) (n := n) (L := L) (A := A) (R := R) (r := r + 1) (f := 1 + f)
        (by omega))
    have e₁ := (FoamEq.mul_left hs ex.symm).mul_right
      (p := whisk k top [] (passDown k L A R (r + 1) (1 + f))) (z := ladder L A (r + 3) f)
      (by simpa [top, ladder, eeWeb, Nat.add_assoc] using hD)
    have ih := (thickSplit_mul_passDown (r := r) (f := 1 + f) (by omega) (by omega)).under_top
    have hX : whisk k top [] (rungsSplit k L A (r + 1) (1 + f) R) *
        whisk k [] low (eeCrossing k L (A + (r + 1)) f R) ∈ foamCells k n
          (ladderLabels L A (r + 3) f R) (top ++ eRung L A (1 + f) (r + 2))
          (eeWeb L (A + (r + 1)) f ++ low) := by
      refine mul_mem_cells hs (whisk_mem _ _ hτ ?_ rfl rfl)
      rw [ladderLabels_succ, ladderLabels_succ, wordAct_eRung_ladder (by omega)]
    have e₂ := FoamEq.mul_left (p := whisk k top [] (rungsSplit k L A (r + 1) (1 + f) R) *
        whisk k [] low (eeCrossing k L (A + (r + 1)) f R)) (by
      simpa [top, low, eeWeb, Nat.add_assoc] using hX) ih
    have e₃ := (split_topCross_merge (k := k) (n := n) (L := L) (A := A) (R := R) hA hf).mul_right
      (under_top_mem (r := r + 2) (f := f) (thickSplit_mem (k := k)
      (n := n) (L := L) (A := A) (R := R) (r := r + 2) (f := 1 + f) (by omega) (by omega)))
    simp only [passDown, thickSplit, topCross, ladder, eeWeb, top, low, map_mul, whisk_whisk,
      List.append_nil, Nat.add_assoc, Nat.reduceAdd,
      mul_assoc] at e₁ e₂ e₃ ⊢
    exact e₁.trans (e₂.trans e₃)

/-- **Merging followed by splitting.** It is the product of crossings along a longest word. -/
theorem thickMerge_mul_thickSplit : ∀ {r f : ℕ}, A + r ≤ n → r + f ≤ n →
    FoamEq k n (ladderLabels L A r f R) (ladder L A r f) (ladder L A r f)
      (thickMerge k L A R r f * thickSplit k L A R r f) (longCross k L A R r f)
  | 0, _, _, _ => .of_eq (by simp [thickMerge, thickSplit, longCross])
  | 1, _, _, _ => .of_eq (by simp [thickMerge, thickSplit, longCross, passUp])
  | r + 2, f, hA, hf => by
    have hS := under_top_mem (r := r + 1) (f := f) (thickSplit_mem (k := k) (n := n) (L := L)
      (A := A) (R := R) (r := r + 1) (f := 1 + f) (by omega) (by omega))
    have e₁ := (passUp_mul_thickMerge (k := k) (n := n) (L := L) (A := A) (R := R) hA hf).mul_right
      hS
    have e₂ := FoamEq.mul_left (passUp_mem (k := k) (n := n) (L := L) (A := A) (R := R)
      (r := r + 1) (f := f) hA)
      (thickMerge_mul_thickSplit (r := r + 1) (f := 1 + f) (by omega) (by omega)).under_top
    rw [longCross]
    rw [thickSplit]
    simp only [map_mul, mul_assoc, ladder] at e₁ e₂ ⊢
    exact e₁.symm.trans e₂

end FoamCat
