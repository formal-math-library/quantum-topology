/-
Bands of parallel chords with an integral element.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Moves.Layered

/-!
# Bands of parallel chords with an integral element

The band of `k` parallel nested chords is the chord with an integral element, doubled `k - 1`
times, and for `k = 0` erased.  It commutes with every operation outside it.

## Main definitions

* `HandleCalculus.FreeBP.LayeredOps.band`: the band.

## Main results

* `HandleCalculus.FreeBP.LayeredLaws.act_band_left`, `act_band_right`: operations outside a band
  commute with it.
* `HandleCalculus.FreeBP.LayeredLaws.band_band`: two bands commute.
-/

namespace HandleCalculus.FreeBP

namespace LayeredOps

variable (O : LayeredOps)

/-- The band of `k` parallel chords with an integral element, its leftmost end at `l`. -/
def band : ℕ → ℕ → O.St → O.St
  | 0, l, s => O.erase l (O.lam l s)
  | 1, l, s => O.lam l s
  | k + 2, l, s => O.dbl (l + k) (band (k + 1) l s)

@[simp] theorem band_zero (l : ℕ) (s : O.St) : O.band 0 l s = O.erase l (O.lam l s) := rfl

@[simp] theorem band_one (l : ℕ) (s : O.St) : O.band 1 l s = O.lam l s := rfl

theorem band_succ_succ (k l : ℕ) (s : O.St) :
    O.band (k + 2) l s = O.dbl (l + k) (O.band (k + 1) l s) := rfl

end LayeredOps

/-- The position after `w` new ends have been inserted at the gap `l`. -/
def insertShift (w l x : ℕ) : ℕ :=
  if x < l then x else x + w

namespace LayeredLaws

variable {O : LayeredOps} (L : LayeredLaws O)

include L

theorem size_lam {i : ℕ} {s : O.St} (h : i ≤ O.size s) : O.size (O.lam i s) = O.size s + 2 :=
  (L.size_act .lam i s h).trans (by simp [Gen.arity, Gen.coarity])

theorem mate_lam_left {i : ℕ} {s : O.St} (h : i ≤ O.size s) : O.mate (O.lam i s) i = i + 1 :=
  (L.mate_cup i s h).2

theorem mate_lam_right {i : ℕ} {s : O.St} (h : i ≤ O.size s) : O.mate (O.lam i s) (i + 1) = i := by
  have h' := L.mate_mate (O.lam i s) (x := i) (by rw [L.size_lam h]; omega)
  rwa [L.mate_lam_left h] at h'

theorem mate_lam_other {i x : ℕ} {s : O.St} (h : i ≤ O.size s) (hx : x < O.size s) :
    O.mate (O.lam i s) (insertShift 2 i x) = insertShift 2 i (O.mate s x) := by
  have h' := L.mate_act_apart .lam i s x h hx
    (by simp only [Apart, Gen.arity]; omega)
  simpa [genShift, insertShift, Gen.arity, Gen.coarity] using h'

theorem isLeftEnd_lam {i : ℕ} {s : O.St} (h : i ≤ O.size s) :
    O.IsLeftEnd (O.lam i s) i := by
  refine ⟨?_, ?_⟩
  · rw [L.mate_lam_left h]; omega
  · rw [L.mate_lam_left h, L.size_lam h]; omega

theorem band_spec : ∀ (k l : ℕ) (s : O.St), l ≤ O.size s →
    O.size (O.band k l s) = O.size s + 2 * k ∧
      (∀ j < 2 * k, O.mate (O.band k l s) (l + j) = l + (2 * k - 1 - j)) ∧
      ∀ x < O.size s, O.mate (O.band k l s) (insertShift (2 * k) l x) =
        insertShift (2 * k) l (O.mate s x) := by
  intro k
  induction k with
  | zero =>
    intro l s h
    have hl := L.isLeftEnd_lam h
    refine ⟨?_, fun j hj => absurd hj (by omega), fun x hx => ?_⟩
    · rw [O.band_zero, L.size_erase l _ hl, L.size_lam h]
      omega
    · have e := L.mate_erase l _ hl (insertShift 2 l x)
        (by rw [L.size_lam h]; unfold insertShift; split_ifs <;> omega)
        (by unfold insertShift; split_ifs <;> omega)
        (by rw [L.mate_lam_left h]; unfold insertShift; split_ifs <;> omega)
      rw [L.mate_lam_left h, L.mate_lam_other h hx] at e
      rw [O.band_zero]
      convert e using 2 <;> simp only [eraseShift, insertShift] <;> split_ifs <;> omega
  | succ k ih =>
    intro l s h
    cases k with
    | zero =>
      refine ⟨L.size_lam h, fun j hj => ?_, fun x hx => L.mate_lam_other h hx⟩
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · exact L.mate_lam_left h
      · exact L.mate_lam_right h
    | succ k =>
      obtain ⟨hs, hm, ho⟩ := ih l s h
      have e0 : O.mate (O.band (k + 1) l s) (l + k) = l + k + 1 := by
        rw [hm k (by omega)]; omega
      have hl : O.IsLeftEnd (O.band (k + 1) l s) (l + k) := by
        refine ⟨?_, ?_⟩ <;> rw [e0]
        · omega
        · rw [hs]; omega
      obtain ⟨d1, d2, d3⟩ := L.mate_dbl _ _ hl
      rw [e0] at d1 d2 d3
      have hsz := (L.size_dbl _ _ hl).trans (congrArg (· + 2) hs)
      refine ⟨?_, fun j hj => ?_, fun x hx => ?_⟩
      · rw [O.band_succ_succ, hsz]; omega
      · rw [O.band_succ_succ]
        rcases (show j < k ∨ j = k ∨ j = k + 1 ∨ j = k + 2 ∨ j = k + 3 ∨ k + 3 < j by omega) with
          hj' | rfl | rfl | rfl | rfl | hj'
        · have e := d3 (l + j) (by rw [hs]; omega) (by omega) (by omega)
          rw [hm j (by omega)] at e
          convert e using 2 <;> simp only [dblShift] <;> split_ifs <;> omega
        · rw [d1]; omega
        · rw [show l + (k + 1) = l + k + 1 by omega, d2]; omega
        · have e := L.mate_mate (O.dbl (l + k) (O.band (k + 1) l s)) (x := l + k + 1)
            (by rw [hsz]; omega)
          rw [d2] at e
          rw [show l + (k + 2) = l + k + 1 + 1 by omega, e]; omega
        · have e := L.mate_mate (O.dbl (l + k) (O.band (k + 1) l s)) (x := l + k)
            (by rw [hsz]; omega)
          rw [d1] at e
          rw [show l + (k + 3) = l + k + 1 + 2 by omega, e]; omega
        · have e := d3 (l + (j - 2)) (by rw [hs]; omega) (by omega) (by omega)
          rw [hm (j - 2) (by omega)] at e
          convert e using 2 <;> simp only [dblShift] <;> split_ifs <;> omega
      · have e := d3 (insertShift (2 * (k + 1)) l x)
          (by rw [hs]; unfold insertShift; split_ifs <;> omega)
          (by unfold insertShift; split_ifs <;> omega)
          (by unfold insertShift; split_ifs <;> omega)
        rw [ho x hx] at e
        rw [O.band_succ_succ]
        convert e using 2 <;> simp only [dblShift, insertShift] <;> split_ifs <;> omega

theorem size_band {k l : ℕ} {s : O.St} (h : l ≤ O.size s) :
    O.size (O.band k l s) = O.size s + 2 * k :=
  (L.band_spec k l s h).1

theorem mate_band_inside {k l j : ℕ} {s : O.St} (h : l ≤ O.size s) (hj : j < 2 * k) :
    O.mate (O.band k l s) (l + j) = l + (2 * k - 1 - j) :=
  (L.band_spec k l s h).2.1 j hj

theorem mate_band_outside {k l x : ℕ} {s : O.St} (h : l ≤ O.size s) (hx : x < O.size s) :
    O.mate (O.band k l s) (insertShift (2 * k) l x) = insertShift (2 * k) l (O.mate s x) :=
  (L.band_spec k l s h).2.2 x hx

theorem mate_band_inner {k l : ℕ} {s : O.St} (h : l ≤ O.size s) :
    O.mate (O.band (k + 1) l s) (l + k) = l + k + 1 := by
  rw [L.mate_band_inside h (by omega)]
  omega

theorem isLeftEnd_band {k l j : ℕ} {s : O.St} (h : l ≤ O.size s) (hj : j < k) :
    O.IsLeftEnd (O.band k l s) (l + j) := by
  refine ⟨?_, ?_⟩ <;> rw [L.mate_band_inside h (by omega)]
  · omega
  · rw [L.size_band h]; omega

theorem isLeftEnd_band_outside {k l p : ℕ} {s : O.St} (h : l ≤ O.size s)
    (hp : O.IsLeftEnd s p) : O.IsLeftEnd (O.band k l s) (insertShift (2 * k) l p) := by
  obtain ⟨h₁, h₂⟩ := hp
  have e := L.mate_band_outside (k := k) h (x := p) (by omega)
  refine ⟨?_, ?_⟩ <;> rw [e]
  · unfold insertShift; split_ifs <;> omega
  · rw [L.size_band h]; unfold insertShift; split_ifs <;> omega

/-- An operation left of a band commutes with it. -/
theorem act_band_left (g : Gen) : ∀ (k i l : ℕ) (s : O.St), i + g.arity ≤ l → l ≤ O.size s →
    O.band k (l + g.coarity - g.arity) (O.act g i s) = O.act g i (O.band k l s) := by
  intro k
  induction k with
  | zero =>
    intro i l s hi h
    have hl := L.isLeftEnd_lam h
    have e₁ := L.act_act g .lam i l s hi (by simpa [Gen.arity] using h)
    have e₂ := L.erase_act g i l (O.lam l s) hl (by rw [L.size_lam h]; omega)
      (by rw [L.mate_lam_left h]; simp only [Apart]; omega)
    rw [O.band_zero, O.band_zero]
    change O.erase _ (O.act .lam _ (O.act g i s)) = _
    rw [e₁]
    convert e₂ using 2 <;> simp only [genShift, eraseShift] <;> split_ifs <;> omega
  | succ k ih =>
    intro i l s hi h
    cases k with
    | zero => exact L.act_act g .lam i l s hi (by simpa [Gen.arity] using h)
    | succ k =>
      rw [O.band_succ_succ, O.band_succ_succ, ih i l s hi h]
      have e := L.dbl_act g i (l + k) (O.band (k + 1) l s) (L.isLeftEnd_band h (by omega))
        (by rw [L.size_band h]; omega)
        (by rw [L.mate_band_inner h]; simp only [Apart]; omega)
      convert e using 2 <;> simp only [genShift, dblGap] <;> split_ifs <;> omega

/-- An operation right of a band commutes with it. -/
theorem act_band_right (g : Gen) : ∀ (k l j : ℕ) (s : O.St), l ≤ j → j + g.arity ≤ O.size s →
    O.band k l (O.act g j s) = O.act g (j + 2 * k) (O.band k l s) := by
  intro k
  induction k with
  | zero =>
    intro l j s hl hj
    have h : l ≤ O.size s := by omega
    have e₁ := L.act_act .lam g l j s (by simpa [Gen.arity] using hl) hj
    simp only [Gen.arity, Gen.coarity, Nat.sub_zero] at e₁
    have e₂ := L.erase_act g (j + 2) l (O.lam l s) (L.isLeftEnd_lam h)
      (by rw [L.size_lam h]; omega)
      (by rw [L.mate_lam_left h]; simp only [Apart]; omega)
    rw [O.band_zero, O.band_zero]
    change O.erase _ (O.act .lam _ (O.act g j s)) = _
    rw [← e₁]
    rw [L.mate_lam_left h] at e₂
    convert e₂ using 2 <;> simp only [genShift, eraseShift] <;> split_ifs <;> omega
  | succ k ih =>
    intro l j s hl hj
    have h : l ≤ O.size s := by omega
    cases k with
    | zero =>
      have e₁ := L.act_act .lam g l j s (by simpa [Gen.arity] using hl) hj
      simp only [Gen.arity, Gen.coarity, Nat.sub_zero] at e₁
      exact e₁.symm
    | succ k =>
      rw [O.band_succ_succ, O.band_succ_succ, ih l j s hl hj]
      have e := L.dbl_act g (j + 2 * (k + 1)) (l + k) (O.band (k + 1) l s)
        (L.isLeftEnd_band h (by omega))
        (by rw [L.size_band h]; omega)
        (by rw [L.mate_band_inner h]; simp only [Apart]; omega)
      rw [L.mate_band_inner h] at e
      convert e using 2 <;> simp only [genShift, dblGap] <;> split_ifs <;> omega

/-- Doubling a chord commutes with a band beside it. -/
theorem dbl_band : ∀ (k l p : ℕ) (s : O.St), l ≤ O.size s → O.IsLeftEnd s p →
    O.dbl (insertShift (2 * k) l p) (O.band k l s) =
      O.band k (dblGap p (O.mate s p) l) (O.dbl p s) := by
  intro k
  induction k with
  | zero =>
    intro l p s h hp
    obtain ⟨h₁, h₂⟩ := hp
    have hl := L.isLeftEnd_lam h
    have hp' : O.IsLeftEnd (O.lam l s) (insertShift 2 l p) := by
      have e := L.mate_lam_other h (x := p) (by omega)
      refine ⟨?_, ?_⟩ <;> rw [e]
      · unfold insertShift; split_ifs <;> omega
      · rw [L.size_lam h]; unfold insertShift; split_ifs <;> omega
    have e₁ := L.erase_dbl (insertShift 2 l p) l (O.lam l s) hp' hl
      (by unfold insertShift; split_ifs <;> omega)
    have e₂ := L.dbl_act .lam l p s ⟨h₁, h₂⟩ (by simpa [Gen.arity] using h)
      (by simp only [Apart, Gen.arity]; omega)
    rw [L.mate_lam_left h, L.mate_lam_other h (by omega)] at e₁
    rw [O.band_zero, O.band_zero]
    change _ = O.erase _ (O.act .lam _ (O.dbl p s))
    rw [← e₂]
    convert e₁.symm using 2 <;>
      simp only [genShift, insertShift, dblShift, dblGap, eraseShift, Gen.arity, Gen.coarity] <;>
      (try split_ifs) <;> first
        | omega
        | rfl
  | succ k ih =>
    intro l p s h hp
    obtain ⟨h₁, h₂⟩ := hp
    cases k with
    | zero =>
      have e₂ := L.dbl_act .lam l p s ⟨h₁, h₂⟩ (by simpa [Gen.arity] using h)
        (by simp only [Apart, Gen.arity]; omega)
      simpa [genShift, insertShift, Gen.arity, Gen.coarity] using e₂
    | succ k =>
      have hp' := L.isLeftEnd_band_outside (k := k + 1) h ⟨h₁, h₂⟩
      have e := L.dbl_dbl (insertShift (2 * (k + 1)) l p) (l + k) (O.band (k + 1) l s) hp'
        (L.isLeftEnd_band h (by omega)) (by unfold insertShift; split_ifs <;> omega)
      rw [ih l p s h ⟨h₁, h₂⟩, L.mate_band_inner h,
        L.mate_band_outside h (by omega)] at e
      rw [O.band_succ_succ, O.band_succ_succ]
      convert e.symm using 2 <;> simp only [insertShift, dblShift, dblGap] <;> split_ifs <;> omega

/-- Erasing a chord commutes with a band beside it. -/
theorem erase_band : ∀ (k l p : ℕ) (s : O.St), l ≤ O.size s → O.IsLeftEnd s p →
    O.erase (insertShift (2 * k) l p) (O.band k l s) =
      O.band k (eraseShift p (O.mate s p) l) (O.erase p s) := by
  intro k
  induction k with
  | zero =>
    intro l p s h hp
    obtain ⟨h₁, h₂⟩ := hp
    have hl := L.isLeftEnd_lam h
    have hp' : O.IsLeftEnd (O.lam l s) (insertShift 2 l p) := by
      have e := L.mate_lam_other h (x := p) (by omega)
      refine ⟨?_, ?_⟩ <;> rw [e]
      · unfold insertShift; split_ifs <;> omega
      · rw [L.size_lam h]; unfold insertShift; split_ifs <;> omega
    have e₁ := L.erase_erase (insertShift 2 l p) l (O.lam l s) hp' hl
      (by unfold insertShift; split_ifs <;> omega)
    have e₂ := L.erase_act .lam l p s ⟨h₁, h₂⟩ (by simpa [Gen.arity] using h)
      (by simp only [Apart, Gen.arity]; omega)
    rw [L.mate_lam_left h, L.mate_lam_other h (by omega)] at e₁
    rw [O.band_zero, O.band_zero]
    change _ = O.erase _ (O.act .lam _ (O.erase p s))
    rw [← e₂]
    convert e₁.symm using 2 <;>
      simp only [genShift, insertShift, eraseShift, Gen.arity, Gen.coarity] <;>
      (try split_ifs) <;> first
        | omega
        | rfl
  | succ k ih =>
    intro l p s h hp
    obtain ⟨h₁, h₂⟩ := hp
    cases k with
    | zero =>
      have e₂ := L.erase_act .lam l p s ⟨h₁, h₂⟩ (by simpa [Gen.arity] using h)
        (by simp only [Apart, Gen.arity]; omega)
      simpa [genShift, insertShift, Gen.arity, Gen.coarity] using e₂
    | succ k =>
      have hp' := L.isLeftEnd_band_outside (k := k + 1) h ⟨h₁, h₂⟩
      have e := L.erase_dbl (l + k) (insertShift (2 * (k + 1)) l p) (O.band (k + 1) l s)
        (L.isLeftEnd_band h (by omega)) hp' (by unfold insertShift; split_ifs <;> omega)
      rw [ih l p s h ⟨h₁, h₂⟩, L.mate_band_inner h,
        L.mate_band_outside h (by omega)] at e
      rw [O.band_succ_succ, O.band_succ_succ]
      convert e using 2 <;> simp only [insertShift, dblShift, eraseShift] <;> split_ifs <;> omega

/-- Two bands commute. -/
theorem band_band : ∀ (k' k i j : ℕ) (s : O.St), i ≤ j → j ≤ O.size s →
    O.band k' (j + 2 * k) (O.band k i s) = O.band k i (O.band k' j s) := by
  intro k'
  induction k' with
  | zero =>
    intro k i j s hij hj
    have hl := L.isLeftEnd_lam hj
    have e₁ := L.act_band_right .lam k i j s hij (by simpa [Gen.arity] using hj)
    have e₂ := L.erase_band k i j (O.lam j s) (by rw [L.size_lam hj]; omega) hl
    rw [L.mate_lam_left hj] at e₂
    rw [O.band_zero, O.band_zero]
    change O.erase _ (O.act .lam _ (O.band k i s)) = _
    rw [← e₁]
    convert e₂ using 2 <;> simp only [insertShift, eraseShift] <;> split_ifs <;> omega
  | succ k' ih =>
    intro k i j s hij hj
    cases k' with
    | zero => exact (L.act_band_right .lam k i j s hij (by simpa [Gen.arity] using hj)).symm
    | succ k' =>
      rw [O.band_succ_succ, O.band_succ_succ, ih k i j s hij hj]
      have e := L.dbl_band k i (j + k') (O.band (k' + 1) j s)
        (by rw [L.size_band hj]; omega) (L.isLeftEnd_band hj (by omega))
      rw [L.mate_band_inner hj] at e
      convert e using 2 <;> simp only [insertShift, dblGap] <;> split_ifs <;> omega

end LayeredLaws

end HandleCalculus.FreeBP
