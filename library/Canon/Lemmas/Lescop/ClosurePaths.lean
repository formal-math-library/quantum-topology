/-
The paths of covered gaps as choices of a corner at every letter.
-/
import Canon.Lemmas.Lescop.ClosureFaces
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Paths of covered gaps and choices of corners

A path of covered gaps chooses a corner at every letter.  Along the word each gap is cut by its
letters into segments, and a choice of corners is a path from one set of gaps to another exactly
when every segment is chosen once, the first and last segments counted with the two sets.

* `Lescop.pathSum_eq_sum`: the sum over paths as a sum over choices.
* `Lescop.isGapPath_iff`: the paths are the balanced choices.
-/

namespace Lescop

open Finset

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The choice `s` of corners is a path of covered gaps from `σ` to `τ`. -/
def IsGapPath : ∀ w : List (Fin (n + 1 - 1) × Bool), (Fin w.length → ZMod 4) →
    Finset (Fin (n + 2)) → Finset (Fin (n + 2)) → Prop
  | [], _, σ, τ => σ = τ
  | a :: w, s, σ, τ => CanChoose a σ (s (0 : Fin (w.length + 1))) ∧
      IsGapPath w (fun j => s j.succ) (nextGaps a σ (s (0 : Fin (w.length + 1)))) τ

/-- The product of the weights of the chosen corners. -/
def choiceWeight (w : List (Fin (n + 1 - 1) × Bool)) (T : Fin (n + 1) → Rˣ)
    (s : Fin w.length → ZMod 4) : R :=
  ∏ j : Fin w.length, cornerWeight (w.get j).2
    (coloursAfter (w.take j.val) T (Burau.lo (w.get j).1))
    (coloursAfter (w.take j.val) T (Burau.hi (w.get j).1)) (s j)

open Classical in
/-- **The sum over paths is a sum over choices of corners.** -/
theorem pathSum_eq_sum : ∀ (w : List (Fin (n + 1 - 1) × Bool)) (T : Fin (n + 1) → Rˣ)
    (σ τ : Finset (Fin (n + 2))),
    pathSum w T σ τ = ∑ s, if IsGapPath w s σ τ then choiceWeight w T s else 0
  | [], T, σ, τ => by
    rw [Fintype.sum_eq_single (fun j => j.elim0) fun s hs => absurd (funext fun j => j.elim0) hs]
    simp [pathSum, IsGapPath, choiceWeight]
  | a :: w, T, σ, τ => by
    refine Eq.trans ?_ ((Fin.consEquiv fun _ : Fin (w.length + 1) => ZMod 4).sum_comp _)
    rw [pathSum, Fintype.sum_prod_type]
    refine sum_congr rfl fun k _ => ?_
    rw [pathSum_eq_sum w]
    have hw : ∀ s : Fin w.length → ZMod 4,
        choiceWeight (a :: w) T (Fin.cons k s) =
          cornerWeight a.2 (T (Burau.lo a.1)) (T (Burau.hi a.1)) k *
            choiceWeight w (coloursBelow a T) s := fun s => by
      simp [choiceWeight, Fin.prod_univ_succ, coloursAfter]
    by_cases hk : CanChoose a σ k
    · rw [if_pos hk, mul_sum]
      refine sum_congr rfl fun s _ => ?_
      have : IsGapPath (a :: w) (Fin.cons k s) σ τ ↔ IsGapPath w s (nextGaps a σ k) τ :=
        ⟨fun h => h.2, fun h => ⟨hk, h⟩⟩
      change _ = if IsGapPath (a :: w) (Fin.cons k s) σ τ then
        choiceWeight (a :: w) T (Fin.cons k s) else 0
      rw [mul_ite, mul_zero, if_congr this (hw s) rfl]
    · rw [if_neg hk]
      refine (sum_eq_zero fun s _ => ?_).symm
      exact if_neg fun h => hk (by simpa [IsGapPath] using h.1)

/-- The level at which a dart is counted. -/
def dartLevel {m : ℕ} (d : Fin m × ZMod 4) : ℕ := d.1.val + if d.2 = 0 then 1 else 0

/-- The number of chosen corners in the segment `c` of the gap `g`. -/
def segmentCount (w : List (Fin (n + 1 - 1) × Bool)) (s : Fin w.length → ZMod 4)
    (g : Fin (n + 2)) (c : ℕ) : ℕ :=
  ∑ j : Fin w.length,
    if cornerGap (w.get j).1 (s j) = g ∧ midsBefore w g (dartLevel (j, s j)) = c then 1 else 0

/-- Every segment is chosen once, the first and last ones counted with `σ` and `τ`. -/
def IsBalanced (w : List (Fin (n + 1 - 1) × Bool)) (s : Fin w.length → ZMod 4)
    (σ τ : Finset (Fin (n + 2))) : Prop :=
  ∀ g c, c ≤ midCount w g → segmentCount w s g c + (if c = 0 ∧ g ∈ σ then 1 else 0) =
    if c < midCount w g then 1 else if g ∈ τ then 1 else 0

/-- The letters in a gap of a word with one more letter in front. -/
theorem midsBefore_cons (a : Fin (n + 1 - 1) × Bool) (w : List (Fin (n + 1 - 1) × Bool))
    (g : Fin (n + 2)) (t : ℕ) :
    midsBefore (a :: w) g (t + 1) = (if midGap a.1 = g then 1 else 0) + midsBefore w g t := by
  rw [midsBefore, midsBefore, List.take_succ_cons, List.countP_cons, add_comm]
  simp

/-- The segments of a word with one more letter in front. -/
theorem segmentCount_cons (a : Fin (n + 1 - 1) × Bool) (w : List (Fin (n + 1 - 1) × Bool))
    (s : Fin (a :: w).length → ZMod 4) (g : Fin (n + 2)) (c : ℕ) :
    segmentCount (a :: w) s g c =
      (if cornerGap a.1 (s (0 : Fin (w.length + 1))) = g ∧
          (if s (0 : Fin (w.length + 1)) = 0 then 1 else 0) = c then 1 else 0) +
        if (if midGap a.1 = g then 1 else 0) ≤ c then
          segmentCount w (fun j => s j.succ) g (c - if midGap a.1 = g then 1 else 0)
        else 0 := by
  unfold segmentCount
  refine (Fin.sum_univ_succ (n := w.length) _).trans (congrArg₂ (· + ·) ?_ ?_)
  · refine if_congr (and_congr_right fun hg => ?_) rfl rfl
    simp only [dartLevel, List.length_cons, Fin.val_zero, zero_add] at hg ⊢
    split_ifs with h0
    · rw [midsBefore_cons, if_pos (show midGap a.1 = g from by
        rw [← hg]; exact Fin.ext (by rw [h0]; rfl))]
      simp [midsBefore]
    · simp [midsBefore]
  · have hlev : ∀ j : Fin w.length, midsBefore (a :: w) g (dartLevel (j.succ, s j.succ)) =
        (if midGap a.1 = g then 1 else 0) + midsBefore w g (dartLevel (j, s j.succ)) := fun j => by
      rw [← midsBefore_cons]
      congr 1
      simp only [dartLevel, Fin.val_succ]
      omega
    simp only [hlev]
    by_cases hle : (if midGap a.1 = g then 1 else 0) ≤ c
    · rw [if_pos hle]
      refine sum_congr rfl fun j _ => if_congr (and_congr Iff.rfl ?_) rfl rfl
      omega
    · rw [if_neg hle]
      refine sum_eq_zero fun j _ => if_neg fun h => ?_
      omega

/-- **The paths are the balanced choices.** -/
theorem isGapPath_iff : ∀ (w : List (Fin (n + 1 - 1) × Bool)) (s : Fin w.length → ZMod 4)
    (σ τ : Finset (Fin (n + 2))), IsGapPath w s σ τ ↔ IsBalanced w s σ τ
  | [], s, σ, τ => by
    constructor
    · intro h g c hc
      obtain rfl : c = 0 := Nat.le_zero.1 hc
      simp [segmentCount, midCount, midsBefore, show σ = τ from h]
    · intro h
      refine Finset.ext fun g => ?_
      have := h g 0 (Nat.zero_le _)
      simp only [segmentCount, midCount, midsBefore] at this
      by_cases hσ : g ∈ σ <;> by_cases hτ : g ∈ τ <;> simp [hσ, hτ] at this ⊢
  | a :: w, s, σ, τ => by
    rw [IsGapPath, isGapPath_iff w]
    set k := s (0 : Fin (w.length + 1)) with hk
    set s' : Fin w.length → ZMod 4 := fun j => s j.succ with hs'
    have hK : ∀ g, midCount (a :: w) g = (if midGap a.1 = g then 1 else 0) + midCount w g :=
      fun g => midsBefore_cons a w g w.length
    have hgap : ∀ k : ZMod 4, k = 0 ∨ k = 2 → cornerGap a.1 k = midGap a.1 := by
      rintro _ (rfl | rfl) <;> exact Fin.ext rfl
    have hside : ∀ k : ZMod 4, k ≠ 0 → k ≠ 2 → cornerGap a.1 k ≠ midGap a.1 := fun k h0 h2 e => by
      have hv := congrArg Fin.val e
      obtain rfl | rfl | rfl | rfl := zmod_four_cases k
      · exact h0 rfl
      · exact absurd (show a.1.val + 2 = a.1.val + 1 from hv) (by omega)
      · exact h2 rfl
      · exact absurd (show a.1.val = a.1.val + 1 from hv) (by omega)
    -- the segments at the level of the first letter and below
    have hshift : CanChoose a σ k → ∀ g c, c ≤ midCount w g →
        (segmentCount (a :: w) s g (c + if midGap a.1 = g then 1 else 0) +
          (if (c + if midGap a.1 = g then 1 else 0) = 0 ∧ g ∈ σ then 1 else 0)) =
        segmentCount w s' g c + (if c = 0 ∧ g ∈ nextGaps a σ k then 1 else 0) := by
      intro hcan g c _
      rw [segmentCount_cons, ← hk, ← hs', if_pos (Nat.le_add_left _ _),
        Nat.add_sub_cancel_right c]
      by_cases hm : midGap a.1 = g
      · subst hm
        rw [if_pos rfl]
        by_cases h2 : k = 2
        · simp [nextGaps, h2, hgap, show (2 : ZMod 4) ≠ 0 from by decide]
        · by_cases h0 : k = 0
          · simp [nextGaps, h0, hgap, add_comm, eq_comm,
              show (0 : ZMod 4) ≠ 2 from by decide]
          · simp [nextGaps, h2, hside k h0 h2, Ne.symm (hside k h0 h2)]
      · rw [if_neg hm, add_zero]
        by_cases h2 : k = 2 ∨ k = 0
        · have hne : cornerGap a.1 k ≠ g := by rw [hgap k h2.symm]; exact hm
          rcases h2 with h2 | h2
          · simp [nextGaps, h2, ← hgap 2 (Or.inr rfl), h2 ▸ hne, Ne.symm (h2 ▸ hne)]
          · simp [nextGaps, h2, show (0 : ZMod 4) ≠ 2 from by decide, h2 ▸ hne, Ne.symm (h2 ▸ hne),
              ← hgap 0 (Or.inl rfl)]
        · rw [not_or] at h2
          have hnot := (hcan.2 h2.1).2
          by_cases hg : cornerGap a.1 k = g
          · subst hg
            have hσ : cornerGap a.1 k ∉ σ := fun h => hnot (mem_erase.2 ⟨Ne.symm hm, h⟩)
            simp [nextGaps, h2.1, h2.2, hσ, add_comm, eq_comm]
          · simp [nextGaps, h2.1, hg, Ne.symm hg, Ne.symm hm]
    constructor
    · rintro ⟨hcan, hbal⟩ g c hc
      rw [hK] at hc ⊢
      by_cases hlt : c < if midGap a.1 = g then 1 else 0
      · obtain ⟨hm, rfl⟩ : midGap a.1 = g ∧ c = 0 := by
          split_ifs at hlt with hm <;> first | exact ⟨hm, by omega⟩ | omega
        subst hm
        rw [segmentCount_cons, ← hk, ← hs', if_pos rfl, if_pos (by omega : 0 < 1 + midCount w _),
          if_neg (by omega : ¬ 1 ≤ 0)]
        by_cases h2 : k = 2
        · simp [h2, hgap, hcan.1 h2, show (2 : ZMod 4) ≠ 0 from by decide]
        · by_cases h0 : k = 0
          · simp [h0, (hcan.2 h2).1]
          · simp [hside k h0 h2, (hcan.2 h2).1]
      · obtain ⟨c, rfl⟩ : ∃ c', c = c' + if midGap a.1 = g then 1 else 0 :=
          ⟨c - (if midGap a.1 = g then 1 else 0), by omega⟩
        have hc' : c ≤ midCount w g := by omega
        rw [hshift hcan g c hc', hbal g c hc']
        exact if_congr (by omega) rfl rfl
    · intro h
      have hcan : CanChoose a σ k := by
        have h0 := h (midGap a.1) 0 (Nat.zero_le _)
        rw [segmentCount_cons, ← hk, ← hs', hK, if_pos rfl, if_neg (by omega : ¬ 1 ≤ 0),
          if_pos (by omega : 0 < 1 + midCount w (midGap a.1)), add_zero] at h0
        refine ⟨fun h2 hmem => ?_, fun h2 => ?_⟩
        · have e1 : cornerGap a.1 k = midGap a.1 ∧ (if k = 0 then 1 else 0) = 0 :=
            ⟨hgap k (Or.inr h2), by rw [h2]; rfl⟩
          rw [if_pos e1, if_pos (show (0 : ℕ) = 0 ∧ midGap a.1 ∈ σ from ⟨rfl, hmem⟩)] at h0
          omega
        · have hmem : midGap a.1 ∈ σ := by
            by_contra hmem
            have hnot : ¬(cornerGap a.1 k = midGap a.1 ∧ (if k = 0 then 1 else 0) = 0) := by
              rintro ⟨he, h1⟩
              exact hside k (fun e => by simp [e] at h1) h2 he
            rw [if_neg hnot, if_neg fun e => hmem e.2] at h0
            omega
          refine ⟨hmem, fun he => ?_⟩
          obtain ⟨hne, hσ⟩ := mem_erase.1 he
          have hk0 : k ≠ 0 := fun e => hne (hgap k (Or.inl e))
          have h1 := h (cornerGap a.1 k) 0 (Nat.zero_le _)
          have e1 : cornerGap a.1 k = cornerGap a.1 k ∧ (if k = 0 then 1 else 0) = 0 :=
            ⟨rfl, if_neg hk0⟩
          rw [segmentCount_cons, ← hk, if_pos e1,
            if_pos (show (0 : ℕ) = 0 ∧ cornerGap a.1 k ∈ σ from ⟨rfl, hσ⟩)] at h1
          split_ifs at h1 <;> omega
      refine ⟨hcan, fun g c hc => ?_⟩
      rw [← hshift hcan g c hc, h g (c + if midGap a.1 = g then 1 else 0) (by rw [hK]; omega), hK]
      exact if_congr (by omega) rfl rfl

end Lescop
