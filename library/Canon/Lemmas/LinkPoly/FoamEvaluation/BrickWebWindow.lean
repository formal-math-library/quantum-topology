/-
Bounded heights that agree with given values on a window of bricks.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickRelationsDigon
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickRelationsSwitchWindow
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickWebResidue
import Mathlib.Data.Int.Interval

/-!
# Working in a window of bricks

Heights modulo `N` are represented by finitely supported heights with jumps of at most `N`.  Such a
representative may have any values on a finite set of bricks that the jumps allow, and the windows
of slides, digons and switches keep the jumps within `N`.

* `GlFoam.Brick.exists_isBounded_eq_on`: representatives with given values on a finite set.
* `GlFoam.Brick.CanSlide.isBounded_slid`, `GlFoam.Brick.CanMerge.isBounded_merged`,
  `GlFoam.Brick.IsSwitchWindow.isBounded_add_single`: the windows keep the bound.
-/

namespace GlFoam

namespace Brick

variable {N : ℕ}

/-- The larger absolute coordinate of a brick changes by at most one across a segment. -/
theorem natAbs_max_sub_max (s : Segment) :
    (max |(leftBrick s).1| |(leftBrick s).2| -
      max |(rightBrick s).1| |(rightBrick s).2|).natAbs ≤ 1 := by
  obtain ⟨⟨i, j⟩, k⟩ := s
  fin_cases k <;> simp [leftBrick, rightBrick, abs_eq_max_neg, max_def] <;> split_ifs <;> omega

/-- Heights with jumps of at most `N` that are multiples of `N` plus the values of a finitely
supported residue have a finitely supported representative with any finite part of their values. -/
theorem exists_isBounded_eq_on (hN : 0 < N) {G : ℤ × ℤ → ℤ}
    (hG : ∀ s, (G (leftBrick s) - G (rightBrick s)).natAbs ≤ N) (R : ℤ × ℤ →₀ ℤ)
    (hR : ∀ q, R q = G q % N) (S : Finset (ℤ × ℤ)) :
    ∃ H : ℤ × ℤ →₀ ℤ, IsBounded N H ∧ (∀ q, (N : ℤ) ∣ H q - G q) ∧ ∀ q ∈ S, H q = G q := by
  classical
  set d : ℤ × ℤ → ℤ := fun q => max |q.1| |q.2| with hd
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ q ∈ S, |G q| + 2 * N + d q ≤ K :=
    ⟨S.sup fun q => (|G q| + 2 * N + d q).toNat, fun q hq => by
      have := Finset.le_sup (f := fun q => (|G q| + 2 * N + d q).toNat) hq
      omega⟩
  set B : ℤ × ℤ → ℤ := fun q => max ((N : ℤ) - 1) (K - d q) with hB
  set u : ℤ × ℤ → ℤ := fun q => B q - (B q - R q) % N with hu
  set l : ℤ × ℤ → ℤ := fun q => -B q + (R q + B q) % N with hl
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  have hmod : ∀ x : ℤ, 0 ≤ x % N ∧ x % N < N := fun x =>
    ⟨Int.emod_nonneg _ hN'.ne', Int.emod_lt_of_pos _ hN'⟩
  have hdvd : ∀ q, (N : ℤ) ∣ u q - G q ∧ (N : ℤ) ∣ l q - G q := fun q => by
    have e := Int.dvd_self_sub_emod (x := G q) (m := N)
    have e₁ := Int.dvd_self_sub_emod (x := B q - R q) (m := N)
    have e₂ := Int.dvd_self_sub_emod (x := R q + B q) (m := N)
    refine ⟨?_, ?_⟩
    · rw [show u q - G q = B q - R q - (B q - R q) % N - (G q - G q % N) by
        rw [← hR]; simp only [u]; ring]
      exact dvd_sub e₁ e
    · rw [show l q - G q = -(R q + B q - (R q + B q) % N + (G q - G q % N)) by
        rw [← hR]; simp only [l]; ring]
      exact dvd_neg.2 (dvd_add e₂ e)
  set T := R.support ∪ (Finset.Icc (-(K : ℤ)) K ×ˢ Finset.Icc (-(K : ℤ)) K) with hT
  have hout : ∀ q, q ∉ T → u q = 0 ∧ l q = 0 := fun q hq => by
    simp only [hT, Finset.mem_union, Finsupp.mem_support_iff, Finset.mem_product, Finset.mem_Icc,
      not_or, not_not] at hq
    obtain ⟨hR0, hq⟩ := hq
    have hBq : B q = N - 1 := by
      simp only [hB, hd, abs_eq_max_neg, max_def]
      split_ifs <;> omega
    simp only [hu, hl, hBq, hR0, sub_zero, zero_add]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  refine ⟨Finsupp.indicator T fun q _ => max (l q) (min (G q) (u q)), ?_⟩
  have happ : ∀ q, Finsupp.indicator T (fun q _ => max (l q) (min (G q) (u q))) q =
      max (l q) (min (G q) (u q)) ∨ q ∉ T := fun q => by
    by_cases hq : q ∈ T
    · exact Or.inl (Finsupp.indicator_of_mem hq _)
    · exact Or.inr hq
  have hval : ∀ q, Finsupp.indicator T (fun q _ => max (l q) (min (G q) (u q))) q =
      max (l q) (min (G q) (u q)) := fun q => by
    rcases happ q with h | h
    · exact h
    · obtain ⟨h₁, h₂⟩ := hout q h
      rw [Finsupp.indicator_of_notMem h, h₁, h₂]
      omega
  refine ⟨fun s => ?_, fun q => ?_, fun q hq => ?_⟩
  · have h0 := natAbs_max_sub_max s
    have h1 := hG s
    have := hmod (B (leftBrick s) - R (leftBrick s))
    have := hmod (B (rightBrick s) - R (rightBrick s))
    have := hmod (R (leftBrick s) + B (leftBrick s))
    have := hmod (R (rightBrick s) + B (rightBrick s))
    have hBB : (B (leftBrick s) - B (rightBrick s)).natAbs ≤ 1 := by
      simp only [hB, hd] at h0 ⊢
      omega
    rw [jump, hval, hval]
    simp only [hu, hl]
    omega
  · rw [hval]
    obtain ⟨h₁, h₂⟩ := hdvd q
    rcases max_choice (l q) (min (G q) (u q)) with h | h <;> rw [h]
    · exact h₂
    · rcases min_choice (G q) (u q) with h' | h' <;> rw [h']
      · simp
      · exact h₁
  · rw [hval]
    have := hK q hq
    have := hmod (B q - R q)
    have := hmod (R q + B q)
    have := le_abs_self (G q)
    have := neg_abs_le (G q)
    simp only [hu, hl, hB] at *
    omega

variable {H : ℤ × ℤ →₀ ℤ} {i j : ℤ}

/-- A slide keeps the jumps within `N`. -/
theorem CanSlide.isBounded_slid (hc : CanSlide H i j) (hb : IsBounded N H) :
    IsBounded N (slid H i j) := fun s => by
  by_cases hs : leftBrick s = (i, j + 1) ∨ rightBrick s = (i, j + 1)
  · have b₁ := hb ((i, j), 2)
    have b₂ := hb ((i, j + 1), 2)
    have b₃ := hb ((i + 1, j), 1)
    have b₄ := hb ((i, j + 1), 0)
    have b₅ := hb ((i + 1, j), 2)
    have b₆ := hb ((i, j + 1), 1)
    have b₇ := hb ((i + 1, j + 1), 1)
    obtain ⟨htop, hleft, hright⟩ := hc
    simp only [mul_nonpos_iff] at hleft hright
    simp only [jump, leftBrick, rightBrick, show j + 1 - 1 = j from add_sub_cancel_right _ _,
      show j + 1 + 1 = j + 2 by ring, add_sub_cancel_right] at b₁ b₂ b₃ b₄ b₅ b₆ b₇
    rcases segment_at_brick hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [jump, leftBrick, rightBrick, copyValue_apply, Prod.mk.injEq,
        show j + 1 - 1 = j from add_sub_cancel_right _ _, show j + 1 + 1 = j + 2 by ring,
        show j + 2 - 1 = j + 1 by ring, add_sub_cancel_right, show i - 1 ≠ i by omega,
        show i + 1 ≠ i by omega, show j ≠ j + 1 by omega, show j + 2 ≠ j + 1 by omega, false_and,
        and_false, and_self, if_true, if_false, sub_self] <;>
      omega
  · simp only [not_or] at hs
    simpa [copyValue, jump_single_of_ne hs.1 hs.2] using hb s

/-- A digon merge keeps the jumps within `N`. -/
theorem CanMerge.isBounded_merged {δ : ℤ} {m : ℕ} (hc : CanMerge H i j δ m) (hb : IsBounded N H) :
    IsBounded N (merged H i j) := fun s => by
  by_cases hs : leftBrick s = (i, j + 1) ∨ rightBrick s = (i, j + 1)
  · have b₁ := hb ((i, j + 2), 1)
    have b₂ := hb ((i, j), 2)
    have b₃ := hb ((i + 1, j + 1), 2)
    have b₄ := hb ((i + 1, j), 1)
    obtain ⟨-, -, -, hleft, hright, ⟨hl₁, hl₂⟩, hr₁, hr₂⟩ := hc
    simp only [jump, leftBrick, rightBrick, show j + 1 + 1 = j + 2 by ring,
      add_sub_cancel_right] at b₁ b₂ b₃ b₄
    rcases segment_at_brick hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [jump, leftBrick, rightBrick, copyValue_apply, Prod.mk.injEq,
        show j + 1 - 1 = j from add_sub_cancel_right _ _, show j + 1 + 1 = j + 2 by ring,
        show j + 2 - 1 = j + 1 by ring, add_sub_cancel_right, show i - 1 ≠ i by omega,
        show i + 1 ≠ i by omega, show j ≠ j + 1 by omega, show j + 2 ≠ j + 1 by omega, false_and,
        and_false, and_self, if_true, if_false, sub_self] <;>
      omega
  · simp only [not_or] at hs
    simpa [copyValue, jump_single_of_ne hs.1 hs.2] using hb s

/-- Both squares of a switch keep the jumps within `N`, where the strands allow them. -/
theorem IsSwitchWindow.isBounded_add_single {p : ℤ × ℤ} (hw : IsSwitchWindow N H p)
    (hb : IsBounded N H) {m : ℤ}
    (hm : m = 1 ∨ m = -1 ∧ H (lowerRight p) < H p ∧ H (lowerLeft p) - H p < N) :
    IsBounded N (H + Finsupp.single p m) := fun s => by
  by_cases hs : leftBrick s = p ∨ rightBrick s = p
  · have b := hb (p, 1)
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hw
    obtain ⟨i, j⟩ := p
    simp only [lowerLeft, lowerRight, upperLeft, upperRight, above, below, jump, leftBrick,
      rightBrick] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ hm b
    rcases segment_at_brick hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [jump, leftBrick, rightBrick] <;> omega
  · simp only [not_or] at hs
    simpa [jump_add, jump_single_of_ne hs.1 hs.2] using hb s

end Brick

end GlFoam
