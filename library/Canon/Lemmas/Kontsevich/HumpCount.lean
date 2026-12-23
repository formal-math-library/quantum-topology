/-
The number of horizontal chords of the hump at a regular height.
-/
import Mathlib.Data.Set.Card
import Canon.Lemmas.Kontsevich.HumpCross
import Canon.Lemmas.Kontsevich.MorseLinks

/-!
# Counting the horizontal chords of the hump

The hump `s ↦ (cos s, 0, sin s + cos² s - 1/2)` has the critical values `-3/2` (the minimum),
`1/2` (the local minimum) and `3/4` (the two maxima).  A level strictly between `1/2` and `3/4`
meets it in four points, which give six horizontal chords; a level strictly between `-3/2` and
`1/2` meets it in two points, which give one chord.  Hence the number of summands of the part of
degree `m` of the Kontsevich integral of the hump at `m` regular levels is `6 ^ k`, where `k` is
the number of levels above `1/2`: for two levels `36`, `6` or `1`.

## Main results

* `Kontsevich.ncard_humpLevel`: four points of a level above the local minimum and two below it.
* `Kontsevich.ncard_isHumpChord`: six chords above the local minimum and one below it.
* `Kontsevich.ncard_humpPairings`: the number of choices of a chord at each of `m` levels.
* `Kontsevich.ncard_humpPairings_two`: `36`, `6` or `1` choices for two levels.
-/

open Set Real

noncomputable section

namespace Kontsevich

/-! ### Between the local minimum and the maxima -/

/-- The chords that join two of the four points of a level between `1/2` and `3/4` are
distinct. -/
theorem humpChord_injective {τ : ℝ} (h1 : 1 / 2 < τ) (h2 : τ < 3 / 4) :
    Function.Injective (humpChord τ) := by
  intro u v h
  have hm := (strictMono_humpPoint h1 h2).injective
  have e1 : humpPoint u.1 τ = humpPoint v.1 τ := congrArg (fun q => q.1.2) h
  have e2 : humpPoint u.2 τ = humpPoint v.2 τ := congrArg (fun q => q.2.2) h
  exact Prod.ext (hm e1) (hm e2)

/-- There are six pairs `i < j` of numbers below four. -/
theorem ncard_fin_four_lt : {u : Fin 4 × Fin 4 | u.1 < u.2}.ncard = 6 := by
  rw [Set.ncard_eq_toFinset_card']
  decide

/-- The hump has six horizontal chords at a height between `1/2` and `3/4`. -/
theorem ncard_isHumpChord_of_half_lt {τ : ℝ} (h1 : 1 / 2 < τ) (h2 : τ < 3 / 4) :
    {q | IsHumpChord τ q}.ncard = 6 := by
  have hset : {q | IsHumpChord τ q} = humpChord τ '' {u : Fin 4 × Fin 4 | u.1 < u.2} := by
    ext q
    rw [Set.mem_ofPred_eq, isHumpChord_iff h1 h2, Set.mem_image]
    exact ⟨fun ⟨u, hu, e⟩ => ⟨u, hu, e.symm⟩, fun ⟨u, hu, e⟩ => ⟨u, hu, e.symm⟩⟩
  rw [hset, Set.ncard_image_of_injective _ (humpChord_injective h1 h2), ncard_fin_four_lt]

/-- The hump has four points at a height between `1/2` and `3/4`. -/
theorem ncard_humpLevel_of_half_lt {τ : ℝ} (h1 : 1 / 2 < τ) (h2 : τ < 3 / 4) :
    {s : ℝ | (0 ≤ s ∧ s < 2 * π) ∧ humpHeight s = τ}.ncard = 4 := by
  have hset : {s : ℝ | (0 ≤ s ∧ s < 2 * π) ∧ humpHeight s = τ} =
      (fun i : Fin 4 => humpPoint i τ) '' Set.univ := by
    ext s
    constructor
    · rintro ⟨hs, h⟩
      obtain ⟨i, hi⟩ := exists_eq_humpPoint h1 h2 ⟨hs.1, hs.2⟩ h
      exact ⟨i, Set.mem_univ i, hi.symm⟩
    · rintro ⟨i, -, rfl⟩
      have hi := humpPoint_mem_Ioo h1 h2 i
      exact ⟨⟨hi.1.le, by linarith [hi.2, Real.pi_pos]⟩, humpHeight_humpPoint h1 h2 i⟩
  rw [hset, Set.ncard_image_of_injective _ (strictMono_humpPoint h1 h2).injective,
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-! ### Below the local minimum -/

/-- Below the height `1/2` the discriminant `√(3 - 4τ)` exceeds one. -/
theorem one_lt_humpDisc {τ : ℝ} (h : τ < 1 / 2) : 1 < humpDisc τ := by
  unfold humpDisc
  rw [Real.lt_sqrt zero_le_one]
  linarith

/-- Above the height `-3/2` the discriminant `√(3 - 4τ)` is less than three. -/
theorem humpDisc_lt_three {τ : ℝ} (h : -3 / 2 < τ) : humpDisc τ < 3 := by
  unfold humpDisc
  rw [Real.sqrt_lt' (by norm_num)]
  linarith

/-- The points of the hump at a height `τ` between `-3/2` and `1/2` are the two points of the
period at which `sin s = (1 - √(3 - 4τ)) / 2`. -/
theorem humpHeight_eq_iff_of_lt_half {τ : ℝ} (h1 : -3 / 2 < τ) (h2 : τ < 1 / 2) {s : ℝ}
    (hs : s ∈ Ico 0 (2 * π)) :
    humpHeight s = τ ↔ s = downFoot (humpSinLow τ) ∨ s = upFoot (humpSinLow τ) := by
  have hd1 := one_lt_humpDisc h2
  have hd3 := humpDisc_lt_three h1
  have hu1 : -1 < humpSinLow τ := by unfold humpSinLow; linarith
  have hu0 : humpSinLow τ < 0 := by unfold humpSinLow; linarith
  rw [humpHeight_eq_iff (by linarith)]
  constructor
  · rintro (h | h)
    · exact (eq_upFoot_or_eq_downFoot hs.1 hs.2 h).symm
    · have := Real.sin_le_one s
      rw [h, humpSinHigh] at this
      linarith
  · rintro (rfl | rfl)
    · exact Or.inl (sin_downFoot hu1.le (by linarith))
    · exact Or.inl (sin_upFoot hu1.le (by linarith))

/-- The hump has one horizontal chord at a height `τ` between `-3/2` and `1/2`: it joins the
two points of the level. -/
theorem isHumpChord_iff_of_lt_half {τ : ℝ} (h1 : -3 / 2 < τ) (h2 : τ < 1 / 2)
    (q : (Fin 1 × ℝ) × (Fin 1 × ℝ)) :
    IsHumpChord τ q ↔ q = ((0, downFoot (humpSinLow τ)), (0, upFoot (humpSinLow τ))) := by
  have hd1 := one_lt_humpDisc h2
  have hd3 := humpDisc_lt_three h1
  have hu1 : -1 < humpSinLow τ := by unfold humpSinLow; linarith
  have hu0 : humpSinLow τ < 0 := by unfold humpSinLow; linarith
  have hlt := downFoot_lt_upFoot hu1 hu0
  have hda : downFoot (humpSinLow τ) ∈ Ico 0 (2 * π) :=
    ⟨(downFoot_pos (by linarith)).le, downFoot_lt_two_pi hu1⟩
  have hua : upFoot (humpSinLow τ) ∈ Ico 0 (2 * π) :=
    ⟨upFoot_nonneg hu1, upFoot_lt_two_pi (by linarith)⟩
  constructor
  · rintro ⟨ha, hb, hha, hhb, hlt'⟩
    rw [toLex_lt_toLex_fin_one] at hlt'
    rw [humpHeight_eq_iff_of_lt_half h1 h2 ⟨ha.1, ha.2⟩] at hha
    rw [humpHeight_eq_iff_of_lt_half h1 h2 ⟨hb.1, hb.2⟩] at hhb
    have e1 : q.1.2 = downFoot (humpSinLow τ) := by
      rcases hha with e | e
      · exact e
      · rcases hhb with e' | e' <;> rw [e, e'] at hlt' <;> linarith
    have e2 : q.2.2 = upFoot (humpSinLow τ) := by
      rcases hhb with e | e
      · rw [e1, e] at hlt'
        exact absurd hlt' (lt_irrefl _)
      · exact e
    exact Prod.ext (Prod.ext (Subsingleton.elim _ _) e1) (Prod.ext (Subsingleton.elim _ _) e2)
  · rintro rfl
    refine ⟨⟨hda.1, hda.2⟩, ⟨hua.1, hua.2⟩,
      (humpHeight_eq_iff_of_lt_half h1 h2 hda).2 (Or.inl rfl),
      (humpHeight_eq_iff_of_lt_half h1 h2 hua).2 (Or.inr rfl), ?_⟩
    rw [toLex_lt_toLex_fin_one]
    exact hlt

/-- The hump has one horizontal chord at a height between `-3/2` and `1/2`. -/
theorem ncard_isHumpChord_of_lt_half {τ : ℝ} (h1 : -3 / 2 < τ) (h2 : τ < 1 / 2) :
    {q | IsHumpChord τ q}.ncard = 1 := by
  have hset : {q | IsHumpChord τ q} =
      {((0, downFoot (humpSinLow τ)), (0, upFoot (humpSinLow τ)))} := by
    ext q
    rw [Set.mem_ofPred_eq, isHumpChord_iff_of_lt_half h1 h2, Set.mem_singleton_iff]
  rw [hset, Set.ncard_singleton]

/-- The hump has two points at a height between `-3/2` and `1/2`. -/
theorem ncard_humpLevel_of_lt_half {τ : ℝ} (h1 : -3 / 2 < τ) (h2 : τ < 1 / 2) :
    {s : ℝ | (0 ≤ s ∧ s < 2 * π) ∧ humpHeight s = τ}.ncard = 2 := by
  have hd1 := one_lt_humpDisc h2
  have hd3 := humpDisc_lt_three h1
  have hu1 : -1 < humpSinLow τ := by unfold humpSinLow; linarith
  have hu0 : humpSinLow τ < 0 := by unfold humpSinLow; linarith
  have hda : downFoot (humpSinLow τ) ∈ Ico 0 (2 * π) :=
    ⟨(downFoot_pos (by linarith)).le, downFoot_lt_two_pi hu1⟩
  have hua : upFoot (humpSinLow τ) ∈ Ico 0 (2 * π) :=
    ⟨upFoot_nonneg hu1, upFoot_lt_two_pi (by linarith)⟩
  have hset : {s : ℝ | (0 ≤ s ∧ s < 2 * π) ∧ humpHeight s = τ} =
      {downFoot (humpSinLow τ), upFoot (humpSinLow τ)} := by
    ext s
    constructor
    · rintro ⟨hs, h⟩
      exact (humpHeight_eq_iff_of_lt_half h1 h2 ⟨hs.1, hs.2⟩).1 h
    · rintro (rfl | rfl)
      · exact ⟨⟨hda.1, hda.2⟩, (humpHeight_eq_iff_of_lt_half h1 h2 hda).2 (Or.inl rfl)⟩
      · exact ⟨⟨hua.1, hua.2⟩, (humpHeight_eq_iff_of_lt_half h1 h2 hua).2 (Or.inr rfl)⟩
  rw [hset, Set.ncard_pair (downFoot_lt_upFoot hu1 hu0).ne]

/-! ### Regular levels -/

/-- The number of points of the hump at a regular height: four above the local minimum `1/2`,
two below it. -/
theorem ncard_humpLevel {τ : ℝ} (h1 : -3 / 2 < τ) (h2 : τ < 3 / 4) (h : τ ≠ 1 / 2) :
    {s : ℝ | (0 ≤ s ∧ s < 2 * π) ∧ humpHeight s = τ}.ncard = if 1 / 2 < τ then 4 else 2 := by
  split_ifs with h'
  · exact ncard_humpLevel_of_half_lt h' h2
  · exact ncard_humpLevel_of_lt_half h1 (lt_of_le_of_ne (not_lt.1 h') h)

/-- The number of horizontal chords of the hump at a regular height: six above the local
minimum `1/2`, one below it. -/
theorem ncard_isHumpChord {τ : ℝ} (h1 : -3 / 2 < τ) (h2 : τ < 3 / 4) (h : τ ≠ 1 / 2) :
    {q | IsHumpChord τ q}.ncard = if 1 / 2 < τ then 6 else 1 := by
  split_ifs with h'
  · exact ncard_isHumpChord_of_half_lt h' h2
  · exact ncard_isHumpChord_of_lt_half h1 (lt_of_le_of_ne (not_lt.1 h') h)

/-- The number of ways to choose an element in each of finitely many finite nonempty sets is the
product of their numbers of elements. -/
theorem ncard_setOf_forall_mem {ι α : Type*} [Fintype ι] (S : ι → Set α) (c : ι → ℕ)
    (h : ∀ i, (S i).ncard = c i) (hc : ∀ i, c i ≠ 0) :
    {P : ι → α | ∀ i, P i ∈ S i}.ncard = ∏ i, c i := by
  have hset : {P : ι → α | ∀ i, P i ∈ S i} = Set.pi Set.univ S := by
    ext P
    simp [Set.mem_pi]
  have e : ∀ i, (S i).encard = (c i : ℕ∞) := fun i => by
    rw [← h i]
    exact ((Set.finite_of_ncard_ne_zero (by rw [h i]; exact hc i)).cast_ncard_eq).symm
  rw [hset, Set.ncard_def, Set.encard_pi_eq_prod_encard]
  simp_rw [e]
  rw [← Nat.cast_prod]
  exact ENat.toNat_natCast _

/-- The number of ways to choose a horizontal chord of the hump at each of `m` regular heights:
a factor six for each height above the local minimum `1/2`. -/
theorem ncard_humpPairings {m : ℕ} (τ : Fin m → ℝ)
    (h : ∀ j, -3 / 2 < τ j ∧ τ j < 3 / 4 ∧ τ j ≠ 1 / 2) :
    {P : Fin m → (Fin 1 × ℝ) × (Fin 1 × ℝ) | ∀ j, IsHumpChord (τ j) (P j)}.ncard =
      ∏ j, if 1 / 2 < τ j then 6 else 1 := by
  refine ncard_setOf_forall_mem (fun j => {q | IsHumpChord (τ j) q}) _
    (fun j => ncard_isHumpChord (h j).1 (h j).2.1 (h j).2.2) fun j => ?_
  split_ifs <;> norm_num

/-- The number of ways to choose a horizontal chord of the hump at each of two regular heights
`t₂ < t₁`: `36` when both lie above the local minimum `1/2`, `6` when only the upper one does,
and `1` when both lie below it. -/
theorem ncard_humpPairings_two {t₁ t₂ : ℝ} (h1 : -3 / 2 < t₂) (h12 : t₂ < t₁) (h2 : t₁ < 3 / 4)
    (hne₁ : t₁ ≠ 1 / 2) (hne₂ : t₂ ≠ 1 / 2) :
    {P : Fin 2 → (Fin 1 × ℝ) × (Fin 1 × ℝ) | ∀ j, IsHumpChord (![t₁, t₂] j) (P j)}.ncard =
      if 1 / 2 < t₂ then 36 else if 1 / 2 < t₁ then 6 else 1 := by
  rw [ncard_humpPairings]
  · rw [Fin.prod_univ_two]
    by_cases ha : 1 / 2 < t₂
    · rw [if_pos ha, if_pos (show 1 / 2 < (![t₁, t₂] : Fin 2 → ℝ) 0 from ha.trans h12),
        if_pos (show 1 / 2 < (![t₁, t₂] : Fin 2 → ℝ) 1 from ha)]
      norm_num
    · rw [if_neg ha, if_neg (show ¬1 / 2 < (![t₁, t₂] : Fin 2 → ℝ) 1 from ha), mul_one]
      by_cases hb : 1 / 2 < t₁
      · rw [if_pos hb, if_pos (show 1 / 2 < (![t₁, t₂] : Fin 2 → ℝ) 0 from hb)]
      · rw [if_neg hb, if_neg (show ¬1 / 2 < (![t₁, t₂] : Fin 2 → ℝ) 0 from hb)]
  · intro j
    fin_cases j
    · exact ⟨h1.trans h12, h2, hne₁⟩
    · exact ⟨h1, h12.trans h2, hne₂⟩

end Kontsevich
