/-
Changes along the boundaries of buildings.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Trails

/-!
# Changes along the boundaries of buildings

What is known of the changes of the coordinates along the arcs of discs gives the same for
buildings. Here the chords are abstract: some are long, the others short, and a disc with a short
top has short ends.

## Main results

* `KnotContact.Thin.sum_letters_le`: the lengths of the letters.
* `KnotContact.Thin.abs_sum_arcChange_le`: small changes add up.
* `KnotContact.Thin.letters_of_rest`: buildings of discs with one end, and half turns.
-/

open Finset

noncomputable section

namespace KnotContact.Thin

variable {X : Type} {discs : X → ∀ k, (Fin k → X) → (Fin (k + 1) → Fin 3 → ℤ) → Prop}
  {left right : X → Fin 3 → ℝ}

/-- What the ends of a disc have together at most as its top, the letters of a building have, too. -/
theorem sum_letters_le {len : X → ℝ} (hlen : ∀ c k e A, discs c k e A → ∑ i, len (e i) ≤ len c)
    {c : X} {k : ℕ} {e : Fin k → X} {A : Fin (k + 1) → Fin 3 → ℤ}
    (hw : IsBuildingWord (wordClass X) (fun x => (chordLetter x, 1)) discs c
      (arcWord (wordClass X) A fun i => (chordLetter (e i), 1))) : ∑ i, len (e i) ≤ len c := by
  have h1 := hw.changes_induction (G := ℝ) (f := 0) (φ := 0) (left := 0) (right := 0)
    (P := fun c l _ => (l.map fun x => len x.2).sum ≤ len c) (fun _ _ => by simp)
    (fun c => by simp) fun c k e A hA l g hl => by
      refine le_trans ?_ (hlen c k e A hA)
      rw [List.map_flatten, List.sum_flatten, List.map_ofFn, List.map_ofFn, List.sum_ofFn]
      refine sum_le_sum fun i _ => ?_
      simpa [Function.comp_def] using hl i
  simpa [List.sum_ofFn, List.map_ofFn, Function.comp_def] using h1

/-- **Small changes add up.**  Let `B c` bound the changes along the arcs of each disc with the top
`c`, together with the bounds of its ends, if the disc joins short chords, or long ones.  Then it
bounds the changes along the arcs of buildings. -/
theorem abs_sum_arcChange_le {f : (Fin 3 → ℝ) → ℝ} {φ : ℤ × ℤ →+ ℝ} {len B : X → ℝ}
    (hf : ∀ v n, f (v + turns n) = f v + φ (n 0, n 1)) (hB : ∀ c, 0 ≤ B c)
    (hlen : ∀ c k e A, discs c k e A → ∀ i, len (e i) ≤ len c)
    (h1 : ∀ c k e A, discs c k e A → ∀ i j, 1 ≤ len (e i) → 1 ≤ len (e j) → i = j)
    (h : ∀ c k e A, discs c k e A → (len c < 1 ∨ ∃ i, 1 ≤ len (e i)) →
      ∑ j, |arcChange f left right c e A j| + ∑ i, B (e i) ≤ B c)
    {c : X} {k : ℕ} {e : Fin k → X} {A : Fin (k + 1) → Fin 3 → ℤ}
    (hw : IsBuildingWord (wordClass X) (fun x => (chordLetter x, 1)) discs c
      (arcWord (wordClass X) A fun i => (chordLetter (e i), 1)))
    (hc : len c < 1 ∨ ∃ i, 1 ≤ len (e i)) (i : Fin (k + 1)) :
    |∑ j ∈ Iic i, arcChange f left right c e A j| ≤ B c := by
  have key := hw.changes_induction hf (left := left) (right := right)
    (P := fun c l g => (∀ q ∈ l, len q.2 ≤ len c) ∧ ((len c < 1 ∨ ∃ q ∈ l, 1 ≤ len q.2) →
      (∀ q ∈ l, |q.1| ≤ B c) ∧ |g| ≤ B c)) (fun c => by simp [hB]) ?_
  · obtain ⟨h2, h3⟩ := key.2 (hc.imp id fun ⟨i, hi⟩ => ⟨_, List.mem_ofFn.2 ⟨i, rfl⟩, hi⟩)
    cases i using Fin.lastCases with
    | last =>
      rwa [show Iic (Fin.last k) = univ by ext; simp [Fin.le_last]]
    | cast i => exact h2 _ (List.mem_ofFn.2 ⟨i, rfl⟩)
  · intro c k e A hd l g ih
    have hl {q : ℝ × X} : q ∈ (List.ofFn fun i => (l i).map (Prod.map
        (∑ j ∈ Iic i.castSucc, arcChange f left right c e A j + ∑ j ∈ Iio i, g j + ·) id)).flatten ↔
        ∃ i, ∃ p ∈ l i, (∑ j ∈ Iic i.castSucc, arcChange f left right c e A j +
          ∑ j ∈ Iio i, g j + p.1, p.2) = q := by
      simp only [List.mem_flatten, List.mem_ofFn', Set.mem_range, exists_exists_eq_and,
        List.mem_map, Prod.map, id]
    refine ⟨fun q hq => ?_, fun hc => ?_⟩
    · obtain ⟨i, p, hp, rfl⟩ := hl.1 hq
      exact ((ih i).1 p hp).trans (hlen c k e A hd i)
    have h2 : len c < 1 ∨ ∃ i, 1 ≤ len (e i) := hc.imp id fun ⟨q, hq, hq1⟩ => by
      obtain ⟨i, p, hp, rfl⟩ := hl.1 hq
      exact ⟨i, hq1.trans ((ih i).1 p hp)⟩
    have h3 (i : Fin k) := (ih i).2 (by
      refine or_iff_not_imp_left.2 fun hi => ?_
      rw [not_lt] at hi
      obtain ⟨q, hq, hq1⟩ := hc.resolve_left (hi.trans (hlen c k e A hd i)).not_gt
      obtain ⟨i', p, hp, rfl⟩ := hl.1 hq
      obtain rfl := h1 c k e A hd i i' hi (hq1.trans ((ih i').1 p hp))
      exact ⟨p, hp, hq1⟩)
    have h4 (s : Finset (Fin (k + 1))) : |∑ j ∈ s, arcChange f left right c e A j| ≤
        ∑ j, |arcChange f left right c e A j| :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _)
    have h5 (s : Finset (Fin k)) : |∑ i ∈ s, g i| ≤ ∑ i ∈ s, B (e i) :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (h3 i).2)
    have h6 := h c k e A hd h2
    refine ⟨fun q hq => ?_, (abs_add_le _ _).trans ((add_le_add (h4 _) (h5 _)).trans h6)⟩
    obtain ⟨i, p, hp, rfl⟩ := hl.1 hq
    have h7 : ∑ j ∈ Iio i, B (e j) + B (e i) ≤ ∑ j, B (e j) := by
      rw [add_comm, ← sum_insert (f := fun j => B (e j)) (by simp)]
      exact sum_le_univ_sum_of_nonneg fun _ => hB _
    refine (abs_add_three _ _ _).trans ?_
    linarith [h4 (Iic i.castSucc), h5 (Iio i), (h3 i).1 p hp]

/-- The letters of a building that joins a long chord to short ones over strands at rest. -/
theorem letters_of_rest {f : (Fin 3 → ℝ) → ℝ × ℝ} {φ : ℤ × ℤ →+ ℝ × ℝ} {long : X → Prop}
    {rest : ℤˣ → X → Prop} {height B : X → ℝ} {b : ℝ}
    (hf : ∀ v n, f (v + turns n) = f v + φ (n 0, n 1))
    (hB : ∀ c, B c ∈ Set.Icc 0 b) (hrest : ∀ σ c, rest σ c → ¬ long c → height c ≠ 0)
    (h0 : ∀ c k e A, discs c k e A → (long c → ∃ i, long (e i)) →
      (∑ j, arcChange f left right c e A j).1 = 0)
    (h1 : ∀ c k e A, discs c k e A → ¬ long c → ∀ i, ¬ long (e i))
    (h2 : ∀ c k e A, discs c k e A → (long c → ∃ i, long (e i)) → ∀ σ, rest σ c →
      k = 1 ∧ ∀ i, rest σ (e i) ∧ ∑ j, |(arcChange f left right c e A j).2| + B (e i) ≤ B c ∧
        (¬ long c → 0 < height c * height (e i)))
    (h3 : ∀ c k e A, discs c k e A → long c → (∀ i, ¬ long (e i)) → ∀ σ : ℤˣ, rest σ c →
      (∑ j, arcChange f left right c e A j).1 = σ * Real.pi → k ≤ 1 ∧ ∃ δ : ℤˣ,
        (∀ i, rest σ (e i) ∧ 0 < δ * height (e i)) ∧
          ∀ j, 3 * b < δ * (arcChange f left right c e A j).2)
    {c : X} {k : ℕ} {e : Fin k → X} {A : Fin (k + 1) → Fin 3 → ℤ}
    (hw : IsBuildingWord (wordClass X) (fun x => (chordLetter x, 1)) discs c
      (arcWord (wordClass X) A fun i => (chordLetter (e i), 1)))
    (hc : long c) (he : ∀ i, ¬ long (e i)) {σ : ℤˣ} (hσ : rest σ c)
    (hs : (∑ j, arcChange f left right c e A j).1 = σ * Real.pi) :
    k ≤ 1 ∧ ∃ δ : ℤˣ, (∀ i, 0 < δ * height (e i)) ∧
      ∀ j, b < δ * (arcChange f left right c e A j).2 := by
  have hδ (δ : ℤˣ) (a : ℝ) : -|a| ≤ δ * a := by
    obtain rfl | rfl := Int.units_eq_one_or δ <;> simp [neg_abs_le, le_abs_self]
  have hpos {x y z : ℝ} (h : 0 < x * y) (h' : 0 < y * z) : 0 < x * z := by
    have := mul_pos h h'
    rw [show x * y * (y * z) = y ^ 2 * (x * z) by ring] at this
    exact pos_of_mul_pos_right this (sq_nonneg _)
  have hI : Iic (0 : Fin 1).castSucc = {0} := rfl
  have hflat (F : Fin 2 → ℝ × ℝ) (l : Fin 1 → List ((ℝ × ℝ) × X)) (g : Fin 1 → ℝ × ℝ) :
      (List.ofFn fun i => (l i).map (Prod.map
        (∑ j ∈ Iic i.castSucc, F j + ∑ j ∈ Iio i, g j + ·) id)).flatten =
          (l 0).map (Prod.map (F 0 + ·) id) := by
    rw [List.ofFn_succ, List.ofFn_zero, List.flatten_singleton, hI, sum_singleton,
      show Iio (0 : Fin 1) = ∅ from rfl, sum_empty, add_zero]
  have key := hw.changes_induction hf (left := left) (right := right)
    (P := fun c l g => (¬ long c → g.1 = 0 ∧ ∀ σ, rest σ c → ∃ p x, l = [(p, x)] ∧ |p.2| ≤ B c ∧
        |g.2 - p.2| ≤ B c ∧ 0 < height c * height x) ∧
      (long c → (∀ q ∈ l, ¬ long q.2) → ∀ σ : ℤˣ, g.1 = σ * Real.pi → rest σ c → ∃ δ : ℤˣ,
        l = [] ∧ 2 * b - B c < δ * g.2 ∨ ∃ p x, l = [(p, x)] ∧ 0 < δ * height x ∧
          2 * b - B c < δ * p.2 ∧ 2 * b - B c < δ * (g.2 - p.2))) ?_ ?_
  · obtain ⟨δ, ⟨h4, h5⟩ | ⟨p, x, h4, h5, h6, h7⟩⟩ :=
      key.2 hc (by simpa [List.mem_ofFn'] using he) σ hs hσ
    · obtain rfl : k = 0 := List.ofFn_eq_nil_iff.1 h4
      refine ⟨zero_le_one, δ, finZeroElim, fun j => ?_⟩
      rw [Fin.sum_univ_one] at h5
      rw [show j = 0 from Fin.fin_one_eq_zero j]
      linarith [(hB c).2]
    · obtain rfl : k = 1 := by simpa using congrArg List.length h4
      rw [List.ofFn_succ, List.ofFn_zero, List.singleton_inj, hI, sum_singleton,
        Prod.mk.injEq] at h4
      obtain ⟨rfl, rfl⟩ := h4
      rw [Fin.sum_univ_two, Prod.snd_add, add_sub_cancel_left] at h7
      refine ⟨le_rfl, δ, fun i => ?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
      · rwa [show i = 0 from Fin.fin_one_eq_zero i]
      · linarith [(hB c).2]
      · linarith [(hB c).2]
  · refine fun c => ⟨fun hc => ⟨rfl, fun σ hσ =>
        ⟨0, c, rfl, ?_, ?_, mul_self_pos.2 (hrest σ c hσ hc)⟩⟩,
      fun hc h => absurd hc (h (0, c) (List.mem_singleton_self _))⟩ <;> simpa using (hB c).1
  · intro c k e A hd l g ih
    have h4 (h : ∀ i, ¬ long (e i)) : (∑ i, g i).1 = 0 := by
      rw [Prod.fst_sum]
      exact sum_eq_zero fun i _ => ((ih i).1 (h i)).1
    refine ⟨fun hc => ⟨?_, fun σ hσ => ?_⟩, fun hc hl σ hg hσ => ?_⟩
    · rw [Prod.fst_add, h0 c k e A hd fun h => absurd h hc, h4 (h1 c k e A hd hc), add_zero]
    · obtain ⟨rfl, h5⟩ := h2 c k e A hd (fun h => absurd h hc) σ hσ
      obtain ⟨h6, h7, h8⟩ := h5 0
      obtain ⟨p, x, h9, h10, h11, h12⟩ := ((ih 0).1 (h1 c 1 e A hd hc 0)).2 σ h6
      rw [Fin.sum_univ_two] at h7
      refine ⟨_, x, (hflat _ l g).trans (congrArg _ h9), ?_, ?_, ?_⟩
      · refine (abs_add_le _ _).trans ?_
        linarith [abs_nonneg (arcChange f left right c e A 1).2]
      · rw [Fin.sum_univ_two, Fin.sum_univ_one]
        refine (congrArg _ ?_).trans_le ((abs_add_le (arcChange f left right c e A 1).2
          ((g 0).2 - p.2)).trans ?_)
        · simp
          ring
        · linarith [abs_nonneg (arcChange f left right c e A 0).2]
      · exact hpos (h8 hc) h12
    · by_cases hl' : ∃ i, long (e i)
      · obtain ⟨rfl, h5⟩ := h2 c k e A hd (fun _ => hl') σ hσ
        obtain ⟨h6, h7, -⟩ := h5 0
        have h8 : long (e 0) := by
          obtain ⟨i, hi⟩ := hl'
          rwa [show i = 0 from Fin.fin_one_eq_zero i] at hi
        rw [hflat] at hl ⊢
        rw [Prod.fst_add, h0 c 1 e A hd fun _ => hl', zero_add, Fin.sum_univ_one] at hg
        rw [Fin.sum_univ_two] at h7
        have h9 (q) (hq : q ∈ l 0) : ¬ long q.2 := hl
          (Prod.map (arcChange f left right c e A 0 + ·) id q) (List.mem_map.2 ⟨q, hq, rfl⟩)
        obtain ⟨δ, h9⟩ := (ih 0).2 h8 h9 σ hg h6
        refine ⟨δ, h9.imp (fun h => ⟨?_, ?_⟩) fun ⟨p, x, h9, h10, h11, h12⟩ =>
          ⟨_, x, congrArg _ h9, h10, ?_, ?_⟩⟩
        · rw [h.1, List.map_nil]
        · rw [Fin.sum_univ_two, Fin.sum_univ_one, Prod.snd_add, Prod.snd_add]
          linarith [h.2, hδ δ (arcChange f left right c e A 0).2,
            hδ δ (arcChange f left right c e A 1).2]
        · change _ < δ * ((arcChange f left right c e A 0).2 + p.2)
          linarith [hδ δ (arcChange f left right c e A 0).2,
            abs_nonneg (arcChange f left right c e A 1).2]
        · change _ < δ * ((∑ j, arcChange f left right c e A j + ∑ i, g i).2 -
            ((arcChange f left right c e A 0).2 + p.2))
          rw [Fin.sum_univ_two, Fin.sum_univ_one, Prod.snd_add, Prod.snd_add]
          linarith [hδ δ (arcChange f left right c e A 1).2,
            abs_nonneg (arcChange f left right c e A 0).2]
      · push Not at hl'
        rw [Prod.fst_add, h4 hl', add_zero] at hg
        obtain ⟨hk, δ, h5, h6⟩ := h3 c k e A hd hc hl' σ hσ hg
        refine ⟨δ, ?_⟩
        obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
        · refine .inl ⟨rfl, ?_⟩
          rw [Fin.sum_univ_one, Fin.sum_univ_zero, add_zero]
          linarith [h6 0, (hB c).1, (hB c).1.trans (hB c).2]
        · obtain ⟨h7, h8⟩ := h5 0
          obtain ⟨p, x, h9, h10, h11, h12⟩ := ((ih 0).1 (hl' 0)).2 σ h7
          refine .inr ⟨_, x, (hflat _ l g).trans (congrArg _ h9), ?_, ?_, ?_⟩
          · exact hpos h8 h12
          · change _ < δ * ((arcChange f left right c e A 0).2 + p.2)
            linarith [h6 0, hδ δ p.2, (hB c).1, (hB (e 0)).2]
          · change _ < δ * ((∑ j, arcChange f left right c e A j + ∑ i, g i).2 -
              ((arcChange f left right c e A 0).2 + p.2))
            rw [Fin.sum_univ_two, Fin.sum_univ_one, Prod.snd_add, Prod.snd_add]
            linarith [h6 1, hδ δ ((g 0).2 - p.2), (hB c).1, (hB (e 0)).2]

end KnotContact.Thin
