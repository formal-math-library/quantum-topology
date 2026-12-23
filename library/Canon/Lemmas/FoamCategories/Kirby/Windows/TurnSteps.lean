/-
One step of one of two turns.
-/
import Canon.Lemmas.FoamCategories.Kirby.Windows.Turns

/-!
# Steps of turns

A turn reaches on to one more segment in one window.  The word along that segment stays up to
moves, or gains a small circle if it is the first segment of the component: a slide or a birth.
The words through the segments close no circle, but at a first segment just reached.

## Main definitions

* `FoamCat.Turn.next`: a turn that has reached on by one segment.

## Main results

* `FoamCat.TangleMarking.isWindowChange_left`, `FoamCat.TangleMarking.isWindowChange_right`.
* `FoamCat.TangleMarking.exists_circles_left`, `FoamCat.TangleMarking.exists_circles_right`:
  the words along the segment that changes.
* `FoamCat.TangleMarking.isCapsCups_layerThrough`: no circle.
-/

open Diagram.Layered

namespace FoamCat

open PlanarPiece

variable {r : ℕ}

/-- The turn one segment further. -/
abbrev Turn.next (t : Turn r) : Turn r := { t with reach := t.reach + 1 }

/-- Two caps exchange. -/
theorem wordMove_cap_cap {a c n : ℕ} (hac : a ≤ c) (hc : c + 4 ≤ n) :
    WordMove n [cap a, cap c] [cap (c + 2), cap a] := by
  have h := WordMove.exchange (n := n) (cap a) (cap (c - a))
    (by simp only [place, ins]; omega)
  simpa [place, ins, outs, show a + (c - a) = c by omega,
    show a + 2 + (c - a) = c + 2 by omega] using h

/-- Two cups exchange. -/
theorem wordMove_cup_cup {a c n : ℕ} (hac : a ≤ c) (hc : c ≤ n) :
    WordMove n [cup a, cup (c + 2)] [cup c, cup a] := by
  have h := WordMove.exchange (n := n) (cup a) (cup (c - a))
    (by simp only [place, ins]; omega)
  simpa [place, ins, outs, show a + (c - a) = c by omega,
    show a + 2 + (c - a) = c + 2 by omega] using h

/-- A cup and a cap exchange. -/
theorem wordMove_cup_cap {a c n : ℕ} (hac : a ≤ c) (hc : c + 2 ≤ n) :
    WordMove n [cup a, cap (c + 2)] [cap c, cup a] := by
  have h := WordMove.exchange (n := n) (cup a) (cap (c - a))
    (by simp only [place, ins]; omega)
  simpa [place, ins, outs, show a + (c - a) = c by omega,
    show a + 2 + (c - a) = c + 2 by omega] using h

namespace TangleMarking

variable {u v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T)
  {m : Fin r → ℕ} {α β : Turn r}

variable {M} in
theorem IsTurnOn.next {t : Turn r} (h : M.IsTurnOn m t)
    (hp : t.reach < (M.path t.comp).length) : M.IsTurnOn m t.next :=
  ⟨h.capAt_le, h.cupAt_le, hp⟩

variable (α β) in
/-- The words at a point of a component. -/
theorem turnWords_at (hα : α.reach ≤ (M.path α.comp).length)
    (hβ : β.reach ≤ (M.path β.comp).length) (i : Fin r) {y : ℕ} (hy : y < (M.path i).length) :
    M.turnWords α β (M.pathPoint i y) =
      (if 1 ≤ β.reach ∧ β.comp = i ∧
          (y = β.reach ∨ β.reach = (M.path β.comp).length ∧ y = 0) then
        [cap (β.capAt + if α.comp = β.comp ∧ 1 ≤ β.reach ∧ β.reach ≤ α.reach then 2 else 0)]
      else []) ++
      (if 1 ≤ α.reach ∧ α.comp = i ∧
          (y = α.reach ∨ α.reach = (M.path α.comp).length ∧ y = 0) then [cap α.capAt] else []) ++
      (if 1 ≤ α.reach ∧ α.comp = i ∧ y = 0 then [cup α.cupAt] else []) ++
      (if 1 ≤ β.reach ∧ β.comp = i ∧ y = 0 then
        [cup (β.cupAt + if α.comp = β.comp ∧ 1 ≤ α.reach then 2 else 0)] else []) := by
  simp only [turnWords, turnCap, turnCup, M.pathPoint_reach_iff i _ hα hy,
    M.pathPoint_reach_iff i _ hβ hy, M.pathPoint_zero_iff i _ hy, Nat.add_zero]

variable (α β) in
/-- The words at the point after a segment: caps that have come so far, and cups after the last. -/
theorem turnWords_next (hα : α.reach ≤ (M.path α.comp).length)
    (hβ : β.reach ≤ (M.path β.comp).length) (i : Fin r) {x : ℕ} (hx : x < (M.path i).length) :
    M.turnWords α β (M.pathPoint i (x + 1)) =
      (if β.comp = i ∧ β.reach = x + 1 then
        [cap (β.capAt + if α.comp = i ∧ β.reach ≤ α.reach then 2 else 0)] else []) ++
      (if α.comp = i ∧ α.reach = x + 1 then [cap α.capAt] else []) ++
      (if α.comp = i ∧ 1 ≤ α.reach ∧ x + 1 = (M.path i).length then [cup α.cupAt] else []) ++
      (if β.comp = i ∧ 1 ≤ β.reach ∧ x + 1 = (M.path i).length then
        [cup (β.cupAt + if α.comp = i ∧ 1 ≤ α.reach then 2 else 0)] else []) := by
  obtain ⟨k, a, a', p⟩ := α
  obtain ⟨l, c, c', q⟩ := β
  simp only at hα hβ ⊢
  by_cases h : x + 1 = (M.path i).length
  · rw [show M.pathPoint i (x + 1) = M.pathPoint i 0 by rw [h, pathPoint_length],
      M.turnWords_at ⟨k, a, a', p⟩ ⟨l, c, c', q⟩ hα hβ i (y := 0) (by omega)]
    by_cases hk : k = i <;> by_cases hl : l = i <;>
      simp only [hk, hl, h, true_and, and_true, false_and, and_false, if_false,
        List.nil_append, List.append_nil] <;>
      (try subst hk) <;> (try subst hl) <;>
      split_ifs <;> first | rfl | (exfalso; omega)
  · rw [M.turnWords_at ⟨k, a, a', p⟩ ⟨l, c, c', q⟩ hα hβ i (y := x + 1) (by omega)]
    by_cases hk : k = i <;> by_cases hl : l = i <;>
      simp only [hk, hl, h, true_and, false_and, and_false, if_false, List.nil_append,
        List.append_nil, Nat.add_one_ne_zero, or_false] <;>
      (try subst hk) <;> (try subst hl) <;>
      split_ifs <;> first | rfl | (exfalso; omega)

variable (α β) in
/-- The words at a point between two segments: caps only. -/
theorem turnWords_between (hα : α.reach ≤ (M.path α.comp).length)
    (hβ : β.reach ≤ (M.path β.comp).length) (i : Fin r) {x : ℕ} (h0 : 0 < x)
    (hx : x < (M.path i).length) :
    M.turnWords α β (M.pathPoint i x) =
      (if β.comp = i ∧ β.reach = x then
        [cap (β.capAt + if α.comp = i ∧ β.reach ≤ α.reach then 2 else 0)] else []) ++
      (if α.comp = i ∧ α.reach = x then [cap α.capAt] else []) := by
  obtain ⟨w, rfl⟩ : ∃ w, x = w + 1 := ⟨x - 1, by omega⟩
  simp [M.turnWords_next α β hα hβ i (x := w) (by omega), show w + 1 ≠ (M.path i).length by omega]

variable (α β) in
/-- The words at a mark: caps of turns that have gone all the way, and the cups. -/
theorem turnWords_mark (hα : α.reach ≤ (M.path α.comp).length)
    (hβ : β.reach ≤ (M.path β.comp).length) (i : Fin r) :
    M.turnWords α β (M.pathPoint i 0) =
      (if β.comp = i ∧ β.reach = (M.path i).length then
        [cap (β.capAt + if α.comp = i ∧ β.reach ≤ α.reach then 2 else 0)] else []) ++
      (if α.comp = i ∧ α.reach = (M.path i).length then [cap α.capAt] else []) ++
      (if α.comp = i ∧ 1 ≤ α.reach then [cup α.cupAt] else []) ++
      (if β.comp = i ∧ 1 ≤ β.reach then
        [cup (β.cupAt + if α.comp = i ∧ 1 ≤ α.reach then 2 else 0)] else []) := by
  have h := M.one_lt_length_path i
  obtain ⟨w, hw⟩ : ∃ w, (M.path i).length = w + 1 := ⟨(M.path i).length - 1, by omega⟩
  rw [← M.pathPoint_length i, hw, M.turnWords_next α β hα hβ i (x := w) (by omega)]
  simp [hw]

/-- The multiplicity before a segment of a component is that of the one before it. -/
theorem startMultiplicity_path (base : Option (Fin r) → ℕ) (ν : ℕ × ℕ → ℕ) (i : Fin r)
    {x w : ℕ} (hx : x < (M.path i).length) (hw : w < (M.path i).length)
    (hxw : x = w + 1 ∨ w + 1 = (M.path i).length ∧ x = 0) {σ : Segment r}
    (hσ : segmentAt T.layers (M.path i)[x] = some σ) :
    startMultiplicity ((M.path i)[x]).1
      (belowMultiplicities u T.layers base ν ((M.path i)[x]).1)
      (aboveMultiplicities u T.layers base ν (((M.path i)[x]).1 + 1)) σ = ν (M.path i)[w] :=
  startMultiplicity_of_follows hσ (M.follows_path i hw hx hxw) fun e => by
    have h := ((M.isCircuit i).1.2.1.getElem_inj_iff).1 e
    have := M.one_lt_length_path i
    omega

section Change

variable (hα : M.IsTurnOn m α) (hβ : M.IsTurnOn m β) {σ : Segment r} {q q' : ℕ → ℤ}

include hα hβ

/-- **A step of the left turn** changes one window. -/
theorem isWindowChange_left (hp : α.reach < (M.path α.comp).length)
    (hσ : segmentAt T.layers (M.path α.comp)[α.reach] = some σ)
    (hq : ∀ i, i ≠ ((M.path α.comp)[α.reach]).1 → i ≠ ((M.path α.comp)[α.reach]).1 + 1 →
      q i = q' i) :
    IsWindowChange u T.layers (cableBase m) (M.path α.comp)[α.reach] σ
      (M.turnMultiplicity m α β) (M.turnMultiplicity m α.next β) (M.turnWords α β)
      (M.turnWords α.next β) q q' where
  config := M.isConfig_turns hα hβ
  config' := M.isConfig_turns (hα.next hp) hβ
  segment := hσ
  shift_eq := hq
  mult_eq s hs := by
    simp only [turnMultiplicity, turnExtra, List.take_succ_eq_append_getElem hp, List.mem_append,
      List.mem_singleton, hs, or_false]
  words_eq P hT hH := by
    obtain ⟨σ', hσ', -, ht, hh⟩ := M.exists_pathSegment α.comp hp
    obtain rfl : σ = σ' := Option.some_injective _ (hσ.symm.trans hσ')
    rw [ht] at hT
    rw [hh] at hH
    have e₁ : M.turnCap α.next 0 P = M.turnCap α 0 P := by
      simp [turnCap, hT, hH]
    have e₂ : M.turnCup α.next 0 P = M.turnCup α 0 P := by
      simp only [turnCup]
      rcases Nat.eq_zero_or_pos α.reach with h | h
      · rw [h] at hT
        simp [hT]
      · simp [show 1 ≤ α.reach from h]
    have e₃ : M.turnCap β
        (if α.next.comp = β.comp ∧ 1 ≤ β.reach ∧ β.reach ≤ α.next.reach then 2 else 0) P =
        M.turnCap β (if α.comp = β.comp ∧ 1 ≤ β.reach ∧ β.reach ≤ α.reach then 2 else 0) P := by
      simp only [turnCap]
      by_cases h : α.comp = β.comp ∧ β.reach = α.reach + 1
      · simp [← h.1, h.2, hH]
      · have key : (α.comp = β.comp ∧ 1 ≤ β.reach ∧ β.reach ≤ α.reach + 1) ↔
            (α.comp = β.comp ∧ 1 ≤ β.reach ∧ β.reach ≤ α.reach) :=
          ⟨fun ⟨hi, h₁, h₂⟩ => ⟨hi, h₁, by have := fun e => h ⟨hi, e⟩; omega⟩,
            fun ⟨hi, h₁, h₂⟩ => ⟨hi, h₁, by omega⟩⟩
        simp only [key]
    have e₄ : M.turnCup β (if α.next.comp = β.comp ∧ 1 ≤ α.next.reach then 2 else 0) P =
        M.turnCup β (if α.comp = β.comp ∧ 1 ≤ α.reach then 2 else 0) P := by
      simp only [turnCup]
      by_cases h : α.comp = β.comp ∧ α.reach = 0
      · rw [h.2] at hT
        simp [← h.1, hT]
      · have key : (α.comp = β.comp ∧ 1 ≤ α.reach + 1) ↔ (α.comp = β.comp ∧ 1 ≤ α.reach) :=
          ⟨fun ⟨hi, _⟩ => ⟨hi, Nat.pos_of_ne_zero fun e => h ⟨hi, e⟩⟩,
            fun ⟨hi, _⟩ => ⟨hi, by omega⟩⟩
        simp only [key]
    simp only [turnWords]
    rw [e₁, e₂, e₃, e₄]

/-- **A step of the right turn** changes one window. -/
theorem isWindowChange_right (hp : β.reach < (M.path β.comp).length)
    (hσ : segmentAt T.layers (M.path β.comp)[β.reach] = some σ)
    (hq : ∀ i, i ≠ ((M.path β.comp)[β.reach]).1 → i ≠ ((M.path β.comp)[β.reach]).1 + 1 →
      q i = q' i) :
    IsWindowChange u T.layers (cableBase m) (M.path β.comp)[β.reach] σ
      (M.turnMultiplicity m α β) (M.turnMultiplicity m α β.next) (M.turnWords α β)
      (M.turnWords α β.next) q q' where
  config := M.isConfig_turns hα hβ
  config' := M.isConfig_turns hα (hβ.next hp)
  segment := hσ
  shift_eq := hq
  mult_eq s hs := by
    simp only [turnMultiplicity, turnExtra, List.take_succ_eq_append_getElem hp, List.mem_append,
      List.mem_singleton, hs, or_false]
  words_eq P hT hH := by
    obtain ⟨σ', hσ', -, ht, hh⟩ := M.exists_pathSegment β.comp hp
    obtain rfl : σ = σ' := Option.some_injective _ (hσ.symm.trans hσ')
    rw [ht] at hT
    rw [hh] at hH
    have e₁ : ∀ d d', M.turnCap β.next d P = M.turnCap β d' P := fun d d' => by
      simp [turnCap, hT, hH]
    have e₂ : ∀ d, M.turnCup β.next d P = M.turnCup β d P := fun d => by
      simp only [turnCup]
      rcases Nat.eq_zero_or_pos β.reach with h | h
      · rw [h] at hT
        simp [hT]
      · simp [show 1 ≤ β.reach from h]
    simp only [turnWords]
    rw [e₂]
    exact congrArg (· ++ _) (congrArg (· ++ _) (congrArg (· ++ _) (e₁ _ _).symm))

end Change

section Words

variable (hα : M.IsTurnOn m α) (hβ : M.IsTurnOn m β)
  (hab : α.comp = β.comp → α.capAt ≤ β.capAt ∧ α.cupAt ≤ β.cupAt) {σ : Segment r}

include hα hβ

include hab in
/-- **The word along the segment of a step of the left turn**: it stays up to moves, and gains a
circle at the first segment. -/
theorem exists_circles_left (hp : α.reach < (M.path α.comp).length)
    (hbirth : α.reach = 0 → α.capAt = α.cupAt)
    (hσ : segmentAt T.layers (M.path α.comp)[α.reach] = some σ) :
    let ν := M.turnMultiplicity m α β
    let s := (M.path α.comp)[α.reach]
    let n := startMultiplicity s.1 (belowMultiplicities u T.layers (cableBase m) ν s.1)
      (aboveMultiplicities u T.layers (cableBase m) ν (s.1 + 1)) σ
    ∃ w, WordMove n (M.turnWords α.next β σ.tail ++ M.turnWords α.next β σ.head) w ∧
      CirclesIn n (M.turnWords α β σ.tail ++ M.turnWords α β σ.head) w
        (if α.reach = 0 then 1 else 0) := by
  intro ν s n
  obtain ⟨σ', hσ', -, ht, hh⟩ := M.exists_pathSegment α.comp hp
  obtain rfl : σ = σ' := Option.some_injective _ (hσ.symm.trans hσ')
  obtain ⟨w, -, hw, -, hxw, -⟩ := M.exists_neighbours α.comp hp
  have hn : n = m α.comp + (if w < α.reach then 2 else 0) +
      if β.comp = α.comp ∧ w < β.reach then 2 else 0 :=
    (M.startMultiplicity_path _ ν α.comp hp hw hxw hσ).trans
      (by simp [ν, M.turnMultiplicity_path α.comp α β hw])
  clear_value n
  have hL := M.one_lt_length_path α.comp
  rw [ht, hh, M.turnWords_next α.next β hp hβ.reach_le α.comp hp,
    M.turnWords_next α β hα.reach_le hβ.reach_le α.comp hp]
  obtain ⟨i, a, a', p⟩ := α
  obtain ⟨j, c, c', q⟩ := β
  obtain ⟨ha, ha', -⟩ := hα
  obtain ⟨hc, hc', hq⟩ := hβ
  simp only at *
  rcases Nat.eq_zero_or_pos p with rfl | hp'
  · -- a birth
    obtain rfl := hbirth rfl
    have hL₁ : 1 ≠ (M.path i).length := hL.ne
    rw [M.turnWords_mark ⟨i, a, a, 0 + 1⟩ ⟨j, c, c', q⟩ hp hq i,
      M.turnWords_mark ⟨i, a, a, 0⟩ ⟨j, c, c', q⟩ (Nat.zero_le _) hq i]
    simp only [true_and, zero_add, Nat.not_lt_zero, if_false, Nat.add_zero,
      if_true, le_refl, hL₁, List.append_nil, zero_ne_one, and_false,
      Nat.one_ne_zero, nonpos_iff_eq_zero, (show 0 ≠ (M.path i).length by omega)]
      at hn ⊢
    have hwL : w + 1 = (M.path i).length := by omega
    have hL₀ : (M.path i).length ≠ 0 := by omega
    have hL₂ : ¬ (M.path i).length ≤ 1 := by omega
    by_cases hij : j = i
    · subst hij
      obtain ⟨hac, hac'⟩ := hab rfl
      by_cases h₀ : q = 0
      · subst h₀
        simp only [true_and, Nat.not_lt_zero, if_false, Nat.add_zero] at hn
        subst hn
        exact ⟨[cup a, cap a],
          by simpa [hL₀, Ne.symm hL₀, hL₁, Ne.symm hL₁, hL₂, hL.le] using WordMove.refl _ _,
          by simpa [hL₀, Ne.symm hL₀, hL₁, Ne.symm hL₁, hL₂, hL.le] using
            CirclesIn.insert (n := m j) (v := []) (x := []) (j := a) CirclesIn.refl ha⟩
      by_cases h₁ : q = 1
      · subst h₁
        simp only [true_and, show ¬ w < 1 by omega, if_false, Nat.add_zero] at hn
        subst hn
        refine ⟨[cup c', cap c] ++ [cup a, cap a] ++ [], ?_, ?_⟩
        · have h₁ := (wordMove_cup_cup (n := m j) hac' hc').append [cap (c + 2), cap a]
          have h₂ := WordMove.cons (cup c') (by simpa [place, ins] using hc')
            ((wordMove_cup_cap (n := m j + 2) hac (by omega)).append [cap a])
          simpa [hL₀, Ne.symm hL₀, hL₁, Ne.symm hL₁, hL₂, hL.le] using h₁.trans h₂
        · refine CirclesIn.insert ?_ ?_
          · simpa [hL₀, Ne.symm hL₀, hL₁, Ne.symm hL₁, hL₂, hL.le] using CirclesIn.refl
          · simp [wordAfter, PlanarPiece.after]; omega
      by_cases h₂ : q = (M.path j).length
      · subst h₂
        simp only [true_and, hw, if_true] at hn
        subst hn
        refine ⟨[cap c, cup c'] ++ [cup a, cap a] ++ [], ?_, ?_⟩
        · have h := WordMove.cons (cap c) (n := m j + 2) (by simp [place, ins]; omega)
            ((wordMove_cup_cup (n := m j) hac' hc').append [cap a])
          simpa [hL₀, Ne.symm hL₀, hL₁, Ne.symm hL₁, hL₂, hL.le] using h
        · refine CirclesIn.insert ?_ ?_
          · simpa [hL₀, Ne.symm hL₀, hL₁, Ne.symm hL₁, hL₂, hL.le] using CirclesIn.refl
          · simp [wordAfter, PlanarPiece.after]; omega
      · simp only [true_and, show ¬ w < q by omega, if_false, Nat.add_zero] at hn
        subst hn
        refine ⟨[cup c'] ++ [cup a, cap a] ++ [], ?_, ?_⟩
        · simpa [h₁, h₂, show 1 ≤ q by omega] using
            (wordMove_cup_cup (n := m j) hac' hc').append [cap a]
        · refine CirclesIn.insert ?_ ?_
          · simpa [h₀, h₁, h₂, show 1 ≤ q by omega] using CirclesIn.refl
          · simp [wordAfter, PlanarPiece.after]; omega
    · simp only [hij, false_and, if_false, Nat.add_zero] at hn ⊢
      subst hn
      exact ⟨[cup a, cap a], by simpa using WordMove.refl _ _,
        by simpa using CirclesIn.insert (n := m i) (v := []) (x := []) (j := a) CirclesIn.refl ha⟩
  · -- a slide
    rw [M.turnWords_between ⟨i, a, a', p + 1⟩ ⟨j, c, c', q⟩ hp hq i hp' (by omega),
      M.turnWords_between ⟨i, a, a', p⟩ ⟨j, c, c', q⟩ (Nat.le_of_lt hp) hq i hp' (by omega),
      if_neg (show p ≠ 0 by omega)]
    refine ⟨_, ?_, CirclesIn.refl⟩
    have h₁ : p + 1 ≠ p := by omega
    have h₂ : 1 ≤ p := hp'
    have hpn : p ≠ (M.path i).length := hp.ne
    have hnp : ¬ (M.path i).length ≤ p := by omega
    simp only [true_and, show w < p by omega, if_true, h₁, Ne.symm h₁, if_false, List.append_nil,
      h₂, le_add_iff_nonneg_left, zero_le] at hn ⊢
    by_cases hij : j = i
    · subst hij
      obtain ⟨hac, -⟩ := hab rfl
      by_cases hq₁ : q = p + 1
      · subst hq₁
        simp only [true_and, show w < p + 1 by omega, if_true] at hn
        have h := ((wordMove_cap_cap (n := n) hac (by omega)).symm).append
          (if p + 1 = (M.path j).length then [cup a', cup (c' + 2)] else [])
        by_cases e : p + 1 = (M.path j).length <;>
          simpa [h₁, Ne.symm h₁, h₂, e, hpn, Ne.symm hpn, hnp,
            hL.le] using h
      · refine WordMove.of_eq ?_
        by_cases hq₂ : q = p
        · subst hq₂
          by_cases e : q + 1 = (M.path j).length <;> simp [h₂, e, hpn, hq]
        · by_cases e : p + 1 = (M.path j).length
          · simp [hq₂, e, show q ≠ (M.path j).length by omega]
          · simp [hq₁, hq₂, e]
    · refine WordMove.of_eq ?_
      by_cases e : p + 1 = (M.path i).length <;> simp [hij, e]

/-- **The word along the segment of a step of the right turn**: it stays up to moves, and gains
a circle at the first segment. -/
theorem exists_circles_right (hp : β.reach < (M.path β.comp).length)
    (hab : α.comp = β.comp → α.capAt ≤ β.capAt) (hbirth : β.reach = 0 → β.capAt = β.cupAt)
    (hσ : segmentAt T.layers (M.path β.comp)[β.reach] = some σ) :
    let ν := M.turnMultiplicity m α β
    let s := (M.path β.comp)[β.reach]
    let n := startMultiplicity s.1 (belowMultiplicities u T.layers (cableBase m) ν s.1)
      (aboveMultiplicities u T.layers (cableBase m) ν (s.1 + 1)) σ
    ∃ w, WordMove n (M.turnWords α β.next σ.tail ++ M.turnWords α β.next σ.head) w ∧
      CirclesIn n (M.turnWords α β σ.tail ++ M.turnWords α β σ.head) w
        (if β.reach = 0 then 1 else 0) := by
  intro ν s n
  obtain ⟨σ', hσ', -, ht, hh⟩ := M.exists_pathSegment β.comp hp
  obtain rfl : σ = σ' := Option.some_injective _ (hσ.symm.trans hσ')
  obtain ⟨w, -, hw, -, hxw, -⟩ := M.exists_neighbours β.comp hp
  have hn : n = m β.comp + (if α.comp = β.comp ∧ w < α.reach then 2 else 0) +
      if w < β.reach then 2 else 0 :=
    (M.startMultiplicity_path _ ν β.comp hp hw hxw hσ).trans
      (by simp [ν, M.turnMultiplicity_path β.comp α β hw])
  clear_value n
  have hL := M.one_lt_length_path β.comp
  rw [ht, hh, M.turnWords_next α β.next hα.reach_le hp β.comp hp,
    M.turnWords_next α β hα.reach_le hβ.reach_le β.comp hp]
  obtain ⟨i, a, a', p⟩ := α
  obtain ⟨j, c, c', q⟩ := β
  obtain ⟨ha, ha', hpL⟩ := hα
  obtain ⟨hc, hc', -⟩ := hβ
  simp only at *
  rcases Nat.eq_zero_or_pos q with rfl | hq'
  · -- a birth: the circle sits at the place of the right turn seen past the left one
    obtain rfl := hbirth rfl
    have hL₁ : 1 ≠ (M.path j).length := hL.ne
    rw [M.turnWords_mark ⟨i, a, a', p⟩ ⟨j, c, c, 0 + 1⟩ hpL hp j,
      M.turnWords_mark ⟨i, a, a', p⟩ ⟨j, c, c, 0⟩ hpL (Nat.zero_le _) j]
    simp only [true_and, zero_add, Nat.not_lt_zero, if_false, Nat.add_zero,
      if_true, le_refl, hL₁, zero_ne_one, and_false, List.append_nil, List.nil_append,
      nonpos_iff_eq_zero, (show 0 ≠ (M.path j).length by omega)] at hn ⊢
    have hwL : w + 1 = (M.path j).length := by omega
    have hL₀ : (M.path j).length ≠ 0 := by omega
    refine ⟨_, .refl _ _, ?_⟩
    have key : ∀ (X Y : List PlanarPiece) (e : ℕ), e ≤ wordAfter n X →
        CirclesIn n (X ++ Y) (X ++ [cup e] ++ ([cap e] ++ Y)) 1 := fun X Y e he => by
      simpa using CirclesIn.insert (v := X) (x := Y) CirclesIn.refl he
    by_cases hij : i = j
    · subst hij
      by_cases h₀ : p = 0
      · subst h₀
        simp only [true_and, Nat.not_lt_zero, if_false, Nat.add_zero] at hn
        subst hn
        simpa [hL₀, Ne.symm hL₀, hL₁, Ne.symm hL₁, hL.le] using
          key [] [] c (by simpa [wordAfter] using hc)
      · by_cases h₁ : p = 1
        · subst h₁
          simp only [true_and, show ¬ w < 1 by omega, if_false, Nat.add_zero] at hn
          subst hn
          simpa [hL₀, Ne.symm hL₀, hL₁, Ne.symm hL₁, hL.le] using key [cup a'] [cap a] (c + 2)
            (by simp [wordAfter, PlanarPiece.after]; omega)
        · by_cases h₂ : p = (M.path i).length
          · subst h₂
            simp only [true_and, hw, if_true] at hn
            subst hn
            simpa [hL₀, Ne.symm hL₀, hL₁, Ne.symm hL₁, hL.le] using
              key [cap a, cup a'] [] (c + 2) (by simp [wordAfter, PlanarPiece.after]; omega)
          · simp only [true_and, show ¬ w < p by omega, if_false, Nat.add_zero] at hn
            subst hn
            simpa [h₁, h₂, show 1 ≤ p by omega] using
              key [cup a'] [] (c + 2) (by simp [wordAfter, PlanarPiece.after]; omega)
    · simp only [hij, false_and, if_false, Nat.add_zero] at hn ⊢
      subst hn
      simpa using key [] [] c (by simpa [wordAfter] using hc)
  · rw [M.turnWords_between ⟨i, a, a', p⟩ ⟨j, c, c', q + 1⟩ hpL hp j hq' (by omega),
      M.turnWords_between ⟨i, a, a', p⟩ ⟨j, c, c', q⟩ hpL (Nat.le_of_lt hp) j hq' (by omega),
      if_neg (show q ≠ 0 by omega)]
    refine ⟨_, ?_, CirclesIn.refl⟩
    have h₁ : q + 1 ≠ q := by omega
    have h₂ : 1 ≤ q := hq'
    have hqn : q ≠ (M.path j).length := hp.ne
    have hnq : ¬ (M.path j).length ≤ q := by omega
    simp only [true_and, show w < q by omega, if_true, h₁, Ne.symm h₁, if_false,
      List.nil_append, h₂, le_add_iff_nonneg_left, zero_le] at hn ⊢
    by_cases hij : i = j
    · subst hij
      have hac := hab rfl
      by_cases hpq : p = q
      · subst hpq
        simp only [true_and, show w < p by omega, if_true] at hn
        have h := (wordMove_cap_cap (n := n) hac (by omega)).append
          (if p + 1 = (M.path i).length then [cup a', cup (c' + 2)] else [])
        by_cases e : p + 1 = (M.path i).length <;>
          simpa [h₁, Ne.symm h₁, h₂, e, hqn, Ne.symm hqn, hnq,
            hL.le] using h
      · refine WordMove.of_eq ?_
        by_cases hp₁ : p = q + 1
        · subst hp₁
          by_cases e : q + 1 = (M.path i).length <;>
            simp [e, Ne.symm hqn, hp.le, hL.le]
        · have hle : q + 1 ≤ p ↔ q ≤ p := ⟨fun h => by omega, fun h => by omega⟩
          by_cases e : q + 1 = (M.path i).length
          · simp [hpq, e, show p ≠ (M.path i).length by omega,
              show (M.path i).length ≤ p ↔ q ≤ p by omega]
          · simp [hpq, hp₁, hle, e]
    · refine WordMove.of_eq ?_
      by_cases e : q + 1 = (M.path j).length <;> simp [hij, e]

end Words

/-- At a point the caps come first, then the cups, which are at marks only. -/
theorem turnWords_caps_cups (α β : Turn r) (Q : ℕ × ℕ) :
    ∃ a b, M.turnWords α β Q = a ++ b ∧ (∀ p ∈ a, ∃ n, p = cap n) ∧ (∀ p ∈ b, ∃ n, p = cup n) ∧
      ((∀ i, Q ≠ M.pathPoint i 0) → b = []) := by
  refine ⟨_, _, List.append_assoc _ _ _, ?_, ?_, ?_⟩
  · intro p hp
    simp only [turnCap] at hp
    rcases List.mem_append.1 hp with hp | hp <;> split_ifs at hp <;> simp_all
  · intro p hp
    simp only [turnCup] at hp
    rcases List.mem_append.1 hp with hp | hp <;> split_ifs at hp <;> simp_all
  · intro h
    simp [turnCup, h]

/-- **No circle along a segment** of two turns, unless it is a first one just reached. -/
theorem isCapsCups_along (hα : M.IsTurnOn m α) (hβ : M.IsTurnOn m β) (i : Fin r) {x : ℕ}
    (hx : x < (M.path i).length)
    (h0 : x = 0 → (α.comp = i → α.reach ≠ 1) ∧ (β.comp = i → β.reach ≠ 1)) :
    ∃ a b, M.turnWords α β (M.pathPoint i x) ++ M.turnWords α β (M.pathPoint i (x + 1)) =
        a ++ b ∧ (∀ p ∈ a, ∃ n, p = cap n) ∧ ∀ p ∈ b, ∃ n, p = cup n := by
  have hL := M.one_lt_length_path i
  obtain ⟨a₁, b₁, e₁, ha₁, hb₁, n₁⟩ := M.turnWords_caps_cups α β (M.pathPoint i x)
  obtain ⟨a₂, b₂, e₂, ha₂, hb₂, -⟩ := M.turnWords_caps_cups α β (M.pathPoint i (x + 1))
  rcases Nat.eq_zero_or_pos x with rfl | hx'
  · obtain ⟨hα', hβ'⟩ := h0 rfl
    have h : M.turnWords α β (M.pathPoint i 1) = [] := by
      have hL' : (1 : ℕ) ≠ 0 := one_ne_zero
      rw [M.turnWords_at α β hα.reach_le hβ.reach_le i (y := 1) (by omega)]
      simp only [hL', and_false, or_false, if_false, List.append_nil]
      rw [if_neg fun h => hβ' h.2.1 h.2.2.symm, if_neg fun h => hα' h.2.1 h.2.2.symm]
      rfl
    exact ⟨a₁, b₁, by rw [Nat.zero_add, h, List.append_nil, e₁], ha₁, hb₁⟩
  · obtain rfl : b₁ = [] := n₁ fun i' e => by
      have h0' := M.one_lt_length_path i'
      obtain ⟨-, hx0⟩ := M.pathPoint_inj i hx (by omega) e
      omega
    exact ⟨a₁ ++ a₂, b₂, by rw [e₁, e₂, List.append_nil, List.append_assoc],
      fun p hp => (List.mem_append.1 hp).elim (ha₁ p) (ha₂ p), hb₂⟩

/-- **The words through a layer close no circle**, if no turn has reached just one segment that
lies in it. -/
theorem isCapsCups_layerThrough (hα : M.IsTurnOn m α) (hβ : M.IsTurnOn m β) {j : ℕ}
    {l : TangleLayer r} (hl : T.layers[j]? = some l)
    (h1 : ∀ t, t = α ∨ t = β → t.reach = 1 → ∀ s, (M.path t.comp)[0]? = some s → s.1 ≠ j) :
    ∀ p ∈ layerThrough l
        (configPieces u T.layers (cableBase m) (M.turnMultiplicity m α β) (M.turnWords α β) j)
        (configPieces u T.layers (cableBase m) (M.turnMultiplicity m α β) (M.turnWords α β)
          (j + 1)),
      IsCapsCups p.1 p.2 := by
  intro p hp
  obtain ⟨e₁, e₂, hA, hC⟩ := configPieces_layer T.isPath (M.isConfig_turns hα hβ) hl
  simp only [e₁, e₂] at hp
  obtain ⟨t, ht⟩ := List.mem_iff_getElem?.1 hp
  obtain ⟨σ, hσ⟩ : ∃ σ, (layerSegments l j)[t]? = some σ := by
    have h := (List.getElem?_eq_some_iff.1 ht).1
    simp only [layerThrough, List.length_map, List.length_range, segmentCount_eq l j] at h
    exact ⟨_, List.getElem?_eq_getElem h⟩
  obtain ⟨g, f, f', g'⟩ := getElem?_layerThrough hA hC hσ
  obtain rfl := Option.some_injective _ (ht.symm.trans g)
  have hs : segmentAt T.layers (j, t) = some σ := segmentAt_eq_some.2 ⟨l, hl, hσ⟩
  obtain ⟨a, b, e, ha, hb⟩ : ∃ a b, M.turnWords α β σ.tail ++ M.turnWords α β σ.head = a ++ b ∧
      (∀ p ∈ a, ∃ n, p = cap n) ∧ ∀ p ∈ b, ∃ n, p = cup n := by
    rcases hc : σ.strand.1 with _ | i
    · refine ⟨[], [], ?_, by simp, by simp⟩
      rw [M.turnWords_arc α β (strand_of_end T.isPath hs (Or.inl rfl)) hc,
        M.turnWords_arc α β (strand_of_end T.isPath hs (Or.inr rfl)) hc]
    · obtain ⟨x, hx, ex⟩ := List.getElem_of_mem ((M.isCircuit i).2 _ σ hs hc)
      obtain ⟨σ', hσ', -, et, eh⟩ := M.exists_pathSegment i hx
      rw [ex] at hσ'
      obtain rfl : σ = σ' := Option.some_injective _ (hs.symm.trans hσ')
      rw [et, eh]
      refine M.isCapsCups_along hα hβ i hx fun hx0 => ?_
      subst hx0
      have hget : ∀ τ : Turn r, τ.comp = i → (M.path τ.comp)[0]? = some (j, t) := fun τ e => by
        rw [e, List.getElem?_eq_getElem hx, ex]
      exact ⟨fun e he => h1 α (Or.inl rfl) he _ (hget α e) rfl,
        fun e he => h1 β (Or.inr rfl) he _ (hget β e) rfl⟩
  rw [e]
  exact isCapsCups_orientWord ha hb (e ▸ fits_append.2 ⟨f, by rw [f']; exact g'⟩) _

end TangleMarking

end FoamCat
