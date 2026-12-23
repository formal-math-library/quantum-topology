/-
Steps of two turns in neighbouring layers.
-/
import Canon.Lemmas.FoamCategories.Kirby.Windows.LevelSplit
import Canon.Lemmas.FoamCategories.Kirby.Windows.TurnSteps

/-!
# Two steps in neighbouring layers

Steps of two turns at segments in neighbouring layers give a split square.  Where one segment
follows the other, the cap that the earlier step puts there is the word that is cut off, and the
words along the earlier segment, closed by this cap, keep to moves or gain a circle.

## Main definitions

* `FoamCat.Turn.step`: a turn, stepped or not.
* `FoamCat.Turn.leftCut`, `FoamCat.Turn.rightCut`: the words cut off.

## Main results

* `FoamCat.TangleMarking.isSplitSquare_left_right`,
  `FoamCat.TangleMarking.isSplitSquare_right_left`: the squares.
* `FoamCat.TangleMarking.exists_circles_leftHalf`,
  `FoamCat.TangleMarking.exists_circles_rightHalf`: the words along the halves.
* `FoamCat.TangleMarking.exists_circles_births`: two births in one segment.
-/

open Diagram.Layered

namespace FoamCat

open PlanarPiece

variable {r : ℕ}

/-- The turn, one segment further if `b`. -/
abbrev Turn.step (t : Turn r) (b : Bool) : Turn r := cond b t.next t

/-- The cap that a step of the left turn puts before the next segment. -/
def Turn.leftCut (α : Turn r) : List PlanarPiece := [cap α.capAt]

/-- The cap that a step of the right turn puts before the next segment, seen past the left turn
where that has come so far. -/
def Turn.rightCut (α β : Turn r) : List PlanarPiece :=
  [cap (β.capAt + if α.comp = β.comp ∧ α.reach = β.reach + 1 then 2 else 0)]

namespace TangleMarking

variable {u v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T)
  {m : Fin r → ℕ} {α β : Turn r} {σ σ' : Segment r}

variable {M} in
theorem IsTurnOn.step {t : Turn r} (h : M.IsTurnOn m t) (hp : t.reach < (M.path t.comp).length) :
    ∀ b, M.IsTurnOn m (t.step b)
  | false => h
  | true => h.next hp

/-- A segment that begins where another ends follows it. -/
theorem follows_of_pathPoint {i i' : Fin r} {p q : ℕ} (hp : p < (M.path i).length)
    (hq : q < (M.path i').length) (e : M.pathPoint i' q = M.pathPoint i (p + 1)) :
    i' = i ∧ (q = p + 1 ∨ p + 1 = (M.path i).length ∧ q = 0) := by
  rcases Nat.lt_or_ge (p + 1) (M.path i).length with h | h
  · obtain ⟨rfl, rfl⟩ := M.pathPoint_inj i' hq h e
    exact ⟨rfl, Or.inl rfl⟩
  · have h' : p + 1 = (M.path i).length := by omega
    rw [h', pathPoint_length] at e
    obtain ⟨rfl, rfl⟩ := M.pathPoint_inj i' hq (by omega) e
    exact ⟨rfl, Or.inr ⟨h', rfl⟩⟩

variable (hα : M.IsTurnOn m α) (hβ : M.IsTurnOn m β)
  (hab : α.comp = β.comp → α.capAt ≤ β.capAt ∧ α.cupAt ≤ β.cupAt)
  (hp : α.reach < (M.path α.comp).length) (hq : β.reach < (M.path β.comp).length)
  (hσ : segmentAt T.layers (M.path α.comp)[α.reach] = some σ)
  (hσ' : segmentAt T.layers (M.path β.comp)[β.reach] = some σ')

include hα hβ hσ hσ'

include hab in
/-- **The cut after the left step.** -/
theorem cut_left (h : σ.head = σ'.tail) :
    let n := M.turnMultiplicity m α.next β (M.path α.comp)[α.reach]
    Fits n α.leftCut ∧
      wordAfter n α.leftCut = M.turnMultiplicity m α β (M.path α.comp)[α.reach] ∧
      wordCrossings α.leftCut = 0 ∧
      ∀ b, WordMove n (M.turnWords α.next (β.step b) σ.head)
        (α.leftCut ++ M.turnWords α (β.step b) σ.head) := by
  intro n
  obtain ⟨ρ, hρ, -, ht, hh⟩ := M.exists_pathSegment α.comp hp
  obtain rfl : σ = ρ := Option.some_injective _ (hσ.symm.trans hρ)
  obtain ⟨ρ', hρ', -, ht', -⟩ := M.exists_pathSegment β.comp hq
  obtain rfl : σ' = ρ' := Option.some_injective _ (hσ'.symm.trans hρ')
  obtain ⟨hij, hqp⟩ := M.follows_of_pathPoint hp hq (by rw [← ht', ← h, hh])
  obtain ⟨hac, -⟩ := hab hij.symm
  obtain ⟨i, a, a', p⟩ := α
  obtain ⟨j, c, c', q⟩ := β
  obtain ⟨ha, ha', -⟩ := hα
  obtain ⟨hc, -, -⟩ := hβ
  simp only at *
  subst hij
  replace hp : p < (M.path j).length := hp
  replace hq : q < (M.path j).length := hq
  have e₀ : M.turnMultiplicity m ⟨j, a, a', p⟩ ⟨j, c, c', q⟩ (M.path j)[p] =
      m j + if p < q then 2 else 0 := by
    simp [M.turnMultiplicity_path j _ _ hp]
  have e₁ : n = m j + 2 + if p < q then 2 else 0 := by
    simp [n, M.turnMultiplicity_path j _ _ hp]
  clear_value n
  subst e₁
  rw [e₀]
  refine ⟨?_, ?_, rfl, fun b => ?_⟩
  · simp [Turn.leftCut, Fits, place, ins]; omega
  · simp [Turn.leftCut, wordAfter, PlanarPiece.after]; omega
  rw [hh]
  cases b <;>
    simp only [cond_false, cond_true, Turn.next] <;>
    rw [M.turnWords_next ⟨j, a, a', p + 1⟩ _ hp (by simp only; omega) j hp,
      M.turnWords_next ⟨j, a, a', p⟩ _ (le_of_lt hp) (by simp only; omega) j hp] <;>
    simp only [Turn.leftCut, true_and]
  · rcases hqp with rfl | ⟨hL, rfl⟩
    · have h := (wordMove_cap_cap (n := m j + 2 + 2) hac (by omega)).symm
      simpa [show p + 1 ≠ (M.path j).length by omega] using h
    · have := M.one_lt_length_path j
      exact WordMove.of_eq (by simp [hL, show 1 ≤ p by omega,
        show (M.path j).length ≠ 0 by omega, show p ≠ (M.path j).length by omega,
        Ne.symm (show (M.path j).length ≠ 0 by omega)])
  · rcases hqp with rfl | ⟨hL, rfl⟩
    · exact WordMove.of_eq (by simp [show p + 1 ≠ (M.path j).length by omega])
    · have := M.one_lt_length_path j
      exact WordMove.of_eq (by simp [hL, show 1 ≤ p by omega, show 1 ≤ (M.path j).length by omega,
        show p ≠ (M.path j).length by omega, show 1 ≠ (M.path j).length by omega])

include hab in
/-- **The words along the left half.** -/
theorem exists_circles_leftHalf (hbirth : α.reach = 0 → α.capAt = α.cupAt) :
    let ν := M.turnMultiplicity m α β
    let s := (M.path α.comp)[α.reach]
    let n := startMultiplicity s.1 (belowMultiplicities u T.layers (cableBase m) ν s.1)
      (aboveMultiplicities u T.layers (cableBase m) ν (s.1 + 1)) σ
    ∃ w, WordMove n (M.turnWords α.next β σ.tail ++
        if σ.head = σ'.tail then α.leftCut else M.turnWords α.next β σ.head) w ∧
      CirclesIn n (M.turnWords α β σ.tail ++
          if σ.head = σ'.tail then [] else M.turnWords α β σ.head) w
        (if α.reach = 0 then 1 else 0) := by
  intro ν s n
  by_cases h : σ.head = σ'.tail
  swap
  · simp only [if_neg h]
    exact M.exists_circles_left hα hβ hab hp hbirth hσ
  simp only [if_pos h, List.append_nil]
  obtain ⟨ρ, hρ, -, ht, hh⟩ := M.exists_pathSegment α.comp hp
  obtain rfl : σ = ρ := Option.some_injective _ (hσ.symm.trans hρ)
  obtain ⟨ρ', hρ', -, ht', -⟩ := M.exists_pathSegment β.comp hq
  obtain rfl : σ' = ρ' := Option.some_injective _ (hσ'.symm.trans hρ')
  obtain ⟨hij, hqp⟩ := M.follows_of_pathPoint hp hq (by rw [← ht', ← h, hh])
  obtain ⟨w, -, hw, -, hxw, -⟩ := M.exists_neighbours α.comp hp
  have hn : n = m α.comp + (if w < α.reach then 2 else 0) +
      if β.comp = α.comp ∧ w < β.reach then 2 else 0 :=
    (M.startMultiplicity_path _ ν α.comp hp hw hxw hσ).trans
      (by simp [ν, M.turnMultiplicity_path α.comp α β hw])
  clear_value n
  obtain ⟨hac, hac'⟩ := hab hij.symm
  rw [ht]
  obtain ⟨i, a, a', p⟩ := α
  obtain ⟨j, c, c', q⟩ := β
  obtain ⟨ha, ha', -⟩ := hα
  obtain ⟨hc, hc', -⟩ := hβ
  simp only at *
  subst hij
  replace hp : p < (M.path j).length := hp
  replace hq : q < (M.path j).length := hq
  have hL := M.one_lt_length_path j
  rcases Nat.eq_zero_or_pos p with rfl | hp'
  · obtain rfl := hbirth rfl
    obtain rfl : q = 1 := by omega
    simp only [Nat.not_lt_zero, if_false, Nat.add_zero, true_and,
      show ¬ w < 1 by omega] at hn
    subst hn
    rw [M.turnWords_mark ⟨j, a, a, 0 + 1⟩ ⟨j, c, c', 1⟩ (by simp only; omega)
      (by simp only; omega) j,
      M.turnWords_mark ⟨j, a, a, 0⟩ ⟨j, c, c', 1⟩ (by simp only; omega)
        (by simp only; omega) j]
    refine ⟨[cup c'] ++ [cup a, cap a] ++ [], ?_, ?_⟩
    · simpa [Turn.leftCut, hL.ne, (show (0 : ℕ) ≠ (M.path j).length by omega)] using
        (wordMove_cup_cup (n := m j) hac' hc').append [cap a]
    · refine CirclesIn.insert ?_ ?_
      · simpa [hL.ne, (show (0 : ℕ) ≠ (M.path j).length by omega)] using CirclesIn.refl
      · simp [wordAfter, PlanarPiece.after]; omega
  · rw [M.turnWords_between ⟨j, a, a', p + 1⟩ ⟨j, c, c', q⟩ hp (by simp only; omega) j hp' hp,
      M.turnWords_between ⟨j, a, a', p⟩ ⟨j, c, c', q⟩ (le_of_lt hp) (by simp only; omega) j hp' hp,
      if_neg (show p ≠ 0 by omega)]
    refine ⟨_, WordMove.refl _ _, ?_⟩
    simpa [Turn.leftCut, show q ≠ p by omega] using CirclesIn.refl

include hab in
/-- **The cut after the right step.** -/
theorem cut_right (h : σ'.head = σ.tail) :
    let n := M.turnMultiplicity m α β.next (M.path β.comp)[β.reach]
    Fits n (Turn.rightCut α β) ∧
      wordAfter n (Turn.rightCut α β) = M.turnMultiplicity m α β (M.path β.comp)[β.reach] ∧
      wordCrossings (Turn.rightCut α β) = 0 ∧
      ∀ a, WordMove n (M.turnWords (α.step a) β.next σ'.head)
        (Turn.rightCut α β ++ M.turnWords (α.step a) β σ'.head) := by
  intro n
  obtain ⟨ρ, hρ, -, ht, -⟩ := M.exists_pathSegment α.comp hp
  obtain rfl : σ = ρ := Option.some_injective _ (hσ.symm.trans hρ)
  obtain ⟨ρ', hρ', -, ht', hh'⟩ := M.exists_pathSegment β.comp hq
  obtain rfl : σ' = ρ' := Option.some_injective _ (hσ'.symm.trans hρ')
  obtain ⟨hij, hqp⟩ := M.follows_of_pathPoint hq hp (by rw [← ht, ← h, hh'])
  obtain ⟨hac, -⟩ := hab hij
  obtain ⟨i, a, a', p⟩ := α
  obtain ⟨j, c, c', q⟩ := β
  obtain ⟨ha, ha', -⟩ := hα
  obtain ⟨hc, -, -⟩ := hβ
  simp only at *
  subst hij
  replace hp : p < (M.path i).length := hp
  replace hq : q < (M.path i).length := hq
  have e₀ : M.turnMultiplicity m ⟨i, a, a', p⟩ ⟨i, c, c', q⟩ (M.path i)[q] =
      m i + if q < p then 2 else 0 := by
    simp [M.turnMultiplicity_path i _ _ hq]
  have e₁ : n = m i + (if q < p then 2 else 0) + 2 := by
    simp [n, M.turnMultiplicity_path i _ _ hq]
  clear_value n
  subst e₁
  rw [e₀]
  refine ⟨?_, ?_, rfl, fun b => ?_⟩
  · simp [Turn.rightCut, Fits, place, ins]; split_ifs <;> omega
  · simp [Turn.rightCut, wordAfter, PlanarPiece.after]
  rw [hh']
  refine WordMove.of_eq ?_
  have := M.one_lt_length_path i
  cases b <;>
    simp only [cond_false, cond_true, Turn.next] <;>
    rw [M.turnWords_next _ ⟨i, c, c', q + 1⟩ (by simp only; omega) hq i hq,
      M.turnWords_next _ ⟨i, c, c', q⟩ (by simp only; omega) (le_of_lt hq) i hq] <;>
    simp only [Turn.rightCut, true_and] <;>
    rcases hqp with rfl | ⟨hL, rfl⟩
  · simp [hp.ne]
  · simp [hL, show 0 ≠ (M.path i).length by omega, show q ≠ (M.path i).length by omega,
      show 1 ≤ (M.path i).length by omega, show 1 ≤ q by omega,
      show M.path i ≠ [] from List.ne_nil_of_length_pos (by omega)]
  · simp [hp.ne]
  · simp [hL, show 0 ≠ (M.path i).length by omega, show q ≠ (M.path i).length by omega,
      show 1 ≤ (M.path i).length by omega, show 1 ≤ q by omega,
      show 1 ≠ (M.path i).length by omega, show ¬ (M.path i).length ≤ 1 by omega]

/-- **The words along the right half.** -/
theorem exists_circles_rightHalf (hab' : α.comp = β.comp → α.capAt ≤ β.capAt)
    (hbirth : β.reach = 0 → β.capAt = β.cupAt) :
    let ν := M.turnMultiplicity m α β
    let s := (M.path β.comp)[β.reach]
    let n := startMultiplicity s.1 (belowMultiplicities u T.layers (cableBase m) ν s.1)
      (aboveMultiplicities u T.layers (cableBase m) ν (s.1 + 1)) σ'
    ∃ w, WordMove n (M.turnWords α β.next σ'.tail ++
        if σ'.head = σ.tail then Turn.rightCut α β else M.turnWords α β.next σ'.head) w ∧
      CirclesIn n (M.turnWords α β σ'.tail ++
          if σ'.head = σ.tail then [] else M.turnWords α β σ'.head) w
        (if β.reach = 0 then 1 else 0) := by
  intro ν s n
  by_cases h : σ'.head = σ.tail
  swap
  · simp only [if_neg h]
    exact M.exists_circles_right hα hβ hq hab' hbirth hσ'
  simp only [if_pos h, List.append_nil]
  obtain ⟨ρ, hρ, -, ht, -⟩ := M.exists_pathSegment α.comp hp
  obtain rfl : σ = ρ := Option.some_injective _ (hσ.symm.trans hρ)
  obtain ⟨ρ', hρ', -, ht', hh'⟩ := M.exists_pathSegment β.comp hq
  obtain rfl : σ' = ρ' := Option.some_injective _ (hσ'.symm.trans hρ')
  obtain ⟨hij, hqp⟩ := M.follows_of_pathPoint hq hp (by rw [← ht, ← h, hh'])
  obtain ⟨w, -, hw, -, hxw, -⟩ := M.exists_neighbours β.comp hq
  have hn : n = m β.comp + (if α.comp = β.comp ∧ w < α.reach then 2 else 0) +
      if w < β.reach then 2 else 0 :=
    (M.startMultiplicity_path _ ν β.comp hq hw hxw hσ').trans
      (by simp [ν, M.turnMultiplicity_path β.comp α β hw])
  clear_value n
  rw [ht']
  obtain ⟨i, a, a', p⟩ := α
  obtain ⟨j, c, c', q⟩ := β
  obtain ⟨ha, ha', -⟩ := hα
  obtain ⟨hc, -, -⟩ := hβ
  simp only at *
  subst hij
  replace hp : p < (M.path i).length := hp
  replace hq : q < (M.path i).length := hq
  have hL := M.one_lt_length_path i
  rcases Nat.eq_zero_or_pos q with rfl | hq'
  · obtain rfl := hbirth rfl
    obtain rfl : p = 1 := by omega
    simp only [Nat.not_lt_zero, if_false, Nat.add_zero, true_and,
      show ¬ w < 1 by omega] at hn
    subst hn
    rw [M.turnWords_mark ⟨i, a, a', 1⟩ ⟨i, c, c, 0 + 1⟩ (by simp only; omega)
      (by simp only; omega) i,
      M.turnWords_mark ⟨i, a, a', 1⟩ ⟨i, c, c, 0⟩ (by simp only; omega)
        (by simp only; omega) i]
    refine ⟨[cup a'] ++ [cup (c + 2), cap (c + 2)] ++ [], ?_, ?_⟩
    · simpa [Turn.rightCut, hL.ne, (show (0 : ℕ) ≠ (M.path i).length by omega)] using
        WordMove.refl _ _
    · refine CirclesIn.insert ?_ ?_
      · simpa [hL.ne, (show (0 : ℕ) ≠ (M.path i).length by omega)] using CirclesIn.refl
      · simp [wordAfter, PlanarPiece.after]; omega
  · rw [M.turnWords_between ⟨i, a, a', p⟩ ⟨i, c, c', q + 1⟩ (by simp only; omega) hq i hq' hq,
      M.turnWords_between ⟨i, a, a', p⟩ ⟨i, c, c', q⟩ (by simp only; omega) (le_of_lt hq) i hq' hq,
      if_neg (show q ≠ 0 by omega)]
    refine ⟨_, WordMove.refl _ _, ?_⟩
    rcases hqp with rfl | ⟨e, rfl⟩
    · simpa [Turn.rightCut, show q + 1 ≠ q by omega, show q ≤ q + 1 by omega] using CirclesIn.refl
    · simpa [Turn.rightCut, show (0 : ℕ) ≠ q by omega, show ¬ q ≤ 0 by omega] using CirclesIn.refl

omit hσ hσ'

omit hp hq in
include hab in
/-- **Two births in one segment** put two circles into the word along it. -/
theorem exists_circles_births (hij : α.comp = β.comp) (hα₀ : α.reach = 0) (hβ₀ : β.reach = 0)
    (hαc : α.capAt = α.cupAt) (hβc : β.capAt = β.cupAt) {s : ℕ × ℕ}
    (hs : (M.path α.comp)[0]? = some s) (hσ : segmentAt T.layers s = some σ) :
    let ν := M.turnMultiplicity m α β
    let n := startMultiplicity s.1 (belowMultiplicities u T.layers (cableBase m) ν s.1)
      (aboveMultiplicities u T.layers (cableBase m) ν (s.1 + 1)) σ
    ∃ w, WordMove n (M.turnWords α.next β.next σ.tail ++ M.turnWords α.next β.next σ.head) w ∧
      CirclesIn n (M.turnWords α β σ.tail ++ M.turnWords α β σ.head) w 2 := by
  intro ν n
  obtain ⟨h₀, hs'⟩ := List.getElem?_eq_some_iff.1 hs
  subst hs'
  obtain ⟨ρ, hρ, -, ht, hh⟩ := M.exists_pathSegment α.comp h₀
  obtain rfl : σ = ρ := Option.some_injective _ (hσ.symm.trans hρ)
  obtain ⟨w, -, hw, -, hxw, -⟩ := M.exists_neighbours α.comp h₀
  have hn : n = m α.comp := by
    have := (M.startMultiplicity_path (cableBase m) ν α.comp h₀ hw hxw hσ)
    simpa [n, ν, M.turnMultiplicity_path α.comp α β hw, hα₀, hβ₀] using this
  clear_value n
  subst hn
  obtain ⟨hac, -⟩ := hab hij
  obtain ⟨i, a, a', p⟩ := α
  obtain ⟨j, c, c', q⟩ := β
  obtain ⟨ha, -, -⟩ := hα
  obtain ⟨hc, -, -⟩ := hβ
  simp only at *
  subst hij hα₀ hβ₀ hαc hβc
  have hL := M.one_lt_length_path i
  rw [ht, hh, M.turnWords_mark ⟨i, a, a, 0 + 1⟩ ⟨i, c, c, 0 + 1⟩ h₀ h₀ i,
    M.turnWords_mark ⟨i, a, a, 0⟩ ⟨i, c, c, 0⟩ (Nat.zero_le _) (Nat.zero_le _) i,
    M.turnWords_next ⟨i, a, a, 0 + 1⟩ ⟨i, c, c, 0 + 1⟩ h₀ h₀ i h₀,
    M.turnWords_next ⟨i, a, a, 0⟩ ⟨i, c, c, 0⟩ (Nat.zero_le _) (Nat.zero_le _) i h₀]
  refine ⟨[cup a] ++ [cup (c + 2), cap (c + 2)] ++ [cap a], ?_, ?_⟩
  · simpa [hL.ne, Ne.symm hL.ne] using WordMove.refl _ _
  · refine CirclesIn.insert (CirclesIn.insert (v := []) (x := []) ?_ ?_) ?_
    · simpa [show (0 : ℕ) ≠ (M.path i).length by omega] using CirclesIn.refl
    · simpa [wordAfter] using ha
    · simp [wordAfter, PlanarPiece.after]; omega

include hab in
/-- **The square of a step of the left turn** and one of the right turn in the layer above. -/
theorem isSplitSquare_left_right {j t t' : ℕ}
    (hσ : segmentAt T.layers (M.path α.comp)[α.reach] = some σ)
    (hσ' : segmentAt T.layers (M.path β.comp)[β.reach] = some σ')
    (hs : (M.path α.comp)[α.reach] = (j, t)) (hs' : (M.path β.comp)[β.reach] = (j + 1, t')) :
    IsSplitSquare u T.layers (cableBase m)
      (fun a b => M.turnMultiplicity m (α.step a) (β.step b))
      (fun a b => M.turnWords (α.step a) (β.step b)) j t t' σ σ' α.leftCut
      (Turn.rightCut α β) := by
  have L := fun b => M.isWindowChange_left hα (hβ.step hq b) hp hσ
    (q := fun _ => 0) (q' := fun _ => 0) fun _ _ _ => rfl
  have R := fun a => M.isWindowChange_right (hα.step hp a) hβ hq hσ'
    (q := fun _ => 0) (q' := fun _ => 0) fun _ _ _ => rfl
  exact
    { config := fun a b => M.isConfig_turns (hα.step hp a) (hβ.step hq b)
      lower := hs ▸ hσ
      upper := hs' ▸ hσ'
      words_lower := fun b P => (L b).words_eq P
      words_upper := fun a P => (R a).words_eq P
      mult_lower := fun b s hne => (L b).mult_eq s (hs ▸ hne)
      mult_upper := fun a s hne => (R a).mult_eq s (hs' ▸ hne)
      cut_up := fun e => hs ▸ M.cut_left hα hβ hab hp hq hσ hσ' e
      cut_down := fun e => by
        have := M.cut_right hα hβ hab hp hq hσ hσ' e.symm
        rw [← e, hs'] at this
        exact this }

include hab in
/-- **The square of a step of the right turn** and one of the left turn in the layer above. -/
theorem isSplitSquare_right_left {j t t' : ℕ}
    (hσ : segmentAt T.layers (M.path β.comp)[β.reach] = some σ)
    (hσ' : segmentAt T.layers (M.path α.comp)[α.reach] = some σ')
    (hs : (M.path β.comp)[β.reach] = (j, t)) (hs' : (M.path α.comp)[α.reach] = (j + 1, t')) :
    IsSplitSquare u T.layers (cableBase m)
      (fun a b => M.turnMultiplicity m (α.step b) (β.step a))
      (fun a b => M.turnWords (α.step b) (β.step a)) j t t' σ σ' (Turn.rightCut α β)
      α.leftCut := by
  have R := fun b => M.isWindowChange_right (hα.step hp b) hβ hq hσ
    (q := fun _ => 0) (q' := fun _ => 0) fun _ _ _ => rfl
  have L := fun a => M.isWindowChange_left hα (hβ.step hq a) hp hσ'
    (q := fun _ => 0) (q' := fun _ => 0) fun _ _ _ => rfl
  exact
    { config := fun a b => M.isConfig_turns (hα.step hp b) (hβ.step hq a)
      lower := hs ▸ hσ
      upper := hs' ▸ hσ'
      words_lower := fun b P => (R b).words_eq P
      words_upper := fun a P => (L a).words_eq P
      mult_lower := fun b s hne => (R b).mult_eq s (hs ▸ hne)
      mult_upper := fun a s hne => (L a).mult_eq s (hs' ▸ hne)
      cut_up := fun e => hs ▸ M.cut_right hα hβ hab hp hq hσ' hσ e
      cut_down := fun e => by
        have := M.cut_left hα hβ hab hp hq hσ' hσ e.symm
        rw [← e, hs'] at this
        exact this }

end TangleMarking

end FoamCat
