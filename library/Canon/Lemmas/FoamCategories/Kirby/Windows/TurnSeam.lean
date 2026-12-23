/-
The circle of a turn that has reached one segment.
-/
import Canon.Lemmas.FoamCategories.Kirby.Windows.PointTurn
import Canon.Lemmas.FoamCategories.Kirby.Windows.TurnRun
import Canon.Lemmas.FoamCategories.Kirby.Windows.TurnSteps

/-!
# The parallels of a turn at the ends of the first segment

A turn that has reached one segment has its cup at the mark and its cap at the other end, both on
two parallels of that segment; once it has gone further the parallels run straight through there.
This holds beside a turn that is absent or goes all around, of which the right turn is seen
past the left one.

## Main definitions

* `FoamCat.TangleMarking.IsRunParallel`: the parallels of the turn of a run.

## Main results

* `FoamCat.TangleMarking.IsRunParallel.slidesPlaces_end`: each turnback gives both one dot.
* `FoamCat.TangleMarking.isRunParallel_left`, `FoamCat.TangleMarking.isRunParallel_right`.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

open PlanarPiece

namespace TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T)
  {m : Fin r → ℕ} {i : Fin r} {k : Type} [CommRing k]

/-- **The turn of the pairs `pr` runs on the parallels `A` and `A + 1`** of the first segment:
they start in its cup and end in its cap at the first step, and run straight through afterwards. -/
structure IsRunParallel (m : Fin r → ℕ) (i : Fin r) (pr : ℕ → Turn r × Turn r) (A : ℕ) : Prop where
  /-- The two parallels are there. -/
  lt : ∀ n, n ≠ 0 → A + 1 < M.turnMultiplicity m (pr n).1 (pr n).2 ((M.path i).getD 0 (0, 0))
  /-- The cup at the mark. -/
  cup_eq : ∃ (pre post : List PlanarPiece) (j : ℕ),
    M.turnWords (pr 1).1 (pr 1).2 (M.pathPoint i 0) = pre ++ .cup j :: post ∧
      strandAfter post j = some A ∧ strandAfter post (j + 1) = some (A + 1)
  /-- The cap at the other end. -/
  cap_eq : M.turnWords (pr 1).1 (pr 1).2 (M.pathPoint i 1) = [.cap A]
  /-- Straight once the turn has left it. -/
  straight : ∀ n, 2 ≤ n → n ≤ (M.path i).length →
    M.turnWords (pr n).1 (pr n).2 (M.pathPoint i 1) = []

variable {M} {pr : ℕ → Turn r × Turn r} {A : ℕ}

/-- **At both ends the turnback gives the two parallels one dot.** -/
theorem IsRunParallel.slidesPlaces_end (h : M.IsRunParallel m i pr A)
    (hp : M.IsTurnOn m (pr 1).1 ∧ M.IsTurnOn m (pr 1).2) {hL : 0 < (M.path i).length}
    {σ : Segment r} (hσ : segmentAt T.layers (M.path i)[0] = some σ) {Q : ℕ × ℕ}
    (hQ : σ.tail = Q ∨ σ.head = Q) :
    ∃ e, SlidesPlaces
      (wordComplex k (sideBottoms (configPieces u T.layers (cableBase m)
          (M.turnMultiplicity m (pr 1).1 (pr 1).2) (M.turnWords (pr 1).1 (pr 1).2) Q.1)).sum
        (sideWord (configPieces u T.layers (cableBase m) (M.turnMultiplicity m (pr 1).1 (pr 1).2)
          (M.turnWords (pr 1).1 (pr 1).2) Q.1)))
      (junctionPlace u T.layers (cableBase m) (M.turnMultiplicity m (pr 1).1 (pr 1).2)
        (decide (Q.1 = ((M.path i)[0]).1)) Q A)
      (junctionPlace u T.layers (cableBase m) (M.turnMultiplicity m (pr 1).1 (pr 1).2)
        (decide (Q.1 = ((M.path i)[0]).1)) Q (A + 1)) e := by
  obtain ⟨σ', hσ', -, ht, hh⟩ := M.exists_pathSegment i hL
  obtain rfl : σ = σ' := Option.some_injective _ (hσ.symm.trans hσ')
  obtain ⟨l, hl, hs⟩ := segmentAt_eq_some.1 hσ
  have hj := (List.getElem?_eq_some_iff.1 hl).1
  have hcfg := M.isConfig_turns hp.1 hp.2
  have hne := (isEnd_layerSegments hs).2
  refine ⟨0, ?_⟩
  rcases hQ with rfl | rfl
  · obtain ⟨pre, post, j, e, e₁, e₂⟩ := h.cup_eq
    have hd := strand_of_end T.isPath hσ (Or.inl rfl)
    have hside := ((isEnd_layerSegments hs).1 σ.tail).1 (Or.inl rfl)
    have hle : σ.tail.1 ≤ T.layers.length := by omega
    rw [← ht] at e
    have hres := slidesPlaces_pointCup (k := k) hcfg hle hd e e₁ e₂
    rcases hside with ⟨e₀, -⟩ | ⟨e₀, -⟩
    · rw [decide_eq_true e₀]
      simpa [e₀] using hres
    · rw [decide_eq_false (show σ.tail.1 ≠ ((M.path i)[0]).1 by omega)]
      simpa [e₀, hne.symm] using hres
  · have hd := strand_of_end T.isPath hσ (Or.inr rfl)
    have hside := ((isEnd_layerSegments hs).1 σ.head).1 (Or.inr rfl)
    have hle : σ.head.1 ≤ T.layers.length := by omega
    have e : M.turnWords (pr 1).1 (pr 1).2 σ.head = [] ++ .cap A :: [] := by
      rw [hh]
      exact h.cap_eq
    have hlt := h.lt 1 one_ne_zero
    simp only [List.getD, List.getElem?_eq_getElem hL, Option.getD_some] at hlt
    rcases hside with ⟨e₀, h₀⟩ | ⟨e₀, h₀⟩
    · have hup : (if σ.head.1 = ((M.path i)[0]).1 then decide (σ.tail = σ.head)
          else decide (σ.head = σ.head)) = false := by simp [e₀, hne]
      rw [hup] at hd
      have hb : (aboveMultiplicities u T.layers (cableBase m)
          (M.turnMultiplicity m (pr 1).1 (pr 1).2) σ.head.1).getD σ.head.2 0 =
          M.turnMultiplicity m (pr 1).1 (pr 1).2 (M.path i)[0] := by
        simp [e₀, aboveMultiplicities, hl, List.getD, h₀]
      have hres := slidesPlaces_pointCap (k := k) hcfg hle hd e (a := A) (a' := A + 1) rfl rfl
        (by simp only [Bool.false_eq_true, if_false, hb]; omega)
        (by simp only [Bool.false_eq_true, if_false, hb]; omega)
      rw [decide_eq_true e₀]
      exact hres
    · have hup : (if σ.head.1 = ((M.path i)[0]).1 then decide (σ.tail = σ.head)
          else decide (σ.head = σ.head)) = true := by simp [e₀]
      rw [hup] at hd
      have hb : (belowMultiplicities u T.layers (cableBase m)
          (M.turnMultiplicity m (pr 1).1 (pr 1).2) σ.head.1).getD σ.head.2 0 =
          M.turnMultiplicity m (pr 1).1 (pr 1).2 (M.path i)[0] := by
        simp [e₀, belowMultiplicities, hl, List.getD, h₀]
      have hres := slidesPlaces_pointCap (k := k) hcfg hle hd e (a := A) (a' := A + 1) rfl rfl
        (by simp only [if_true, hb]; omega) (by simp only [if_true, hb]; omega)
      rw [decide_eq_false (show σ.head.1 ≠ ((M.path i)[0]).1 by omega)]
      exact hres

variable {a : ℕ}

/-- The parallels of a left turn. -/
theorem isRunParallel_left (ha : a ≤ m i) {β : Turn r} (hβ : M.IsTurnOn m β)
    (hord : i = β.comp → a ≤ β.capAt ∧ a ≤ β.cupAt)
    (hβ' : β.reach = 0 ∨ β.reach = (M.path β.comp).length) :
    M.IsRunParallel m i (M.leftPairs i a a β) a := by
  have hL := M.one_lt_length_path i
  have hα := fun n => M.isTurnOn_runTurn (m := m) (i := i) ha ha n
  have hb0 : β.comp = i → β.reach ≠ 1 := fun e => by subst e; omega
  refine ⟨fun n hn => ?_, ?_, ?_, fun n h2 hnL => ?_⟩
  · have hx : (M.path i).getD 0 (0, 0) = (M.path i)[0] := by
      simp [List.getD, List.getElem?_eq_getElem (show 0 < (M.path i).length by omega)]
    simp only [hx, leftPairs, M.turnMultiplicity_path i _ _ (x := 0) (by omega), runTurn, true_and]
    rw [if_pos (show 0 < min n (M.path i).length by omega)]
    omega
  · refine ⟨if β.comp = i ∧ β.reach = (M.path i).length then [cap β.capAt] else [],
      if β.comp = i ∧ 1 ≤ β.reach then [cup (β.cupAt + 2)] else [], a, ?_, ?_, ?_⟩
    · rw [leftPairs, M.turnWords_mark _ _ (hα 1).reach_le hβ.reach_le i]
      simp only [runTurn, min_eq_left hL.le, true_and, le_refl, if_true, hL.ne, if_false,
        List.append_nil]
      split_ifs <;> first | rfl | (exfalso; omega)
    all_goals
      split_ifs with h
      · obtain ⟨h₁, h₂⟩ := hord h.1.symm
        simp only [strandAfter]
        split_ifs <;> first | rfl | (exfalso; omega)
      · rfl
  · rw [leftPairs, M.turnWords_between _ _ (hα 1).reach_le hβ.reach_le i Nat.one_pos hL]
    simp only [runTurn, min_eq_left hL.le, true_and, if_true]
    rw [if_neg fun h => hb0 h.1 h.2]
    rfl
  · rw [leftPairs, M.turnWords_between _ _ (hα n).reach_le hβ.reach_le i Nat.one_pos hL]
    simp only [runTurn, min_eq_left hnL, true_and]
    rw [if_neg fun h => hb0 h.1 h.2, if_neg (by omega)]
    rfl

/-- The parallels of a right turn, seen past the left one. -/
theorem isRunParallel_right (ha : a ≤ m i) {α : Turn r} (hα : M.IsTurnOn m α)
    (hα' : α.reach = 0 ∨ α.reach = (M.path α.comp).length) :
    M.IsRunParallel m i (M.rightPairs i a a α)
      (a + if α.comp = i ∧ 1 ≤ α.reach then 2 else 0) := by
  have hL := M.one_lt_length_path i
  have hβ := fun n => M.isTurnOn_runTurn (m := m) (i := i) ha ha n
  have ha0 : α.comp = i → α.reach ≠ 1 := fun e => by subst e; omega
  refine ⟨fun n hn => ?_, ?_, ?_, fun n h2 hnL => ?_⟩
  · have hx : (M.path i).getD 0 (0, 0) = (M.path i)[0] := by
      simp [List.getD, List.getElem?_eq_getElem (show 0 < (M.path i).length by omega)]
    simp only [hx, rightPairs, M.turnMultiplicity_path i _ _ (x := 0) (by omega), runTurn,
      true_and]
    by_cases h : α.comp = i ∧ 1 ≤ α.reach
    · rw [if_pos h, if_pos ⟨h.1, h.2⟩, if_pos (show 0 < min n (M.path i).length by omega)]
      omega
    · rw [if_neg h, if_pos (show 0 < min n (M.path i).length by omega)]
      split_ifs <;> omega
  · refine ⟨(if α.comp = i ∧ α.reach = (M.path i).length then [cap α.capAt] else []) ++
      (if α.comp = i ∧ 1 ≤ α.reach then [cup α.cupAt] else []), [],
      a + if α.comp = i ∧ 1 ≤ α.reach then 2 else 0, ?_, rfl, rfl⟩
    rw [rightPairs, M.turnWords_mark _ _ hα.reach_le (hβ 1).reach_le i]
    simp only [runTurn,
      min_eq_left hL.le, true_and, le_refl, if_true, hL.ne, if_false, List.nil_append,
      List.append_assoc]
  · rw [rightPairs, M.turnWords_between _ _ hα.reach_le (hβ 1).reach_le i Nat.one_pos hL]
    simp only [runTurn, min_eq_left hL.le, true_and, if_true]
    rw [if_neg (show ¬ (α.comp = i ∧ α.reach = 1) from fun h => ha0 h.1 h.2), List.append_nil]
  · rw [rightPairs, M.turnWords_between _ _ hα.reach_le (hβ n).reach_le i Nat.one_pos hL]
    simp only [runTurn, min_eq_left hnL, true_and]
    rw [if_neg (show ¬ n = 1 by omega),
      if_neg (show ¬ (α.comp = i ∧ α.reach = 1) from fun h => ha0 h.1 h.2)]
    rfl

end TangleMarking

end FoamCat

end
