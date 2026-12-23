/-
The moves at the marks between towers of turns.
-/
import Canon.Lemmas.FoamCategories.Kirby.SatelliteExistence.SatelliteFamily
import Canon.Lemmas.FoamCategories.Kirby.Windows.MarkMove
import Canon.Lemmas.FoamCategories.Kirby.Windows.TurnEnds

/-!
# Moves at the marks

A turn that has gone all the way round, with its cap and its cup at one place, becomes two
parallels more by a saddle at the mark, whatever the other turn does; the shift of the component
drops by one.  So does the change of one end of such a turn to a neighbouring place.

## Main results

* `FoamCat.TangleMarking.exists_isTopMove_turns`: moves between towers of turns.
* `FoamCat.TangleMarking.exists_isTopMove_left`, `FoamCat.TangleMarking.exists_isTopMove_right`:
  a turn all the way round becomes two parallels, and back.
* `FoamCat.TangleMarking.exists_isTopMove_mixed`: one end of a turn alone to the next place.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

open PlanarPiece

/-- Configurations see the base at the ends alone. -/
theorem IsConfig.congr_base {r : ℕ} {u v : List Bool} {ls : List (TangleLayer r)}
    {base base' : Option (Fin r) → ℕ} {ν : ℕ × ℕ → ℕ} {W : ℕ × ℕ → List PlanarPiece}
    (hp : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim (u.map fun b => (none, b)) ls
      (v.map fun b => (none, b)))
    (h₀ : base none = base' none) (h : IsConfig u ls base ν W) : IsConfig u ls base' ν W := by
  intro j hj
  have e₁ : belowMultiplicities u ls base' ν j = belowMultiplicities u ls base ν j := by
    cases j with
    | zero => simp [belowMultiplicities, levelWord, Function.comp_def, h₀]
    | succ i => rfl
  have e₂ : aboveMultiplicities u ls base' ν j = aboveMultiplicities u ls base ν j := by
    cases hl : ls[j]? with
    | none =>
      obtain rfl : j = ls.length := le_antisymm hj (List.getElem?_eq_none_iff.1 hl)
      simp [aboveMultiplicities, (levelWord_eq hp).2, Function.comp_def, h₀]
    | some l => simp [aboveMultiplicities, hl]
  rw [e₁, e₂]
  exact h j hj

namespace TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T)
  {m m' : Fin r → ℕ} {i : Fin r} {α β α' β' : Turn r}

/-- Words of turns are caps and then cups. -/
theorem exists_caps_cups_turnWords (α β : Turn r) (Q : ℕ × ℕ) :
    ∃ a b, M.turnWords α β Q = a ++ b ∧ (∀ p ∈ a, ∃ i, p = cap i) ∧
      ∀ p ∈ b, ∃ i, p = cup i := by
  refine ⟨_, _, List.append_assoc (_ ++ _) (M.turnCup α 0 Q) (M.turnCup β _ Q), fun p hp => ?_,
    fun p hp => ?_⟩
  · simp only [List.mem_append, turnCap] at hp
    rcases hp with hp | hp <;> split_ifs at hp <;> simp at hp <;> exact ⟨_, hp⟩
  · simp only [List.mem_append, turnCup] at hp
    rcases hp with hp | hp <;> split_ifs at hp <;> simp at hp <;> exact ⟨_, hp⟩

/-- A turn has no piece at the mark of another component. -/
theorem turnCap_point {t : Turn r} (ht : t.reach ≤ (M.path t.comp).length) (d : ℕ)
    (h : t.comp ≠ i) : M.turnCap t d (M.point i) = [] := by
  rw [turnCap, if_neg]
  rintro ⟨-, e⟩
  rw [← M.pathPoint_zero] at e
  have := M.one_lt_length_path i
  exact h ((M.pathPoint_reach_iff i t ht (by omega)).1 e).1

/-- A turn has no cup at the mark of another component. -/
theorem turnCup_point {t : Turn r} (d : ℕ) (h : t.comp ≠ i) :
    M.turnCup t d (M.point i) = [] := by
  rw [turnCup, if_neg]
  rintro ⟨-, e⟩
  rw [← M.pathPoint_zero] at e
  have := M.one_lt_length_path i
  exact h ((M.pathPoint_zero_iff i t (by omega)).1 e).1

/-- The shift of a component one less is the shift of its level one more. -/
theorem levelShift_sub_single (τ : Fin r → ℤ) (j : ℕ) :
    M.levelShift (fun c => -(τ - Pi.single i 1 : Fin r → ℤ) c) j =
      M.levelShift (fun c => -τ c) j + if (M.point i).1 = j then 1 else 0 := by
  rw [← M.levelShift_add]
  congr 1
  funext c
  by_cases h : c = i
  · subst h
    simp
    ring
  · simp [h]

variable {k : Type} [Field k]

/-- **Moves between towers of turns** with equal multiplicities, whose words differ at the mark
of `i` by a saddle. -/
theorem exists_isTopMove_turns (hα : M.IsTurnOn m α) (hβ : M.IsTurnOn m β)
    (hα' : M.IsTurnOn m' α') (hβ' : M.IsTurnOn m' β')
    (hν : M.turnMultiplicity m α β = M.turnMultiplicity m' α' β')
    (hpar : ∀ c, Odd (cableBase m c) ↔ Odd (cableBase m' c))
    (hoff : ∀ Q, Q ≠ M.point i → M.turnWords α β Q = M.turnWords α' β' Q)
    (hs : (∀ n, Fits n (M.turnWords α β (M.point i)) → Fits n (M.turnWords α' β' (M.point i)) →
        SaddleAbove n (M.turnWords α β (M.point i)) (M.turnWords α' β' (M.point i)) ∨
          SaddleBelow n (M.turnWords α β (M.point i)) (M.turnWords α' β' (M.point i))) ∨
      ∀ n, Fits n (M.turnWords α' β' (M.point i)) → Fits n (M.turnWords α β (M.point i)) →
        SaddleAbove n (M.turnWords α' β' (M.point i)) (M.turnWords α β (M.point i)) ∨
          SaddleBelow n (M.turnWords α' β' (M.point i)) (M.turnWords α β (M.point i)))
    {τ τ' : Fin r → ℤ} (hτ : τ' = τ - Pi.single i 1) :
    ∃ f : M.turnObj k hα hβ τ ⟶ M.turnObj k hα' hβ' τ',
      IsTopMove (2 * (M.point i).1) f := by
  have h := (M.isConfig_turns hα hβ).congr_base (base := cableBase m) (base' := cableBase m') T.isPath rfl
  rw [hν] at h
  have h' := M.isConfig_turns hα' hβ'
  obtain ⟨hj, d, hd⟩ := M.exists_point_strand i
  have eS : M.turnTower α β m τ = stateTower T.layers (cableBase m') (M.turnMultiplicity m' α' β')
      (configPieces u T.layers (cableBase m') (M.turnMultiplicity m' α' β') (M.turnWords α β))
      (M.levelShift fun c => -τ c) := by
    rw [turnTower, hν]
    exact stateTower_configPieces_congr T.isPath rfl hpar
  have key : ∀ {S S' : List TowerStage} (_ : S = stateTower T.layers (cableBase m')
        (M.turnMultiplicity m' α' β')
        (configPieces u T.layers (cableBase m') (M.turnMultiplicity m' α' β') (M.turnWords α β))
        (M.levelShift fun c => -τ c))
      (_ : S' = M.turnTower α' β' m' τ') (hS : towerAfter u.length S = v.length)
      (hS' : towerAfter u.length S' = v.length),
      ∃ f : towerArrow k u.length S hS ⟶ towerArrow k u.length S' hS',
        IsTopMove (2 * (M.point i).1) f := by
    rintro _ _ rfl rfl hS hS'
    refine exists_isTopMove_point (k := k) rfl h h' hj (List.getElem?_eq_some_iff.1 hd).1 hoff
      ?_ (M.exists_caps_cups_turnWords α β) (M.exists_caps_cups_turnWords α' β')
      (q := M.levelShift fun c => -τ c) (q' := M.levelShift fun c => -τ' c)
      (fun l hl => ?_) ?_ hS hS'
    · exact hs.imp (fun hs up a b hw hw' => hs _ hw.1 hw'.1) fun hs up a b hw hw' => hs _ hw.1 hw'.1
    · rw [hτ, M.levelShift_sub_single, if_neg (Ne.symm hl), add_zero]
    · rw [hτ, M.levelShift_sub_single, if_pos rfl]
  exact key eS rfl (M.towerAfter_turnTower hα hβ τ) (M.towerAfter_turnTower hα' hβ' τ')

/-- The places of a turn past two parallels put in at another one. -/
abbrev _root_.FoamCat.Turn.shifted (t : Turn r) (d : ℕ) : Turn r :=
  { t with capAt := t.capAt + d, cupAt := t.cupAt + d }

theorem IsTurnOn.withoutReach {t : Turn r} (h : M.IsTurnOn m t) (hi : t.comp = i) :
    M.IsTurnOn (Function.update m i (m i + 2)) { t with reach := 0 } := by
  subst hi
  exact ⟨by simp; exact h.capAt_le.trans (Nat.le_add_right _ 2),
    by simp; exact h.cupAt_le.trans (Nat.le_add_right _ 2), Nat.zero_le _⟩

theorem IsTurnOn.shifted {t : Turn r} (h : M.IsTurnOn m t) (i : Fin r) :
    M.IsTurnOn (Function.update m i (m i + 2)) (t.shifted (if i = t.comp then 2 else 0)) := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  by_cases e : i = t.comp
  · subst e
    exact ⟨by simp; omega, by simp; omega, h₃⟩
  · refine ⟨?_, ?_, h₃⟩ <;>
      simp [Turn.shifted, e, Function.update_of_ne (Ne.symm e), h₁, h₂]

theorem IsTurnOn.beside {t : Turn r} (h : M.IsTurnOn m t) (i : Fin r) :
    M.IsTurnOn (Function.update m i (m i + 2)) t := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  by_cases e : i = t.comp
  · subst e
    exact ⟨by simp; omega, by simp; omega, h₃⟩
  · refine ⟨?_, ?_, h₃⟩ <;> simp [Function.update_of_ne (Ne.symm e), h₁, h₂]

/-- **The left turn all the way round becomes two parallels**, and back; the places of the other
move past them. -/
theorem exists_isTopMove_left (hα : M.IsTurnOn m α) (hβ : M.IsTurnOn m β) (hi : α.comp = i)
    (hp : α.reach = (M.path α.comp).length) (ha : α.capAt = α.cupAt) (hb : β.capAt = β.cupAt)
    (hord : α.comp = β.comp → α.capAt ≤ β.capAt) (τ τ' : Fin r → ℤ)
    (hτ : τ' = τ - Pi.single i 1) :
    (∃ f : M.turnObj k hα hβ τ ⟶ M.turnObj k (hα.withoutReach M hi) (hβ.shifted M i) τ',
      IsTopMove (2 * (M.point i).1) f) ∧
    ∃ f : M.turnObj k (hα.withoutReach M hi) (hβ.shifted M i) τ ⟶ M.turnObj k hα hβ τ',
      IsTopMove (2 * (M.point i).1) f := by
  subst hi
  obtain ⟨-, hoff, hmark⟩ := M.turnTower_full_left (m := m) hβ.reach_le hp τ
  have hν : M.turnMultiplicity m α β = M.turnMultiplicity (Function.update m α.comp (m α.comp + 2))
      { α with reach := 0 } (β.shifted (if α.comp = β.comp then 2 else 0)) := by
    funext s
    simp [turnMultiplicity, turnExtra, hp, ← M.segmentBase_full (m := m) α.comp s]
  have hw : M.turnWords { α with reach := 0 } (β.shifted (if α.comp = β.comp then 2 else 0))
      (M.point α.comp) =
      M.turnCap (β.shifted (if α.comp = β.comp then 2 else 0)) 0 (M.point α.comp) ++
        M.turnCup (β.shifted (if α.comp = β.comp then 2 else 0)) 0 (M.point α.comp) := by
    have h0 : ¬ (1 ≤ β.reach ∧ β.reach = 0) := by omega
    simp only [turnWords, turnCap, turnCup]
    simp [h0]
  have hs : ∀ n, Fits n (M.turnWords α β (M.point α.comp)) →
      SaddleAbove n (M.turnWords α β (M.point α.comp))
        (M.turnWords { α with reach := 0 } (β.shifted (if α.comp = β.comp then 2 else 0))
          (M.point α.comp)) := by
    intro n hn
    rw [hmark] at hn ⊢
    rw [hw]
    rw [← ha] at hn ⊢
    by_cases hc : α.comp = β.comp
    · have hc' := hord hc
      have hL := M.one_lt_length_path β.comp
      simp only [turnCap, turnCup, Nat.add_zero, ← hb, hc,
        ← M.pathPoint_zero] at hn ⊢
      by_cases h0 : 1 ≤ β.reach
      · by_cases hL' : M.pathPoint β.comp 0 = M.pathPoint β.comp β.reach
        · simp only [h0, hL', and_self, if_true, List.cons_append, List.nil_append,
            Fits, place, ins, PlanarPiece.after] at hn ⊢
          obtain ⟨n, rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
          exact (saddle_turnback_left hc' (by omega)).2
        · simp only [h0, hL', and_self, and_false, if_true, if_false, List.cons_append,
            List.nil_append, Fits, place, ins, PlanarPiece.after] at hn ⊢
          exact (saddle_turnback_left hc' (by omega)).1
      · simp only [h0, false_and, if_false, List.nil_append, List.append_nil, Fits, place,
          ins] at hn ⊢
        exact ⟨α.capAt, by simp only [wordAfter]; omega, WordMove.refl _ _⟩
    · have h₁ := M.turnCap_point (t := β.shifted (if α.comp = β.comp then 2 else 0)) hβ.reach_le 0
        (Ne.symm hc)
      have h₂ := M.turnCup_point (t := β.shifted (if α.comp = β.comp then 2 else 0)) 0
        (Ne.symm hc)
      simp only [h₁, h₂, List.nil_append, List.append_nil, Fits, place, ins] at hn ⊢
      exact ⟨α.capAt, by simp only [wordAfter]; omega, WordMove.refl _ _⟩
  exact ⟨M.exists_isTopMove_turns hα hβ _ _ hν (odd_cableBase_update α.comp) hoff
      (Or.inl fun n hn _ => Or.inl (hs n hn)) hτ,
    M.exists_isTopMove_turns _ _ hα hβ hν.symm (fun c => (odd_cableBase_update α.comp c).symm)
      (fun Q hQ => (hoff Q hQ).symm) (Or.inr fun n hn _ => Or.inl (hs n hn)) hτ⟩

/-- **The right turn all the way round becomes two parallels**, and back. -/
theorem exists_isTopMove_right (hα : M.IsTurnOn m α) (hβ : M.IsTurnOn m β) (hi : β.comp = i)
    (hq : β.reach = (M.path β.comp).length) (ha : α.capAt = α.cupAt) (hb : β.capAt = β.cupAt)
    (hord : α.comp = β.comp → α.capAt ≤ β.capAt) (τ τ' : Fin r → ℤ)
    (hτ : τ' = τ - Pi.single i 1) :
    (∃ f : M.turnObj k hα hβ τ ⟶ M.turnObj k (hα.beside M i) (hβ.withoutReach M hi) τ',
      IsTopMove (2 * (M.point i).1) f) ∧
    ∃ f : M.turnObj k (hα.beside M i) (hβ.withoutReach M hi) τ ⟶ M.turnObj k hα hβ τ',
      IsTopMove (2 * (M.point i).1) f := by
  subst hi
  obtain ⟨-, hoff, hmark⟩ := M.turnTower_full_right (m := m) hα.reach_le hq τ
  have hν : M.turnMultiplicity m α β = M.turnMultiplicity (Function.update m β.comp (m β.comp + 2))
      α { β with reach := 0 } := by
    funext s
    have h := M.segmentBase_full (m := m) β.comp s
    simp [turnMultiplicity, turnExtra, hq]
    omega
  have hs : ∀ n, Fits n (M.turnWords α β (M.point β.comp)) →
      SaddleAbove n (M.turnWords α β (M.point β.comp))
        (M.turnWords α { β with reach := 0 } (M.point β.comp)) := by
    intro n hn
    rw [hmark] at hn ⊢
    have hw : M.turnWords α { β with reach := 0 } (M.point β.comp) =
        M.turnCap α 0 (M.point β.comp) ++ M.turnCup α 0 (M.point β.comp) := by
      simp [turnWords, turnCap, turnCup]
    rw [hw, ← hb] at hn ⊢
    by_cases hc : α.comp = β.comp
    · have hc' := hord hc
      have hL := M.one_lt_length_path α.comp
      by_cases h0 : 1 ≤ α.reach
      · have hpt : M.pathPoint α.comp 0 = M.pathPoint α.comp α.reach ↔
            α.reach = (M.path α.comp).length := by
          rw [M.pathPoint_reach_iff α.comp α hα.reach_le (by omega)]
          exact ⟨fun h => h.2.elim (fun e => absurd e (by omega)) (·.1),
            fun e => ⟨rfl, Or.inr ⟨e, rfl⟩⟩⟩
        by_cases hL' : α.reach = (M.path α.comp).length
        · simp only [turnCap, turnCup, Nat.add_zero, ← ha, ← hc, ← M.pathPoint_zero, hpt.2 hL',
            hL', show 1 ≤ (M.path α.comp).length by omega, and_self, if_true,
            List.cons_append, List.nil_append, Fits, place, ins, PlanarPiece.after] at hn ⊢
          obtain ⟨n, rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
          exact (saddle_turnback_right hc' (by omega)).2
        · have hpt' : M.pathPoint α.comp 0 ≠ M.pathPoint α.comp α.reach := fun e => hL' (hpt.1 e)
          simp only [turnCap, turnCup, Nat.add_zero, ← ha, ← hc, ← M.pathPoint_zero, hpt', hL',
            h0, and_self, and_false, if_true, if_false, List.cons_append, List.nil_append, Fits,
            place, ins, PlanarPiece.after] at hn ⊢
          exact (saddle_turnback_right hc' (by omega)).1
      · have h1 : ¬ α.reach = (M.path α.comp).length := by omega
        rw [hc] at h1
        simp only [turnCap, turnCup, h0, hc, h1, false_and, and_false, if_false, List.nil_append,
          List.append_nil, Nat.add_zero, List.cons_append, Fits, place, ins] at hn ⊢
        exact ⟨β.capAt, by simp only [wordAfter]; omega, WordMove.refl _ _⟩
    · simp only [M.turnCap_point hα.reach_le 0 hc, M.turnCup_point (t := α) 0 hc, hc, false_and,
        if_false, List.nil_append, List.append_nil, Nat.add_zero, List.cons_append, Fits, place,
        ins] at hn ⊢
      exact ⟨β.capAt, by simp only [wordAfter]; omega, WordMove.refl _ _⟩
  exact ⟨M.exists_isTopMove_turns hα hβ _ _ hν (odd_cableBase_update β.comp) hoff
      (Or.inl fun n hn _ => Or.inl (hs n hn)) hτ,
    M.exists_isTopMove_turns _ _ hα hβ hν.symm (fun c => (odd_cableBase_update β.comp c).symm)
      (fun Q hQ => (hoff Q hQ).symm) (Or.inr fun n hn _ => Or.inl (hs n hn)) hτ⟩

/-- **One end of a turn alone moves to the next place**, both ways: from the turn at `a` or at
`c` to the turn with the cap at `a` and the cup at `c`. -/
theorem exists_isTopMove_mixed {a c : ℕ} (ha : a ≤ m i) (hc : c ≤ m i)
    (hac : a + 1 = c ∨ c + 1 = a) (hβ : M.IsTurnOn m β) (hr : β.reach = 0) {x : ℕ}
    (hx : x = a ∨ x = c) (τ τ' : Fin r → ℤ) (hτ : τ' = τ - Pi.single i 1) :
    have hxm : x ≤ m i := by rcases hx with rfl | rfl <;> assumption
    (∃ f : M.turnObj k (α := ⟨i, x, x, (M.path i).length⟩) ⟨hxm, hxm, le_rfl⟩ hβ τ ⟶
        M.turnObj k (α := ⟨i, a, c, (M.path i).length⟩) ⟨ha, hc, le_rfl⟩ hβ τ',
      IsTopMove (2 * (M.point i).1) f) ∧
    ∃ f : M.turnObj k (α := ⟨i, a, c, (M.path i).length⟩) ⟨ha, hc, le_rfl⟩ hβ τ ⟶
        M.turnObj k (α := ⟨i, x, x, (M.path i).length⟩) ⟨hxm, hxm, le_rfl⟩ hβ τ',
      IsTopMove (2 * (M.point i).1) f := by
  intro hxm
  have hL := M.one_lt_length_path i
  have hmark : ∀ p q, M.turnWords ⟨i, p, q, (M.path i).length⟩ β (M.point i) =
      [cap p, cup q] := fun p q => by
    rw [← M.pathPoint_zero]
    simp [turnWords, turnCap, turnCup, hr, pathPoint_length, show 1 ≤ (M.path i).length by omega]
  have hoff : ∀ p q p' q', ∀ Q, Q ≠ M.point i →
      M.turnWords ⟨i, p, q, (M.path i).length⟩ β Q =
        M.turnWords ⟨i, p', q', (M.path i).length⟩ β Q := fun p q p' q' Q hQ => by
    rw [← M.pathPoint_zero] at hQ
    simp [turnWords, turnCap, turnCup, hr, pathPoint_length, hQ]
  have hν : ∀ p q p' q', M.turnMultiplicity m ⟨i, p, q, (M.path i).length⟩ β =
      M.turnMultiplicity m ⟨i, p', q', (M.path i).length⟩ β := fun _ _ _ _ => rfl
  have hs : ∀ n, Fits n (M.turnWords ⟨i, x, x, (M.path i).length⟩ β (M.point i)) →
      Fits n (M.turnWords ⟨i, a, c, (M.path i).length⟩ β (M.point i)) →
      SaddleAbove n (M.turnWords ⟨i, x, x, (M.path i).length⟩ β (M.point i))
          (M.turnWords ⟨i, a, c, (M.path i).length⟩ β (M.point i)) ∨
        SaddleBelow n (M.turnWords ⟨i, x, x, (M.path i).length⟩ β (M.point i))
          (M.turnWords ⟨i, a, c, (M.path i).length⟩ β (M.point i)) := by
    intro n hn hn'
    rw [hmark] at hn hn' ⊢
    simp only [Fits, place, ins, PlanarPiece.after] at hn hn'
    obtain ⟨s₁, s₂⟩ := saddle_turnback_mixed (n := n) hac (by omega) (by omega)
    rw [hmark]
    rcases hx with rfl | rfl
    exacts [Or.inl s₁, Or.inr s₂]
  exact ⟨M.exists_isTopMove_turns _ hβ _ hβ (hν _ _ _ _) (fun _ => Iff.rfl) (hoff _ _ _ _)
      (Or.inl hs) hτ,
    M.exists_isTopMove_turns _ hβ _ hβ (hν _ _ _ _) (fun _ => Iff.rfl) (hoff _ _ _ _)
      (Or.inr hs) hτ⟩

end TangleMarking

end FoamCat

end
