/-
Turns with nowhere to go.
-/
import Canon.Lemmas.FoamCategories.Kirby.Windows.TurnSteps
import Canon.Lemmas.FoamCategories.Kirby.Windows.TurnTower

/-!
# The ends of turns

Without segments the towers of turns are cables of colours, and with one turn on its way they
are the cables with turnbacks of a satellite functor.  A turn that has gone all the way round is
the cable with two parallels more, with a cap and a cup at the mark.

## Main results

* `FoamCat.IsConfig.levelTower_eq`: configurations of turnbacks at one place are cables.
* `FoamCat.TangleMarking.turnTower_swap`: the sides of a turn alone.
* `FoamCat.TangleMarking.turnTower_colour`, `FoamCat.TangleMarking.turnTower_turnback`: cables.
* `FoamCat.TangleMarking.turnTower_full_left`, `FoamCat.TangleMarking.turnTower_full_right`: a
  turn all the way round, with the words at the mark.
-/

open Diagram.Layered

noncomputable section

namespace FoamCat

open PlanarPiece

variable {r : ℕ} {u v : List Bool}

/-- A row from turnbacks at every point. -/
theorem isRow_of_forall {a : ℕ} : ∀ {w : List (TangleStrand r)} {A B : List ℕ},
    A.length = w.length → B.length = w.length →
    (∀ (P : ℕ) x p q, w[P]? = some x → A[P]? = some p → B[P]? = some q → IsTurnback a p q) →
    IsTurnRow a w A B
  | [], [], [], _, _, _ => trivial
  | [], _ :: _, _, h, _, _ => by simp at h
  | [], [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _, _ => by simp at h
  | _ :: _, _ :: _, [], _, h, _ => by simp at h
  | x :: w, p :: A, q :: B, hA, hB, h =>
    ⟨h 0 x p q rfl rfl rfl, isRow_of_forall (by simpa using hA) (by simpa using hB)
      fun P y s t hy hs ht => h (P + 1) y s t hy hs ht⟩

/-- **Configurations of turnbacks at one place are cables.** -/
theorem IsConfig.levelTower_eq {ls : List (TangleLayer r)} {base : Option (Fin r) → ℕ}
    {ν : ℕ × ℕ → ℕ} {W : ℕ × ℕ → List PlanarPiece} {a : ℕ} (h : IsConfig u ls base ν W)
    (hW : ∀ Q, W Q = [] ∨ W Q = [cup a] ∨ W Q = [cap a]) (q : ℕ → ℤ) :
    levelTower u ls base ν a q = stateTower ls base ν (configPieces u ls base ν W) q := by
  have key : ∀ {up : Bool} {A B : ℕ} {Q : ℕ × ℕ}, IsPointWord up A B (W Q) →
      IsTurnback a A B ∧ W Q = if up then turnback a A B else turnback a B A := by
    intro up A B Q hQ
    obtain ⟨f, f', -⟩ := hQ
    rcases hW Q with e | e | e <;> rw [e] at f f' ⊢ <;> cases up <;>
      simp [Fits, wordAfter, PlanarPiece.after, place, ins] at f f' <;>
      simp [IsTurnback, turnback] <;> split_ifs <;> first | omega | simp_all
  have hrow : ∀ j ≤ ls.length, IsTurnRow a (levelWord u ls j) (belowMultiplicities u ls base ν j)
      (aboveMultiplicities u ls base ν j) := fun j hj =>
    isRow_of_forall (h j hj).1 (h j hj).2.1 fun P x p t hx hp ht =>
      (key ((h j hj).2.2 P x p t hx hp ht)).1
  rw [(levelTower_eq_config hrow).1]
  refine List.flatMap_congr fun j hj => stateLevel_congr ?_ rfl fun _ => rfl
  have hj' : j ≤ ls.length := Nat.lt_succ_iff.1 (List.mem_range.1 hj)
  refine List.ext_getElem? fun P => ?_
  simp only [configPieces, getElem?_levelPieces]
  rcases hx : (levelWord u ls j)[P]? with _ | x <;>
    rcases hp : (belowMultiplicities u ls base ν j)[P]? with _ | p <;>
    rcases hq : (aboveMultiplicities u ls base ν j)[P]? with _ | t <;>
    simp [turnbackWords, hx, hp, hq]
  exact congrArg _ (key ((h j hj').2.2 P x p t hx hp hq)).2.symm

/-- The tower of a configuration sees the base at the ends and up to parity. -/
theorem stateTower_configPieces_congr {ls : List (TangleLayer r)}
    {base base' : Option (Fin r) → ℕ} {ν : ℕ × ℕ → ℕ} {W : ℕ × ℕ → List PlanarPiece} {q : ℕ → ℤ}
    (hp : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim (u.map fun b => (none, b)) ls
      (v.map fun b => (none, b)))
    (h₀ : base none = base' none) (h : ∀ c, Odd (base c) ↔ Odd (base' c)) :
    stateTower ls base ν (configPieces u ls base ν W) q =
      stateTower ls base' ν (configPieces u ls base' ν W) q := by
  refine List.flatMap_congr fun j hj => ?_
  have hj' : j ≤ ls.length := Nat.lt_succ_iff.1 (List.mem_range.1 hj)
  have e₁ : belowMultiplicities u ls base ν j = belowMultiplicities u ls base' ν j := by
    cases j with
    | zero => simp [belowMultiplicities, levelWord, Function.comp_def, h₀]
    | succ i => rfl
  have e₂ : aboveMultiplicities u ls base ν j = aboveMultiplicities u ls base' ν j := by
    cases hl : ls[j]? with
    | none =>
      obtain rfl : j = ls.length := le_antisymm hj' (List.getElem?_eq_none_iff.1 hl)
      simp [aboveMultiplicities, (levelWord_eq hp).2, Function.comp_def, h₀]
    | some l => simp [aboveMultiplicities, hl]
  simp only [stateLevel, stateStage, configPieces, e₁, e₂, junctionBalance, oddCrossings_congr h]

namespace TangleMarking

variable {T : FramedTangle r u v} (M : TangleMarking T) {m : Fin r → ℕ} {α β : Turn r}

theorem turnWords_swap (γ δ : Turn r) (hα : α.reach = 0) (hγ : γ.reach = 0) :
    M.turnWords α δ = M.turnWords δ γ := by
  funext Q
  simp [turnWords, turnCap, turnCup, hα, hγ]
  by_cases h : 1 ≤ δ.reach
  · simp [show δ.reach ≠ 0 by omega]
  · simp [h]

/-- **A turn alone** may be taken on either side. -/
theorem turnTower_swap {γ : Turn r} (hα : α.reach = 0) (hγ : γ.reach = 0) (τ : Fin r → ℤ) :
    M.turnTower α β m τ = M.turnTower β γ m τ := by
  have e : M.turnMultiplicity m α β = M.turnMultiplicity m β γ := by
    funext s
    simp [turnMultiplicity, turnExtra, hα, hγ]
  rw [turnTower, turnTower, e, M.turnWords_swap γ β hα hγ]

/-- **Without turns**: the cable of colours. -/
theorem turnTower_colour (hα : α.reach = 0) (hβ : β.reach = 0) (τ : Fin r → ℤ) :
    M.turnTower α β m τ = M.colourTower τ m := by
  have hW : M.turnWords α β = fun _ => [] := by
    funext Q
    simp [turnWords, turnCap, turnCup, hα, hβ]
  have hν : M.turnMultiplicity m α β = segmentBase T.layers m := by
    funext s
    simp [turnMultiplicity, turnExtra, hα, hβ]
  have h := M.isConfig_turns (m := m) (α := ⟨α.comp, 0, 0, 0⟩) (β := ⟨β.comp, 0, 0, 0⟩)
    ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩ ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  have e : M.turnWords ⟨α.comp, 0, 0, 0⟩ ⟨β.comp, 0, 0, 0⟩ = fun _ => [] := by
    funext Q
    simp [turnWords, turnCap, turnCup]
  have e' : M.turnMultiplicity m ⟨α.comp, 0, 0, 0⟩ ⟨β.comp, 0, 0, 0⟩ =
      segmentBase T.layers m := by
    funext s
    simp [turnMultiplicity, turnExtra]
  rw [e, e'] at h
  rw [turnTower, hW, hν, colourTower_eq, h.levelTower_eq fun _ => Or.inl rfl]

/-- **A turn alone with its ends at one place is the turnbacks of a cable**, whatever the
shifts. -/
theorem stateTower_turnback (hα : M.IsTurnOn m α) (hp : α.reach < (M.path α.comp).length)
    (hab : α.capAt = α.cupAt) (hβ : β.reach = 0) (q : ℕ → ℤ) :
    stateTower T.layers (cableBase m) (M.turnMultiplicity m α β)
        (configPieces u T.layers (cableBase m) (M.turnMultiplicity m α β) (M.turnWords α β)) q =
      levelTower u T.layers (cableBase m) (fun s => segmentBase T.layers m s +
        if s ∈ (M.path α.comp).take α.reach then 2 else 0) α.capAt q := by
  have hν : M.turnMultiplicity m α β = fun s => segmentBase T.layers m s +
      if s ∈ (M.path α.comp).take α.reach then 2 else 0 := by
    funext s
    simp [turnMultiplicity, turnExtra, hβ]
  have h := M.isConfig_turns (α := α) (β := ⟨α.comp, 0, 0, 0⟩) hα
    ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  have e : M.turnWords α ⟨α.comp, 0, 0, 0⟩ = M.turnWords α β := by
    funext Q
    simp [turnWords, turnCap, turnCup, hβ]
  have e' : M.turnMultiplicity m α ⟨α.comp, 0, 0, 0⟩ = M.turnMultiplicity m α β := by
    funext s
    simp [turnMultiplicity, turnExtra, hβ]
  rw [e, e', hν] at h
  have hW : ∀ Q, M.turnWords α β Q = [] ∨ M.turnWords α β Q = [cup α.capAt] ∨
      M.turnWords α β Q = [cap α.capAt] := fun Q => by
    have hne : 1 ≤ α.reach → M.pathPoint α.comp α.reach ≠ M.pathPoint α.comp 0 := fun h' e => by
      obtain ⟨-, e⟩ := M.pathPoint_inj α.comp hp (by omega) e
      omega
    simp only [turnWords, turnCap, turnCup, hβ, Nat.add_zero, ← hab]
    by_cases h₁ : 1 ≤ α.reach
    · by_cases h₂ : Q = M.pathPoint α.comp α.reach
      · subst h₂
        simp [h₁, hne h₁]
      · by_cases h₃ : Q = M.pathPoint α.comp 0
        · simp [h₁, h₃, (hne h₁).symm]
        · simp [h₂, h₃]
    · simp [h₁]
  rw [hν, h.levelTower_eq hW]

/-- **One turn on its way**: the cable with a turnback. -/
theorem turnTower_turnback (hα : M.IsTurnOn m α) (hp : α.reach < (M.path α.comp).length)
    (hab : α.capAt = α.cupAt) (hβ : β.reach = 0) (t : Fin r → ℤ) (δ : ℤ) :
    M.turnTower α β m (fun c => t c - if c = α.comp then δ else 0) =
      M.turnbackTower t m α.comp ((M.path α.comp).take α.reach) α.capAt δ := by
  rw [turnTower, M.stateTower_turnback hα hp hab hβ, turnbackTower_eq,
    show (fun c => -(t c - if c = α.comp then δ else 0)) =
      fun c => -t c + if c = α.comp then δ else 0 from funext fun c => by ring]

/-- The multiplicities with two parallels more on a component. -/
theorem segmentBase_full (i : Fin r) (s : ℕ × ℕ) :
    segmentBase T.layers m s + (if s ∈ M.path i then 2 else 0) =
      segmentBase T.layers (Function.update m i (m i + 2)) s := by
  obtain ⟨⟨-, -, hmem, -⟩, hall⟩ := M.isCircuit i
  cases hs : segmentAt T.layers s with
  | none =>
    rw [if_neg fun h => by obtain ⟨σ, hσ, -⟩ := hmem s h; simp [hs] at hσ]
    simp [segmentBase, hs]
  | some σ =>
    by_cases h : s ∈ M.path i
    · obtain ⟨σ', hσ', hc⟩ := hmem s h
      obtain rfl : σ = σ' := Option.some_injective _ (hs.symm.trans hσ')
      simp [segmentBase, hs, h, hc, cableBase]
    · cases hc : σ.strand.1 with
      | none => simp [segmentBase, hs, h, hc, cableBase]
      | some c =>
        have hci : c ≠ i := fun e => h (hall s σ hs (e ▸ hc))
        simp [segmentBase, hs, h, hc, cableBase, hci]

theorem odd_cableBase_update (i : Fin r) (c : Option (Fin r)) :
    Odd (cableBase m c) ↔ Odd (cableBase (Function.update m i (m i + 2)) c) := by
  cases c with
  | none => rfl
  | some c =>
    by_cases h : c = i
    · subst h
      simp [cableBase, Nat.odd_add]
    · simp [cableBase, h]

/-- **The left turn all the way round**: the multiplicities and the base are those of the other
turn on two parallels more, with its places moved past them, and so are the words off the mark. -/
theorem turnTower_full_left (hβ : β.reach ≤ (M.path β.comp).length)
    (hp : α.reach = (M.path α.comp).length) (τ : Fin r → ℤ) :
    let m' := Function.update m α.comp (m α.comp + 2)
    let d := if α.comp = β.comp then 2 else 0
    let α' : Turn r := { α with reach := 0 }
    let β' : Turn r := { β with capAt := β.capAt + d, cupAt := β.cupAt + d }
    M.turnTower α β m τ = stateTower T.layers (cableBase m') (M.turnMultiplicity m' α' β')
        (configPieces u T.layers (cableBase m') (M.turnMultiplicity m' α' β') (M.turnWords α β))
        (M.levelShift fun c => -τ c) ∧
      (∀ Q, Q ≠ M.point α.comp → M.turnWords α β Q = M.turnWords α' β' Q) ∧
      M.turnWords α β (M.point α.comp) = M.turnCap β' 0 (M.point α.comp) ++
        [cap α.capAt, cup α.cupAt] ++ M.turnCup β' 0 (M.point α.comp) := by
  intro m' d α' β'
  have hL := M.one_lt_length_path α.comp
  have h1 : 1 ≤ α.reach := by omega
  have hshift : ∀ Q, M.turnCap β
      (if α.comp = β.comp ∧ 1 ≤ β.reach ∧ β.reach ≤ α.reach then 2 else 0) Q =
      M.turnCap β' 0 Q ∧
      M.turnCup β (if α.comp = β.comp ∧ 1 ≤ α.reach then 2 else 0) Q = M.turnCup β' 0 Q := by
    intro Q
    by_cases h : α.comp = β.comp
    · have hle : β.reach ≤ α.reach := by rw [hp, h]; exact hβ
      constructor <;> by_cases hq : 1 ≤ β.reach <;>
        simp [turnCap, turnCup, β', d, h, hq, h1, hle]
    · simp [turnCap, turnCup, β', d, h]
  refine ⟨?_, fun Q hQ => ?_, ?_⟩
  · have hν : M.turnMultiplicity m α β = M.turnMultiplicity m' α' β' := by
      funext s
      simp [turnMultiplicity, turnExtra, α', β', m', hp, ← M.segmentBase_full (m := m) α.comp s]
    rw [turnTower, hν]
    exact stateTower_configPieces_congr T.isPath rfl (odd_cableBase_update α.comp)
  · rw [← M.pathPoint_zero] at hQ
    have e₁ : M.turnCap α 0 Q = [] := by simp [turnCap, hp, pathPoint_length, hQ]
    have e₂ : M.turnCup α 0 Q = [] := by simp [turnCup, hQ]
    simp only [turnWords, (hshift Q).1, (hshift Q).2, e₁, e₂]
    rcases Nat.eq_zero_or_pos β.reach with h | h
    · simp [turnCap, turnCup, α', β', h]
    · simp [turnCap, turnCup, α', β', h.ne']
  · rw [← M.pathPoint_zero]
    simp only [turnWords, (hshift _).1, (hshift _).2]
    simp [turnCap, turnCup, hp, pathPoint_length, show 1 ≤ (M.path α.comp).length from hL.le]

/-- **The right turn all the way round**: the multiplicities and the base are those of the left
turn on two parallels more, and so are the words off the mark. -/
theorem turnTower_full_right (hα : α.reach ≤ (M.path α.comp).length)
    (hq : β.reach = (M.path β.comp).length) (τ : Fin r → ℤ) :
    let m' := Function.update m β.comp (m β.comp + 2)
    let β' : Turn r := { β with reach := 0 }
    let d := if α.comp = β.comp ∧ α.reach = (M.path α.comp).length then 2 else 0
    let d' := if α.comp = β.comp ∧ 1 ≤ α.reach then 2 else 0
    M.turnTower α β m τ = stateTower T.layers (cableBase m') (M.turnMultiplicity m' α β')
        (configPieces u T.layers (cableBase m') (M.turnMultiplicity m' α β') (M.turnWords α β))
        (M.levelShift fun c => -τ c) ∧
      (∀ Q, Q ≠ M.point β.comp → M.turnWords α β Q = M.turnWords α β' Q) ∧
      M.turnWords α β (M.point β.comp) = [cap (β.capAt + d)] ++
        M.turnWords α β' (M.point β.comp) ++ [cup (β.cupAt + d')] := by
  intro m' β' d d'
  have hL := M.one_lt_length_path β.comp
  have hs : ∀ Q, M.turnWords α β' Q = M.turnCap α 0 Q ++ M.turnCup α 0 Q := fun Q => by
    simp [turnWords, turnCap, turnCup, β']
  refine ⟨?_, fun Q hQ => ?_, ?_⟩
  · have hν : M.turnMultiplicity m α β = M.turnMultiplicity m' α β' := by
      funext s
      have h := M.segmentBase_full (m := m) β.comp s
      simp [turnMultiplicity, turnExtra, β', m', hq]
      omega
    rw [turnTower, hν]
    exact stateTower_configPieces_congr T.isPath rfl (odd_cableBase_update β.comp)
  · rw [← M.pathPoint_zero] at hQ
    have e₁ : ∀ n, M.turnCap β n Q = [] := fun n => by
      simp [turnCap, hq, pathPoint_length, hQ]
    have e₂ : ∀ n, M.turnCup β n Q = [] := fun n => by simp [turnCup, hQ]
    rw [hs]
    simp only [turnWords, e₁, e₂, List.nil_append, List.append_nil]
  · rw [hs, ← M.pathPoint_zero]
    have hd : (α.comp = β.comp ∧ 1 ≤ β.reach ∧ β.reach ≤ α.reach) ↔
        (α.comp = β.comp ∧ α.reach = (M.path α.comp).length) := by
      refine and_congr_right fun e => ?_
      rw [hq, ← e]
      exact ⟨fun h => le_antisymm hα h.2, fun h => ⟨by rw [e]; omega, h.ge⟩⟩
    simp only [turnWords, hd]
    simp [turnCap, turnCup, hq, pathPoint_length, d, d', show 1 ≤ (M.path β.comp).length from hL.le]

end TangleMarking

end FoamCat

end
