/-
Dots of parallels and the runs of a turn.
-/
import Canon.Lemmas.FoamCategories.Kirby.Windows.MarkMove
import Canon.Lemmas.FoamCategories.Kirby.Windows.StaticDots
import Canon.Lemmas.FoamCategories.Kirby.Windows.TurnEnds
import Canon.Lemmas.FoamCategories.Kirby.Windows.TurnRun

/-!
# Dots and runs

While one turn runs around its component, every parallel of the cable carries a dot at its marked
point, seen from below and from above.  One of the two sides is outside each window, so the dot
passes the birth, the slides and the death exactly.  At the end the two ends below the cap at the
mark carry one dot, and the saddle at the mark leads to the cable with two parallels more.

## Main results

* `FoamCat.TangleMarking.exists_turnDot`: the dots of the parallels beside a turn.
* `FoamCat.TangleMarking.TurnRun.IsRun.comp_cupPart_dot`,
  `FoamCat.TangleMarking.TurnRun.IsRun.comp_capPart_dot`: dots pass the halves of cups and caps.
* `FoamCat.TangleMarking.exists_turnbackDot`: the two new parallels carry one dot.
* `FoamCat.TangleMarking.colourTower_eq_full`: the cable of colours as a configuration.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

open PlanarPiece

variable {r : ℕ} {k : Type} [Field k]

namespace TangleMarking

variable {u v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T) {m m' : Fin r → ℕ}
  {i : Fin r} {a : ℕ} {β : Turn r}

/-- The multiplicities beside a level see the colours at the ends alone. -/
theorem sideMultiplicities_base (ν : ℕ × ℕ → ℕ) {j : ℕ} (hj : j ≤ T.layers.length) :
    belowMultiplicities u T.layers (cableBase m) ν j =
        belowMultiplicities u T.layers (cableBase m') ν j ∧
      aboveMultiplicities u T.layers (cableBase m) ν j =
        aboveMultiplicities u T.layers (cableBase m') ν j := by
  constructor
  · cases j with
    | zero => simp [belowMultiplicities, levelWord, cableBase]
    | succ j => rfl
  · cases hl : T.layers[j]? with
    | none =>
      obtain rfl : j = T.layers.length := le_antisymm hj (List.getElem?_eq_none_iff.1 hl)
      simp [aboveMultiplicities, (levelWord_eq T.isPath).2, cableBase, Function.comp_def]
    | some l => simp [aboveMultiplicities, hl]

theorem isConfig_base {ν : ℕ × ℕ → ℕ} {W : ℕ × ℕ → List PlanarPiece}
    (h : IsConfig u T.layers (cableBase m) ν W) : IsConfig u T.layers (cableBase m') ν W :=
  fun j hj => by
    obtain ⟨e₁, e₂⟩ := sideMultiplicities_base (T := T) (m := m) (m' := m') ν hj
    rw [← e₁, ← e₂]
    exact h j hj

/-- A turn all the way round alone has the multiplicities of two parallels more. -/
theorem turnMultiplicity_full {α : Turn r} (hα : α.reach = (M.path α.comp).length)
    (hβ0 : β.reach = 0) (hs : IsTurnStep α.comp m m') :
    M.turnMultiplicity m α β = segmentBase T.layers m' := by
  funext s
  rw [hs.eq_addTwo, show addTwo m α.comp = Function.update m α.comp (m α.comp + 2) from rfl,
    ← M.segmentBase_full]
  simp [turnMultiplicity, turnExtra, hα, hβ0]

/-- **One side of a mark is outside a window**, and the place of a parallel there stays. -/
theorem exists_markSide {s : ℕ × ℕ} {σ : Segment r} {ν ν' : ℕ × ℕ → ℕ}
    {W W' : ℕ × ℕ → List PlanarPiece} {q q' : ℕ → ℤ}
    (h : IsWindowChange u T.layers (cableBase m) s σ ν ν' W W' q q') (c : Fin r) (x : ℕ) :
    ∃ above, IsOutside s.1 (2 * (M.point c).1) (M.markPlace m a ν c x above) ∧
      M.markPlace m a ν' c x above = M.markPlace m a ν c x above := by
  by_cases e : (M.point c).1 = s.1 + 1
  · refine ⟨true, ⟨by omega, fun h' => absurd h' (by omega), fun _ => ?_⟩, ?_⟩
    · simp [markPlace, junctionPlace]
    · simp only [markPlace, junctionPlace, if_true, e, h.outside_eq.2]
  · refine ⟨false, ⟨by omega, fun _ => ?_, fun h' => absurd h' (by omega)⟩, ?_⟩
    · simp [markPlace, junctionPlace]
    · have he : belowMultiplicities u T.layers (cableBase m) ν' (M.point c).1 =
          belowMultiplicities u T.layers (cableBase m) ν (M.point c).1 := by
        cases hj : (M.point c).1 with
        | zero => rfl
        | succ j =>
          simp only [belowMultiplicities]
          cases T.layers[j]? with
          | none => rfl
          | some l =>
            exact List.map_congr_left fun t _ => (h.mult_eq (j, t) fun e' => e (by
              rw [hj, ← e'])).symm
      simp only [markPlace, junctionPlace, Bool.false_eq_true, if_false, he]

/-- **The dot of a parallel beside a turn** on its way or all the way round. -/
theorem exists_turnDot (ha : a ≤ m i) (hβ : M.IsTurnOn m β) (hβ0 : β.reach = 0) (n : ℕ)
    {c : Fin r} {x : ℕ} (hx : x < m c) {τ τ' : Fin r → ℤ} (h : IsDotStep c τ τ') :
    ∃ f : M.turnObj k (M.isTurnOn_runTurn ha ha n) hβ τ ⟶
        M.turnObj k (M.isTurnOn_runTurn ha ha n) hβ τ',
      M.IsParallelDot m a (M.turnMultiplicity m (M.runTurn i a a n) β) c x f := by
  have hα := M.isTurnOn_runTurn (a := a) (b := a) ha ha n
  have hcfg := M.isConfig_turns hα hβ
  refine M.exists_isParallelDot hcfg (fun d A B hd hA hB => ?_) h _ _
  have hw := (hcfg _ (M.exists_point_strand c).1).2.2 _ _ _ _ hd hA hB
  rw [Prod.mk.eta] at hw
  have eW := M.turnWords_mark (M.runTurn i a a n) β hα.reach_le hβ.reach_le c
  rw [M.pathPoint_zero] at eW
  simp only [hβ0, Nat.le_zero, one_ne_zero, and_false, if_false, List.nil_append,
    List.append_nil, show ¬ (0 = (M.path c).length) by
      have := M.one_lt_length_path c; omega] at eW
  rw [eW] at hw ⊢
  by_cases hci : i = c
  · subst hci
    have hμ : ∀ s σ, segmentAt T.layers s = some σ → IsGrown (cableBase m) i σ.strand.1
        (M.turnMultiplicity m (M.runTurn i a a n) β s) := fun s σ hσ => by
      simp only [turnMultiplicity, turnExtra, hβ0, List.take_zero, List.not_mem_nil, if_false,
        Nat.add_zero, segmentBase, hσ, Option.elim_some]
      split_ifs with hs
      · obtain ⟨σ', hσ', hc⟩ := (M.isCircuit i).1.2.2.1 s (List.mem_of_mem_take hs)
        obtain rfl : σ = σ' := Option.some_injective _ (hσ.symm.trans hσ')
        exact Or.inr ⟨hc, rfl⟩
      · exact Or.inl (Nat.add_zero _)
    have grown : ∀ {L : List ℕ} {N : ℕ},
        List.Forall₂ (fun z N => IsGrown (cableBase m) i z.1 N)
          (levelWord u T.layers (M.point i).1) L →
        L[(M.point i).2]? = some N → N = m i ∨ N = m i + 2 := by
      intro L N hL hN
      obtain ⟨z, hz, hg⟩ := exists_getElem?_of_forall₂ hL hN
      obtain rfl : z = (some i, d) := Option.some_injective _ (hz.symm.trans hd)
      rcases hg with e | ⟨-, e⟩
      exacts [Or.inl e, Or.inr e]
    have gA := grown (forall₂_below hμ (M.exists_point_strand i).1) hA
    have gB := grown (forall₂_above T.isPath hμ) hB
    refine ⟨?_, strandAfter_pointPiece ha hx gA gB hw ?_⟩
    · simp only [grownPlace]
      split_ifs <;> omega
    simp only [show (M.runTurn i a a n).comp = i from rfl,
      show (M.runTurn i a a n).capAt = a from rfl, show (M.runTurn i a a n).cupAt = a from rfl,
      true_and]
    by_cases hL : (M.runTurn i a a n).reach = (M.path i).length
    · have e := M.turnMultiplicity_full (α := M.runTurn i a a n) hL hβ0 (isTurnStep_addTwo m i)
      rw [e, (sideMultiplicities_base (m' := addTwo m i) _ (M.exists_point_strand i).1).1,
        belowMultiplicities_colours _ (M.exists_point_strand i).1, List.getElem?_map, hd] at hA
      simp only [Option.map_some, Option.some.injEq, cableBase] at hA
      have hA' : A = m i + 2 := by
        rw [← hA]
        exact (isTurnStep_addTwo m i).self
      simp [hL, hA', show 1 ≤ (M.path i).length from (M.one_lt_length_path i).le]
    · by_cases h1 : 1 ≤ (M.runTurn i a a n).reach <;> simp [hL, h1]
  · simp only [runTurn, hci, false_and, if_false, List.append_nil] at hw ⊢
    obtain ⟨-, e, -⟩ := hw
    have eAB : A = B := by cases d <;> simpa [wordAfter, eq_comm] using e
    subst eAB
    have hA' : A = m c := by
      have e : M.turnMultiplicity m (M.runTurn i a a n) β = fun s => segmentBase T.layers m s +
          if s ∈ (M.path i).take (min n (M.path i).length) then 2 else 0 := by
        funext s
        simp [turnMultiplicity, turnExtra, hβ0, runTurn]
        rfl
      obtain ⟨z, hz, hg⟩ := exists_getElem?_of_forall₂ (forall₂_below (i := i)
        (μ := M.turnMultiplicity m (M.runTurn i a a n) β) (base := cableBase m) (fun s σ hσ => by
          simp only [e, segmentBase, hσ, Option.elim_some]
          split_ifs with hs
          · obtain ⟨σ', hσ', hc⟩ := (M.isCircuit i).1.2.2.1 s (List.mem_of_mem_take hs)
            obtain rfl : σ = σ' := Option.some_injective _ (hσ.symm.trans hσ')
            exact Or.inr ⟨hc, rfl⟩
          · exact Or.inl (Nat.add_zero _)) (M.exists_point_strand c).1) hA
      obtain rfl : z = (some c, d) := Option.some_injective _ (hz.symm.trans hd)
      exact hg.resolve_right fun h => hci (Option.some_injective _ h.1).symm
    subst hA'
    refine ⟨?_, by cases d <;> simp [pointPiece, turnWord, strandAfter]⟩
    simp only [grownPlace]
    split_ifs <;> omega

section Runs

variable {ha : a ≤ m i} {hβ : M.IsTurnOn m β} (hβ0 : β.reach = 0)
  {F : M.TurnRun k m i (M.leftPairs i a a β) (M.isTurnOn_leftPairs ha ha hβ)} (hF : F.IsRun)
  {c : Fin r} {x : ℕ} (hx : x < m c) {τ τ' : Fin r → ℤ} (h : IsDotStep c τ τ')

include ha hβ in
/-- At every step one side of each mark is outside the window. -/
theorem exists_stepSide {n : ℕ} (hn : n < (M.path i).length) (c : Fin r) (x : ℕ) :
    ∃ above, IsOutside (M.stepLevel i n) (2 * (M.point c).1)
        (M.markPlace m a (M.turnMultiplicity m (M.runTurn i a a n) β) c x above) ∧
      M.markPlace m a (M.turnMultiplicity m (M.runTurn i a a (n + 1)) β) c x above =
        M.markPlace m a (M.turnMultiplicity m (M.runTurn i a a n) β) c x above := by
  obtain ⟨σ, hσ, -⟩ := M.exists_pathSegment i hn
  have e : M.runTurn i a a n = ⟨i, a, a, n⟩ := by simp [runTurn, hn.le]
  have e' : M.runTurn i a a (n + 1) = ⟨i, a, a, n + 1⟩ := by simp [runTurn]; omega
  rw [e, e', stepLevel, List.getD, List.getElem?_eq_getElem hn]
  exact M.exists_markSide (M.isWindowChange_left (α := ⟨i, a, a, n⟩) (q := 0) (q' := 0)
    ⟨ha, ha, hn.le⟩ hβ hn hσ fun _ _ _ => rfl) c x

variable {M}

include hF hβ0 hx h

/-- The dots of a parallel along the slides. -/
theorem TurnRun.IsRun.exists_slideDots :
    ∃ D : ∀ n, M.turnObj k (M.isTurnOn_leftPairs ha ha hβ (n + 1)).1
          (M.isTurnOn_leftPairs ha ha hβ (n + 1)).2 τ ⟶
        M.turnObj k (M.isTurnOn_leftPairs ha ha hβ (n + 1)).1
          (M.isTurnOn_leftPairs ha ha hβ (n + 1)).2 τ',
      (∀ n, M.IsParallelDot m a (M.turnMultiplicity m (M.leftPairs i a a β (n + 1)).1
          (M.leftPairs i a a β (n + 1)).2) c x (D n)) ∧
        ∀ n < (M.path i).length - 1, D n ≫ F.slide n τ' = F.slide n τ ≫ D (n + 1) := by
  choose D hD using fun n => M.exists_turnDot (k := k) ha hβ hβ0 (n + 1) hx h
  refine ⟨D, hD, fun n hn => ?_⟩
  obtain ⟨s, ho, e⟩ := M.exists_stepSide (ha := ha) (hβ := hβ) (n := n + 1) (by omega) c x
  exact hF.slide_dot n τ τ' _ _ (by omega) ho _ _ (hD n s) (e ▸ hD (n + 1) s)

/-- **The dot of a parallel passes the first half of a cup.** -/
theorem TurnRun.IsRun.comp_cupPart_dot
    {D₀ : M.turnObj k (M.isTurnOn_leftPairs ha ha hβ 0).1 (M.isTurnOn_leftPairs ha ha hβ 0).2
        (τ - Pi.single i 1) ⟶ M.turnObj k (M.isTurnOn_leftPairs ha ha hβ 0).1
        (M.isTurnOn_leftPairs ha ha hβ 0).2 (τ' - Pi.single i 1)}
    {D₁ : M.turnObj k (M.isTurnOn_leftPairs ha ha hβ ((M.path i).length - 1 + 1)).1
        (M.isTurnOn_leftPairs ha ha hβ ((M.path i).length - 1 + 1)).2 τ ⟶
      M.turnObj k (M.isTurnOn_leftPairs ha ha hβ ((M.path i).length - 1 + 1)).1
        (M.isTurnOn_leftPairs ha ha hβ ((M.path i).length - 1 + 1)).2 τ'}
    (h₀ : M.IsParallelDot m a
      (M.turnMultiplicity m (M.leftPairs i a a β 0).1 (M.leftPairs i a a β 0).2) c x D₀)
    (h₁ : M.IsParallelDot m a (M.turnMultiplicity m
      (M.leftPairs i a a β ((M.path i).length - 1 + 1)).1
      (M.leftPairs i a a β ((M.path i).length - 1 + 1)).2) c x D₁) :
    D₀ ≫ F.cupPart τ' = F.cupPart τ ≫ D₁ := by
  obtain ⟨D, hD, hS⟩ := hF.exists_slideDots (ha := ha) (hβ := hβ) hβ0 hx h
  rw [← IsParallelDot.unique M (hD _) h₁]
  obtain ⟨s, ho, e⟩ := M.exists_stepSide (ha := ha) (hβ := hβ) (n := 0)
    (Nat.zero_lt_of_lt (M.one_lt_length_path i)) c x
  exact TurnRun.comp_cupPart D hS
    (hF.birth_dot τ τ' _ _ ho _ _ (h₀ s) (e ▸ hD 0 s))

/-- **The dot of a parallel passes the last half of a cap.** -/
theorem TurnRun.IsRun.comp_capPart_dot
    {D₀ : M.turnObj k (M.isTurnOn_leftPairs ha ha hβ 0).1 (M.isTurnOn_leftPairs ha ha hβ 0).2
        (τ + Pi.single i 1) ⟶ M.turnObj k (M.isTurnOn_leftPairs ha ha hβ 0).1
        (M.isTurnOn_leftPairs ha ha hβ 0).2 (τ' + Pi.single i 1)}
    {D₁ : M.turnObj k (M.isTurnOn_leftPairs ha ha hβ ((M.path i).length - 1 + 1)).1
        (M.isTurnOn_leftPairs ha ha hβ ((M.path i).length - 1 + 1)).2 τ ⟶
      M.turnObj k (M.isTurnOn_leftPairs ha ha hβ ((M.path i).length - 1 + 1)).1
        (M.isTurnOn_leftPairs ha ha hβ ((M.path i).length - 1 + 1)).2 τ'}
    (h₀ : M.IsParallelDot m a
      (M.turnMultiplicity m (M.leftPairs i a a β 0).1 (M.leftPairs i a a β 0).2) c x D₀)
    (h₁ : M.IsParallelDot m a (M.turnMultiplicity m
      (M.leftPairs i a a β ((M.path i).length - 1 + 1)).1
      (M.leftPairs i a a β ((M.path i).length - 1 + 1)).2) c x D₁) :
    D₁ ≫ F.capPart hF τ' = F.capPart hF τ ≫ D₀ := by
  obtain ⟨D, hD, hS⟩ := hF.exists_slideDots (ha := ha) (hβ := hβ) hβ0 hx h
  rw [← IsParallelDot.unique M (hD _) h₁]
  obtain ⟨s, ho, e⟩ := M.exists_stepSide (ha := ha) (hβ := hβ) (n := 0)
    (Nat.zero_lt_of_lt (M.one_lt_length_path i)) c x
  exact TurnRun.comp_capPart hF D hS
    (hF.death_dot τ τ' _ _ ho _ _ (e ▸ hD 0 s) (h₀ s))

end Runs

section Mark

variable {α : Turn r} (hα : M.IsTurnOn m α) (hL : α.reach = (M.path α.comp).length)
  (hαa : α.cupAt = α.capAt) (hβ : M.IsTurnOn m β) (hβ0 : β.reach = 0)
  (hs : IsTurnStep α.comp m m') {τ τ' : Fin r → ℤ}

include hL hβ0 hs in
/-- The place below the mark of a parallel of a cable is its marked strand. -/
theorem markPlace_full (c : Fin r) (x : ℕ) :
    M.markPlace m α.capAt (M.turnMultiplicity m α β) c x false =
      Sum.inl (M.markedStrand m' c (pastTurn α.comp c α.capAt x)) := by
  rw [M.markPlace_markedStrand (M.turnMultiplicity_full hL hβ0 hs)]
  congr 2
  simp only [grownPlace, pastTurn]
  by_cases hc : c = α.comp
  · subst hc
    simp [hs.self]
  · simp [hc, hs.other c hc]

include hL hαa hβ0 hs

omit hs in
theorem turnWords_full (hα : M.IsTurnOn m α) (hβ : M.IsTurnOn m β) :
    M.turnWords α β (M.point α.comp) = [cap α.capAt, cup α.capAt] := by
  rw [← M.pathPoint_zero, M.turnWords_mark α β hα.reach_le hβ.reach_le α.comp]
  simp [hL, hβ0, hαa, show 1 ≤ (M.path α.comp).length from (M.one_lt_length_path _).le,
    show ¬ 0 = (M.path α.comp).length by have := M.one_lt_length_path α.comp; omega]

/-- **The two new parallels carry one dot** at the end of a run. -/
theorem exists_turnbackDot (h : IsDotStep α.comp τ τ') :
    ∃ f : M.turnObj k hα hβ τ ⟶ M.turnObj k hα hβ τ',
      IsPointDot (2 * (M.point α.comp).1) (.inl (M.markedStrand m' α.comp α.capAt)) f ∧
      IsPointDot (2 * (M.point α.comp).1) (.inl (M.markedStrand m' α.comp (α.capAt + 1))) f := by
  have hcfg := M.isConfig_turns hα hβ
  obtain ⟨hj, d, hd⟩ := M.exists_point_strand α.comp
  have ea : belowMultiplicities u T.layers (cableBase m) (M.turnMultiplicity m α β)
      (M.point α.comp).1 =
        (levelWord u T.layers (M.point α.comp).1).map fun y => cableBase m' y.1 := by
    rw [M.turnMultiplicity_full hL hβ0 hs, (sideMultiplicities_base (m' := m') _ hj).1,
      belowMultiplicities_colours _ hj]
  obtain ⟨y, A, B, hy, hA, hB, epc, hw⟩ := (hcfg _ hj).getElem (List.getElem?_eq_some_iff.1 hd).1
  obtain rfl : y = (some α.comp, d) := Option.some_injective _ (hy.symm.trans hd)
  rw [Prod.mk.eta, M.turnWords_full hL hαa hβ0 hα hβ] at epc hw
  rw [ea, List.getElem?_map, hd] at hA
  obtain rfl : m' α.comp = A := Option.some_injective _ hA
  have ha := hα.capAt_le
  have hn := hs.self
  have hB' : B = m' α.comp := by
    obtain ⟨f, e, -⟩ := hw
    cases d <;> simp [Fits, wordAfter, PlanarPiece.after, place, ins] at f e <;> omega
  subst hB'
  have hside : IsSide (configPieces u T.layers (cableBase m) (M.turnMultiplicity m α β)
      (M.turnWords α β) (M.point α.comp).1) := hcfg.isState.fits _ hj
  have hp : pointPiece d (m' α.comp) (m' α.comp) [cap α.capAt, cup α.capAt] =
      (m' α.comp, .cap (if d then α.capAt else m' α.comp - 2 - α.capAt) ::
        [cup (if d then α.capAt else m' α.comp - 2 - α.capAt)]) := by
    cases d <;> simp [pointPiece, turnWord_capCup]
  rw [hp] at epc
  obtain ⟨hx, hy, hd'⟩ := dotSlides_cap_sideWord (k := k) hside (hcfg.isState.planar _ hj)
    (pre := []) (x := if d then α.capAt else m' α.comp - 2 - α.capAt)
    (y := (if d then α.capAt else m' α.comp - 2 - α.capAt) + 1) epc
    (by split_ifs <;> omega) (by split_ifs <;> omega) rfl rfl
  have hS := M.towerAfter_turnTower hα hβ τ
  suffices key : ∀ hS', ∃ f : M.turnObj k hα hβ τ ⟶ towerArrow k u.length
      (stateTower T.layers (cableBase m) (M.turnMultiplicity m α β)
        (configPieces u T.layers (cableBase m) (M.turnMultiplicity m α β) (M.turnWords α β))
        (bumpShift (M.levelShift fun j => -τ j) (M.point α.comp).1)) hS',
      IsPointDot (2 * (M.point α.comp).1) (.inl (M.markedStrand m' α.comp α.capAt)) f ∧
      IsPointDot (2 * (M.point α.comp).1) (.inl (M.markedStrand m' α.comp (α.capAt + 1))) f by
    rw [← M.levelShift_bump h] at key
    exact key _
  intro hS'
  have hsl : SlidesPlaces (wordComplex k
      (sideBottoms (configPieces u T.layers (cableBase m) (M.turnMultiplicity m α β)
        (M.turnWords α β) (M.point α.comp).1)).sum
      (sideWord (configPieces u T.layers (cableBase m) (M.turnMultiplicity m α β)
        (M.turnWords α β) (M.point α.comp).1))) _ _ 0 :=
    ⟨.inl ⟨_, hx⟩, .inl ⟨_, hy⟩, rfl, rfl, by rw [pow_zero]; exact hd'⟩
  obtain ⟨y₁, y₂, hy₁, hy₂, -⟩ := hsl.exists_stageDot (h := 0) (q := 0)
    (hw := (fits_sideWord hside).2)
  obtain ⟨f, hf⟩ := exists_isLevelDot (k := k) (hS := hS) (hS' := hS') hcfg.isState rfl hj y₁
  obtain ⟨f', hf'⟩ := exists_isLevelDot (k := k) (hS := hS) (hS' := hS') hcfg.isState rfl hj y₂
  rw [hy₁] at hf
  rw [hy₂] at hf'
  obtain rfl : f = f' := by simpa using hf.eq_smul_junction hsl hf'
  have p₁ := hf.isPointDot
  have p₂ := hf'.isPointDot
  refine ⟨f, ?_⟩
  have eb : sideBottoms (configPieces u T.layers (cableBase m) (M.turnMultiplicity m α β)
      (M.turnWords α β) (M.point α.comp).1) = _ := ((hcfg _ hj).spec.2.1).trans ea
  simp only [eb, ← List.map_take] at p₁ p₂
  simp only [markedStrand, hd, Option.elim_some, List.map_take] at p₁ p₂ ⊢
  cases d <;> simp only [Bool.false_eq_true, if_false, if_true] at p₁ p₂ ⊢
  · rw [show m' α.comp - 1 - α.capAt = m' α.comp - 2 - α.capAt + 1 by omega,
      show m' α.comp - 1 - (α.capAt + 1) = m' α.comp - 2 - α.capAt by omega]
    exact ⟨p₂, p₁⟩
  · exact ⟨p₁, p₂⟩

include hα hβ

omit hα hαa hβ hs in
/-- The words of a turn all the way round alone: a cap and a cup at the mark, none elsewhere. -/
theorem turnWords_full_off {Q : ℕ × ℕ} (hQ : Q ≠ M.point α.comp) : M.turnWords α β Q = [] := by
  rw [← M.pathPoint_zero] at hQ
  simp [turnWords, turnCap, turnCup, hL, hβ0, pathPoint_length, hQ]

omit hα hαa hβ in
/-- The cable of colours with two parallels more, as a configuration on the old base. -/
theorem colourTower_eq_full (τ : Fin r → ℤ) :
    M.colourTower τ m' = stateTower T.layers (cableBase m) (M.turnMultiplicity m α β)
      (configPieces u T.layers (cableBase m) (M.turnMultiplicity m α β) fun _ => [])
      (M.levelShift fun c => -τ c) ∧
    IsConfig u T.layers (cableBase m) (M.turnMultiplicity m α β) (fun _ => []) := by
  let α₀ : Turn r := ⟨α.comp, 0, 0, 0⟩
  have h₀ : M.IsTurnOn m' α₀ := ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  have eν : M.turnMultiplicity m' α₀ α₀ = M.turnMultiplicity m α β := by
    rw [M.turnMultiplicity_full hL hβ0 hs]
    funext s
    simp [turnMultiplicity, turnExtra, α₀]
  have eW : M.turnWords α₀ α₀ = fun _ => [] := by
    funext Q
    simp [turnWords, turnCap, turnCup, α₀]
  have hc := M.isConfig_turns h₀ h₀
  rw [eν, eW] at hc
  refine ⟨?_, isConfig_base hc⟩
  rw [← M.turnTower_colour (α := α₀) (β := α₀) rfl rfl, turnTower, eν, eW]
  refine stateTower_configPieces_congr T.isPath rfl fun c => ?_
  rw [hs.eq_addTwo]
  exact (odd_cableBase_update α.comp c).symm

end Mark

end TangleMarking

end FoamCat

end
