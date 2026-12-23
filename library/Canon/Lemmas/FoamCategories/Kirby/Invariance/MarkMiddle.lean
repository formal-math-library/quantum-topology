/-
Slides of one turn seen from two marks.
-/
import Canon.Lemmas.FoamCategories.Kirby.Invariance.MarkStates
import Canon.Lemmas.FoamCategories.Kirby.Windows.DisjointSlides
import Canon.Lemmas.FoamCategories.Kirby.Windows.SoloMovie
import Canon.Lemmas.FoamCategories.Kirby.Windows.TurnSquares

/-!
# The middle of two turns at two marks

Away from its ends a turn slides in the same segment seen from either mark, and these slides
commute up to units with the changes of states of `MarkStates`: the two segments are different
ones, and where the slide reaches the old mark it puts the one cap between them.

## Main results

* `FoamCat.TangleMarking.IsMarkTurn.eqUpToUnit_middle`: the square of one slide.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

open PlanarPiece

namespace TangleMarking

variable {k : Type} [Field k] {r : ℕ} {u v : List Bool} {T : FramedTangle r u v}
  {M M' : TangleMarking T} {c : Fin r} {m : Fin r → ℕ} {a : ℕ}

/-- **A slide and the change of states commute** up to a unit. -/
theorem IsMarkTurn.eqUpToUnit_middle (h : IsMarkTurn M M' c) (ha : a ≤ m c)
    (S : M.SoloMoves k m c a ha) (S' : M'.SoloMoves k m c a ha) {p : ℕ}
    (hp : p + 2 < (M.path c).length) (τ : Fin r → ℤ)
    {V : M'.turnObj k (M'.isTurnOn_soloPairs ha ha (p + 1)).1
        (M'.isTurnOn_soloPairs ha ha (p + 1)).2 τ ⟶
      M.turnObj k (M.isTurnOn_soloPairs ha ha (p + 1 + 1)).1
        (M.isTurnOn_soloPairs ha ha (p + 1 + 1)).2 τ}
    {V' : M'.turnObj k (M'.isTurnOn_soloPairs ha ha (p + 2)).1
        (M'.isTurnOn_soloPairs ha ha (p + 2)).2 τ ⟶
      M.turnObj k (M.isTurnOn_soloPairs ha ha (p + 2 + 1)).1
        (M.isTurnOn_soloPairs ha ha (p + 2 + 1)).2 τ}
    (hV : IsStageMove (2 * M.stepLevel c 0) _ _ (M'.towerAfter_turnTower
        (M'.isTurnOn_soloPairs ha ha (p + 1)).1 (M'.isTurnOn_soloPairs ha ha (p + 1)).2 τ)
      (M.towerAfter_turnTower (M.isTurnOn_soloPairs ha ha (p + 1 + 1)).1
        (M.isTurnOn_soloPairs ha ha (p + 1 + 1)).2 τ) V)
    (hV' : IsStageMove (2 * M.stepLevel c 0) _ _ (M'.towerAfter_turnTower
        (M'.isTurnOn_soloPairs ha ha (p + 2)).1 (M'.isTurnOn_soloPairs ha ha (p + 2)).2 τ)
      (M.towerAfter_turnTower (M.isTurnOn_soloPairs ha ha (p + 2 + 1)).1
        (M.isTurnOn_soloPairs ha ha (p + 2 + 1)).2 τ) V') :
    EqUpToUnit k (V ≫ S.run.slide (p + 1) τ) (S'.run.slide p τ ≫ V') := by
  have hL' := h.length_path
  have hq : p + 1 < (M'.path c).length := by omega
  obtain ⟨σ', hch', -⟩ := M'.isTurnStepData_left (β := absentTurn c m) ha ha
    (M'.isTurnOn_absentTurn c m) (fun _ => ⟨ha, ha⟩) hq fun e => absurd e p.succ_ne_zero
  obtain ⟨σ, hch, -⟩ := M.isTurnStepData_left (β := absentTurn c m) ha ha
    (M.isTurnOn_absentTurn c m) (fun _ => ⟨ha, ha⟩) hp fun e => absurd e (p + 1).succ_ne_zero
  have hc := hch (M.levelShift fun i => -τ i) (M.levelShift fun i => -τ i) fun _ _ _ => rfl
  have hc' := hch' (M'.levelShift fun i => -τ i) (M'.levelShift fun i => -τ i) fun _ _ _ => rfl
  have es : (M'.path c)[p + 1] = (M.path c)[p + 2] := by
    have := h.getD_path (show p + 1 < (M.path c).length by omega)
    simpa [List.getD, List.getElem?_eq_getElem hq, List.getElem?_eq_getElem hp,
      Nat.mod_eq_of_lt hp] using this
  obtain ⟨jt, hjt⟩ : ∃ jt, (M.path c)[p + 2] = jt := ⟨_, rfl⟩
  rw [hjt] at hc
  rw [es, hjt] at hc'
  obtain rfl : σ = σ' := Option.some_injective _ (hc.segment.symm.trans hc'.segment)
  obtain ⟨t₀, σ₀, -, e₀, ht₀, hh₀, -, R, hR, -⟩ :=
    h.exists_windowChange (m := m) ha (n := p + 1) (by omega) (by omega) fun i => -τ i
  obtain ⟨t₁, σ₁, -, e₁, -, -, -, R', hR', -⟩ :=
    h.exists_windowChange (m := m) ha (n := p + 2) (by omega) (by omega) fun i => -τ i
  obtain rfl : t₁ = t₀ := (Prod.ext_iff.1 (e₁.symm.trans e₀)).2
  obtain rfl : σ₁ = σ₀ := Option.some_injective _ (R'.segment.symm.trans R.segment)
  obtain ⟨σ₂, hσ₂, -, ht, hh⟩ := M.exists_pathSegment c hp
  rw [hjt] at hσ₂
  obtain rfl : σ = σ₂ := Option.some_injective _ (hc.segment.symm.trans hσ₂)
  rw [← M.pathPoint_zero] at ht₀
  rw [h.point_eq] at hh₀
  have h0 : (M.path c)[0] = (M.stepLevel c 0, t₁) := by
    rw [← e₀]
    simp [List.getD, List.getElem?_eq_getElem (show 0 < (M.path c).length by omega)]
  have inj : ∀ {x y : ℕ}, x < (M.path c).length → y < (M.path c).length →
      M.pathPoint c x = M.pathPoint c y → x = y :=
    fun hx hy e => (M.pathPoint_inj c hx hy e).2
  have wA := fun (n : ℕ) (hn : n + 1 ≤ (M.path c).length) Q =>
    M.turnWords_solo (m := m) (a := a) (i := c) (Nat.le_add_left 1 n) hn Q
  have wB := fun (n : ℕ) (hn : n + 1 ≤ (M'.path c).length) Q =>
    M'.turnWords_solo (m := m) (a := a) (i := c) (Nat.le_add_left 1 n) hn Q
  simp only [h.pathPoint_eq] at wB
  have d₁ : M.pathPoint c (p + 2) ≠ M.pathPoint c 0 := fun e => by
    have := inj hp (by omega) e; omega
  have d₂ : M.pathPoint c (p + 2) ≠ M.pathPoint c 1 := fun e => by
    have := inj hp (by omega) e; omega
  have d₃ : M.pathPoint c 0 ≠ M.pathPoint c 1 := fun e => by
    have := inj (by omega) (by omega) e; omega
  have d₄ : M.pathPoint c (p + 3) ≠ M.pathPoint c (p + 2) := fun e => by
    rcases Nat.lt_or_ge (p + 3) (M.path c).length with hlt | hge
    · have := inj hlt hp e; omega
    · rw [show p + 3 = (M.path c).length by omega, M.pathPoint_length c] at e
      exact d₁ e.symm
  have d₅ : M.pathPoint c (p + 3) ≠ M.pathPoint c 1 := fun e => by
    rcases Nat.lt_or_ge (p + 3) (M.path c).length with hlt | hge
    · have := inj hlt (by omega) e; omega
    · rw [show p + 3 = (M.path c).length by omega, M.pathPoint_length c] at e
      exact d₃ e
  have A₁ := wA (p + 1) (by omega)
  have A₂ := wA (p + 2) (by omega)
  have B₁ := wB p (by omega)
  have B₂ := wB (p + 1) (by omega)
  simp only [show p + 1 + 1 = p + 2 from rfl, show p + 2 + 1 = p + 3 from rfl, Nat.zero_add]
    at A₁ A₂ B₁ B₂
  let P : Bool → Bool → Turn r × Turn r := fun x y =>
    cond y (cond x (M.soloPairs m c a a (p + 3)) (M.soloPairs m c a a (p + 2)))
      (cond x (M'.soloPairs m c a a (p + 2)) (M'.soloPairs m c a a (p + 1)))
  have free : ∀ x y J l, T.layers[J]? = some l → J = jt.1 ∨ J = M.stepLevel c 0 →
      ∀ q ∈ layerThrough l
        (configPieces u T.layers (cableBase m)
          (cond y (M.turnMultiplicity m (P x y).1 (P x y).2)
            (M'.turnMultiplicity m (P x y).1 (P x y).2))
          (cond y (M.turnWords (P x y).1 (P x y).2) (M'.turnWords (P x y).1 (P x y).2)) J)
        (configPieces u T.layers (cableBase m)
          (cond y (M.turnMultiplicity m (P x y).1 (P x y).2)
            (M'.turnMultiplicity m (P x y).1 (P x y).2))
          (cond y (M.turnWords (P x y).1 (P x y).2) (M'.turnWords (P x y).1 (P x y).2)) (J + 1)),
        IsCapsCups q.1 q.2 := by
    intro x y J l hl hJ
    cases y
    · refine M'.isCapsCups_layerThrough ?_ ?_ hl fun t ht h1 s hs e => ?_
      all_goals cases x
      any_goals exact (M'.isTurnOn_soloPairs ha ha _).1
      any_goals exact (M'.isTurnOn_soloPairs ha ha _).2
      all_goals rcases ht with rfl | rfl <;> simp [P, leftPairs, runTurn] at h1 hs
      all_goals try omega
      obtain ⟨hs₀, es₀⟩ := List.getElem?_eq_some_iff.1 hs
      obtain rfl : p = 0 := by omega
      rcases hJ with rfl | rfl
      · exact M'.layer_ne_first hq (by rw [es, hjt, es₀]; exact e.symm)
      · have ep : (M'.path c)[0] = (M.path c)[1] := by
          have := h.getD_path (show 0 < (M.path c).length by omega)
          simpa [List.getD, List.getElem?_eq_getElem hs₀,
            List.getElem?_eq_getElem (show 1 < (M.path c).length by omega),
            Nat.mod_eq_of_lt (show 1 < (M.path c).length by omega)] using this
        exact M.layer_ne_first (show 1 < (M.path c).length by omega)
          (by rw [← ep, es₀, h0]; exact e)
    · refine M.isCapsCups_layerThrough ?_ ?_ hl fun t ht h1 s hs e => ?_
      all_goals cases x
      any_goals exact (M.isTurnOn_soloPairs ha ha _).1
      any_goals exact (M.isTurnOn_soloPairs ha ha _).2
      all_goals rcases ht with rfl | rfl <;> simp [P, leftPairs, runTurn] at h1 hs
      all_goals omega
  refine IsWindowChange.eqUpToUnit_slides (t := jt.2) (t' := t₁)
    (ν := fun x y => cond y (M.turnMultiplicity m (P x y).1 (P x y).2)
      (M'.turnMultiplicity m (P x y).1 (P x y).2))
    (W := fun x y => cond y (M.turnWords (P x y).1 (P x y).2) (M'.turnWords (P x y).1 (P x y).2))
    (q := fun _ y => cond y (M.levelShift fun i => -τ i) (M'.levelShift fun i => -τ i))
    (hS := fun x y => by
      cases x <;> cases y
      exacts [M'.towerAfter_turnTower (M'.isTurnOn_soloPairs ha ha _).1
          (M'.isTurnOn_soloPairs ha ha _).2 τ,
        M.towerAfter_turnTower (M.isTurnOn_soloPairs ha ha _).1
          (M.isTurnOn_soloPairs ha ha _).2 τ,
        M'.towerAfter_turnTower (M'.isTurnOn_soloPairs ha ha _).1
          (M'.isTurnOn_soloPairs ha ha _).2 τ,
        M.towerAfter_turnTower (M.isTurnOn_soloPairs ha ha _).1
          (M.isTurnOn_soloPairs ha ha _).2 τ])
    T.isPath rfl (fun y => by cases y; exacts [hc', hc]) (fun x => by cases x; exacts [R, R'])
    ?_ ?_ (cu := [cap a]) ?_ (fun y => by cases y <;> rfl)
    (fun _ => (h.levelShift_window _).2.symm) (fun y => WordMove.of_eq ?_)
    (fun x => WordMove.of_eq ?_) free ?_ ?_ ?_ ?_ |>.symm
  · intro e
    have := (M.path_getElem_inj (hp := hp) (hq := (show 0 < (M.path c).length by omega))
      (hjt.trans (e.trans h0.symm))).2
    omega
  · rw [ht, hh₀]
    exact d₂
  · intro e
    rw [hh, ht₀] at e
    have hlast : p + 3 = (M.path c).length := by
      rcases Nat.lt_or_ge (p + 3) (M.path c).length with hlt | hge
      · have := inj hlt (by omega) e; omega
      · omega
    have hin : jt ∈ (M'.path c).take (p + 2) := List.mem_take_iff_getElem.2
      ⟨p + 1, by omega, by rw [es, hjt]⟩
    have hout : jt ∉ (M'.path c).take (p + 1) := fun hmem => by
      obtain ⟨x, hx, ex⟩ := List.mem_take_iff_getElem.1 hmem
      have := ((M'.isCircuit c).1.2.1.getElem_inj_iff (hi := by omega) (hj := hq)).1
        (ex.trans (hjt.symm.trans es.symm))
      omega
    have hb : segmentBase T.layers m jt = m c := by
      obtain ⟨σ₃, hσ₃, hi₃, -⟩ := M.exists_pathSegment c hp
      rw [hjt] at hσ₃
      simp [segmentBase, hσ₃, hi₃, cableBase]
    simp only [P, Bool.cond_true, Bool.cond_false, ht, hh,
      M'.turnMultiplicity_solo (m := m) (a := a) (show p + 1 ≤ (M'.path c).length by omega),
      M'.turnMultiplicity_solo (m := m) (a := a) (show p + 2 ≤ (M'.path c).length by omega),
      show (jt.1, jt.2) = jt from rfl, if_pos hin, if_neg hout, hb, Nat.add_zero]
    refine ⟨by simp [Fits, PlanarPiece.place, PlanarPiece.ins]; omega,
      by simp [wordAfter, PlanarPiece.after],
      by simp [wordCrossings, PlanarPiece.crossings], fun y => ?_, ?_⟩
    · refine WordMove.of_eq ?_
      rw [show p + 2 + 1 = p + 3 from rfl] at e
      cases y <;> simp [A₁, A₂, B₁, B₂, e, d₁.symm, d₃]
    · refine WordMove.of_eq ?_
      simp [B₁, B₂, d₂, d₄.symm]
  · rw [ht, hh, show p + 2 + 1 = p + 3 from rfl]
    cases y <;> simp [P, A₁, A₂, B₁, B₂, d₁, d₂, d₄, d₄.symm, d₅]
  · cases x
    exacts [hR.symm, hR'.symm]
  · have := S'.isRun.slide_move p τ hq
    rw [M'.stepLevel_eq hq, es, hjt] at this
    exact this
  · exact hV'
  · exact hV
  · have := S.isRun.slide_move (p + 1) τ hp
    rw [M.stepLevel_eq hp, hjt] at this
    exact this

end TangleMarking

end FoamCat

end
