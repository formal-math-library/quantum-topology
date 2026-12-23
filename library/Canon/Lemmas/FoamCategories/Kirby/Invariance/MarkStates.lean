/-
The states of one turn seen from two marks.
-/
import Canon.Lemmas.FoamCategories.Kirby.Invariance.MarkShift
import Canon.Lemmas.FoamCategories.Kirby.Windows.SplitMoves

/-!
# States of a turn at two marks

A turn with `n` segments from the new mark and one with `n + 1` from the old mark differ only at
the segment of the step, with the same word along it, so they are isomorphic in its window.

## Main results

* `FoamCat.TangleMarking.turnWords_solo`, `FoamCat.TangleMarking.turnMultiplicity_solo`: the words
  and multiplicities of a turn alone.
* `FoamCat.TangleMarking.IsMarkTurn.exists_windowChange`: the change of states.
* `FoamCat.TangleMarking.IsMarkTurn.exists_stateIso`: the isomorphism, unique up to a unit.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

open PlanarPiece

namespace TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} {m : Fin r → ℕ} {a : ℕ}

/-- The words of a turn alone. -/
theorem turnWords_solo (M : TangleMarking T) {i : Fin r} {n : ℕ} (hn : 1 ≤ n)
    (hn' : n ≤ (M.path i).length) (Q : ℕ × ℕ) :
    M.turnWords (M.soloPairs m i a a n).1 (M.soloPairs m i a a n).2 Q =
      (if Q = M.pathPoint i n then [cap a] else []) ++
        if Q = M.pathPoint i 0 then [cup a] else [] := by
  simp [turnWords, turnCap, turnCup, leftPairs, runTurn, min_eq_left hn', hn]

/-- The multiplicities of a turn alone. -/
theorem turnMultiplicity_solo (M : TangleMarking T) {i : Fin r} {n : ℕ}
    (hn' : n ≤ (M.path i).length) (s : ℕ × ℕ) :
    M.turnMultiplicity m (M.soloPairs m i a a n).1 (M.soloPairs m i a a n).2 s =
      segmentBase T.layers m s + if s ∈ (M.path i).take n then 2 else 0 := by
  simp [turnMultiplicity, turnExtra, leftPairs, runTurn, min_eq_left hn']

namespace IsMarkTurn

variable {M M' : TangleMarking T} {c : Fin r} (h : IsMarkTurn M M' c) (ha : a ≤ m c) {n : ℕ}
  (hn : 1 ≤ n) (hn' : n < (M.path c).length)

include h

/-- The segments of a turn from the new mark are those from the old one but the first. -/
theorem mem_take_iff (hn' : n < (M.path c).length) {s : ℕ × ℕ}
    (hs : s ≠ (M.path c).getD 0 (0, 0)) :
    s ∈ (M'.path c).take n ↔ s ∈ (M.path c).take (n + 1) := by
  rw [h.path_eq]
  rcases hl : M.path c with _ | ⟨s₀, R⟩
  · simp [hl] at hn'
  rw [hl] at hs hn'
  simp only [List.tail_cons, List.take_succ_cons, List.take_zero, List.mem_cons]
  rw [List.take_append_of_le_length (by simp at hn'; omega)]
  exact (or_iff_right (by simpa using hs)).symm

include ha hn hn'

/-- **The two states differ at the segment of the step** alone, with one word along it, and have
no circle at its layer. -/
theorem exists_windowChange (f : Fin r → ℤ) :
    ∃ (s : ℕ) (σ : Segment r) (l : TangleLayer r),
      (M.path c).getD 0 (0, 0) = (M.stepLevel c 0, s) ∧ σ.tail = M.point c ∧
      σ.head = M'.point c ∧ T.layers[M.stepLevel c 0]? = some l ∧
      IsWindowChange u T.layers (cableBase m) (M.stepLevel c 0, s) σ
        (M'.turnMultiplicity m (M'.soloPairs m c a a n).1 (M'.soloPairs m c a a n).2)
        (M.turnMultiplicity m (M.soloPairs m c a a (n + 1)).1 (M.soloPairs m c a a (n + 1)).2)
        (M'.turnWords (M'.soloPairs m c a a n).1 (M'.soloPairs m c a a n).2)
        (M.turnWords (M.soloPairs m c a a (n + 1)).1 (M.soloPairs m c a a (n + 1)).2)
        (M'.levelShift f) (M.levelShift f) ∧
      M'.turnWords (M'.soloPairs m c a a n).1 (M'.soloPairs m c a a n).2 σ.tail ++
          M'.turnWords (M'.soloPairs m c a a n).1 (M'.soloPairs m c a a n).2 σ.head =
        M.turnWords (M.soloPairs m c a a (n + 1)).1 (M.soloPairs m c a a (n + 1)).2 σ.tail ++
          M.turnWords (M.soloPairs m c a a (n + 1)).1 (M.soloPairs m c a a (n + 1)).2 σ.head ∧
      ∀ p ∈ layerThrough l
        (configPieces u T.layers (cableBase m)
          (M'.turnMultiplicity m (M'.soloPairs m c a a n).1 (M'.soloPairs m c a a n).2)
          (M'.turnWords (M'.soloPairs m c a a n).1 (M'.soloPairs m c a a n).2) (M.stepLevel c 0))
        (configPieces u T.layers (cableBase m)
          (M'.turnMultiplicity m (M'.soloPairs m c a a n).1 (M'.soloPairs m c a a n).2)
          (M'.turnWords (M'.soloPairs m c a a n).1 (M'.soloPairs m c a a n).2)
          (M.stepLevel c 0 + 1)), IsCapsCups p.1 p.2 := by
  obtain ⟨s, σ, l, hl, hσ, hhead₀, -, ht, hh, -, -⟩ := h.exists_segment
  have hL := M.one_lt_length_path c
  have hL' := h.length_path
  have hB := M'.isTurnOn_soloPairs (m := m) ha ha n
  have hA := M.isTurnOn_soloPairs (m := m) ha ha (n + 1)
  have hseg : segmentAt T.layers (M.stepLevel c 0, s) = some σ := segmentAt_eq_some.2 ⟨l, hl, hσ⟩
  have p₀ : σ.tail = M.pathPoint c 0 := by rw [ht, M.pathPoint_zero]
  have p₁ : σ.head = M.pathPoint c 1 := by rw [hh, h.point_eq]
  have wB := fun Q => M'.turnWords_solo (m := m) (a := a) hn (hL' ▸ hn'.le) Q
  have wA := fun Q => M.turnWords_solo (m := m) (a := a) (i := c) n.succ_pos hn' Q
  simp only [h.pathPoint_eq] at wB
  refine ⟨s, σ, l, hhead₀, ht, hh, hl, ⟨M'.isConfig_turns hB.1 hB.2, M.isConfig_turns hA.1 hA.2,
    hseg, fun P hP hP' => ?_, fun s' hs' => ?_, fun J hJ hJ' =>
      ((h.levelShift_window f).1 J hJ hJ').symm⟩, ?_, ?_⟩
  · rw [p₀] at hP
    rw [p₁] at hP'
    simp [wB, wA, hP, hP']
  · rw [M'.turnMultiplicity_solo (hL' ▸ hn'.le), M.turnMultiplicity_solo hn']
    simp only [h.mem_take_iff hn' (hhead₀ ▸ hs' : s' ≠ (M.path c).getD 0 (0, 0))]
  · have n₁ : M.pathPoint c (n + 1) ≠ M.pathPoint c 1 := fun e => by
      rcases Nat.lt_or_ge (n + 1) (M.path c).length with hlt | hge
      · have := (M.pathPoint_inj c hlt (by omega) e).2
        omega
      · rw [show n + 1 = (M.path c).length by omega, pathPoint_length] at e
        have := (M.pathPoint_inj c (by omega) (by omega) e).2
        omega
    have n₀ : M.pathPoint c 0 ≠ M.pathPoint c 1 := fun e => by
      have := (M.pathPoint_inj c (by omega) (by omega) e).2
      omega
    simp only [wB, wA, p₀, p₁]
    simp [n₀, n₀.symm, n₁.symm]
  · refine M'.isCapsCups_layerThrough hB.1 hB.2 hl fun t htt h1 s₁ hs₁ e => ?_
    rcases htt with rfl | rfl
    swap
    · simp [leftPairs] at h1
    obtain ⟨h₀', es₁⟩ := List.getElem?_eq_some_iff.1 hs₁
    simp only [leftPairs, runTurn] at h₀' es₁
    obtain ⟨σ₁, hσ₁, -, ht₁, -⟩ := M'.exists_pathSegment c h₀'
    obtain ⟨σ₀, hσ₀, -, -, hh₀⟩ := M.exists_pathSegment c (show 0 < (M.path c).length by omega)
    rw [h.pathPoint_eq] at ht₁
    have e₀ : (M.path c)[0] = (M.stepLevel c 0, s) := by
      rw [← hhead₀]
      simp [List.getD, List.getElem?_eq_getElem (show 0 < (M.path c).length by omega)]
    have e₁ : (M'.path c)[0] = (M.path c)[1] := by
      have := h.getD_path (show 0 < (M.path c).length by omega)
      simpa [List.getD, List.getElem?_eq_getElem h₀', Nat.mod_eq_of_lt hL,
        List.getElem?_eq_getElem hL] using this
    obtain ⟨-, -, -, -, ⟨-, d, -⟩ | ⟨-, d, -⟩⟩ := exists_slots_of_sharedEnd (P := σ₁.tail)
      (fun e' => by
        have := ((M.isCircuit c).1.2.1.getElem_inj_iff).1 (e'.trans e₁)
        omega) hσ₀ hσ₁ (Or.inr (hh₀.trans ht₁.symm)) (Or.inl rfl) <;>
      · rw [e₀, es₁] at d
        simp only at d
        omega

/-- **The two states are isomorphic** in the window of the step, uniquely up to a unit. -/
theorem exists_stateIso {k : Type} [Field k] (τ : Fin r → ℤ) :
    ∃ V : M'.turnObj k (M'.isTurnOn_soloPairs ha ha n).1 (M'.isTurnOn_soloPairs ha ha n).2 τ ⟶
        M.turnObj k (M.isTurnOn_soloPairs ha ha (n + 1)).1 (M.isTurnOn_soloPairs ha ha (n + 1)).2 τ,
      IsWindowIso (2 * M.stepLevel c 0) 3 3 V ∧ IsStageMove (2 * M.stepLevel c 0) _ _ _ _ V ∧
      ∀ V', IsStageMove (2 * M.stepLevel c 0) _ _ (M'.towerAfter_turnTower
          (M'.isTurnOn_soloPairs ha ha n).1 (M'.isTurnOn_soloPairs ha ha n).2 τ)
          (M.towerAfter_turnTower (M.isTurnOn_soloPairs ha ha (n + 1)).1
            (M.isTurnOn_soloPairs ha ha (n + 1)).2 τ) V' →
        EqUpToUnit k V V' := by
  obtain ⟨s, σ, l, -, -, -, hl, hw, hword, hfree⟩ := h.exists_windowChange ha hn hn' fun i => -τ i
  have hq := (h.levelShift_window fun i => -τ i).2.symm
  have hq' : M'.levelShift (fun i => -τ i) (M.stepLevel c 0) +
      M'.levelShift (fun i => -τ i) (M.stepLevel c 0 + 1) =
      M.levelShift (fun i => -τ i) (M.stepLevel c 0) +
        M.levelShift (fun i => -τ i) (M.stepLevel c 0 + 1) + ((0 : ℕ) : ℤ) := by
    rw [hq, Nat.cast_zero, add_zero]
  obtain ⟨-, -, -, -, -, -, hb, hb'⟩ := hw.exists_window rfl hl
  obtain ⟨i⟩ := nonempty_iso_slideBlock T.isPath hw hl (k := k) rfl hb hb' (.of_eq hword) hq
  let I : towerArrow k _ _ hb ≅ towerArrow k _ _ hb' := tangleKomIso i
  obtain ⟨V, hV⟩ := hw.exists_lift_block hl rfl rfl rfl rfl hb hb'
    I.hom (hS := M'.towerAfter_turnTower (M'.isTurnOn_soloPairs ha ha n).1
      (M'.isTurnOn_soloPairs ha ha n).2 τ)
    (hS' := M.towerAfter_turnTower (M.isTurnOn_soloPairs ha ha (n + 1)).1
      (M.isTurnOn_soloPairs ha ha (n + 1)).2 τ)
  have hne := (hw.hasFreeHom_block T.isPath hl (.of_eq hword.symm) .refl hq' rfl hb hb'
    hfree).ne_zero_of_isIso
    (Iso.isIso_hom I)
  exact ⟨V, ⟨_, _, _, _, hb, hb', _, rfl, rfl, Iso.isIso_hom _, hV⟩, hV.isStageMove hne,
    fun V' hV' => hw.eqUpToUnit_moves T.isPath hl rfl (.of_eq hword.symm) .refl hq' hfree
      (hV.isStageMove hne) hV'⟩

end IsMarkTurn

end TangleMarking

end FoamCat

end
