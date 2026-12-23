/-
The Khovanov differential and the ladybug matching of a planar diagram code, on labellings of
the arcs.
-/
import Canon.Khovanov.Ladybug
import Canon.Lemmas.Khovanov.Incidence
import Canon.Lemmas.Khovanov.IncidenceBridge
import Canon.Lemmas.Khovanov.LadybugFace
import Canon.Lemmas.Khovanov.LadybugPlanar
import Canon.Lemmas.CubeChains.LabelFace

/-!
# The cube of a planar code on labellings of arcs

The files under `Canon/Lemmas/CubeChains` describe the edges and the two-dimensional faces of a
cube of resolutions through labellings of points: the edge relation `CubeChains.Edge` and the
matching `CubeChains.SwapRel` of the two paths around a face.  This file specialises them to a
planar diagram code `D`, whose points are the arcs of `D` and whose crossings are marked at the
arcs through two opposite darts.

## Main results

* `KhovanovB.BurnsideBridge.incidence_ne_zero_iff_edge`: a labelling occurs in the Khovanov
  differential of another one exactly when the two are related by the edge relation.
* `KhovanovB.BurnsideBridge.ladybug_of_isLadybug`: a ladybug configuration of `D` is a ladybug
  face of the cube.
* `KhovanovB.BurnsideBridge.label_eq_of_swapRel`: on a ladybug face, labellings that are matched
  around the face agree on the circles that correspond under the ladybug matching.
-/

namespace KhovanovB

namespace BurnsideBridge

open Diagram CubeChains

variable {D : PD}

theorem mulCoeff_ne_zero_iff (a b c : Bool) :
    mulCoeff a b c ≠ 0 ↔ ¬ (a = true ∧ b = true) ∧ c = (a || b) := by
  revert a b c
  decide

theorem comulCoeff_ne_zero_iff (a b c : Bool) :
    comulCoeff a b c ≠ 0 ↔ (a = true → b = true ∧ c = true) ∧ (a = false → b ≠ c) := by
  revert a b c
  decide

/-- Between a state and the state with one more `1`-smoothing, only the edge of the cube at
the changed crossing contributes to the Khovanov differential. -/
theorem incidence_update (s : D.State) (c : D.Crossing) (hs : s c = false)
    (l : D.Circle s → Bool) (l' : D.Circle (Function.update s c true) → Bool) :
    incidence D ⟨s, l⟩ ⟨Function.update s c true, l'⟩ =
      edgeSign s c * edgeIncidence mulCoeff comulCoeff D c ⟨s, l⟩ ⟨Function.update s c true, l'⟩ := by
  unfold incidence cubeIncidence
  refine Finset.sum_eq_single c (fun c' _ hc' => ?_) (fun h => absurd (Finset.mem_univ c) h)
  have hne : ¬ (Function.update s c true = Function.update s c' true) := by
    intro h
    have h1 := congrFun h c
    rw [Function.update_self, Function.update_of_ne (Ne.symm hc'), hs] at h1
    exact absurd h1 (by decide)
  unfold edgeIncidence
  rw [if_neg (fun h => hne h.2.1), mul_zero]

theorem edgeSign_ne_zero (s : D.State) (c : D.Crossing) : edgeSign s c ≠ 0 := by
  unfold edgeSign
  exact pow_ne_zero _ (by decide)

/-- **Edges of the cube.**  For a planar code and a state with the `0`-smoothing at the crossing
`c`, a labelling of the state with the `1`-smoothing at `c` occurs in the Khovanov differential
of a labelling of the state exactly when the two are related by the edge relation on labellings
of the arcs, marked at the arcs through the darts `(c, 0)` and `(c, 2)`. -/
theorem incidence_ne_zero_iff_edge_zero (h : D.IsPlanar) (s : D.State) (c : D.Crossing)
    (hs : s c = false) (l : D.Circle s → Bool) (l' : D.Circle (Function.update s c true) → Bool) :
    incidence D ⟨s, l⟩ ⟨Function.update s c true, l'⟩ ≠ 0 ↔
      Edge (D.circleOf s) (D.circleOf (Function.update s c true)) (D.edgeOf (c, 0))
        (D.edgeOf (c, 2)) (l ∘ D.circleOf s) (l' ∘ D.circleOf (Function.update s c true)) := by
  rw [incidence_update s c hs, mul_ne_zero_iff, and_iff_right (edgeSign_ne_zero s c)]
  have hcond := label_condition_iff c s (Function.update s c true) l l'
  have hms := h.circleOf_merge_or_split s c hs
  unfold edgeIncidence
  constructor
  · intro h0
    by_cases hC : s c = false ∧ Function.update s c true = Function.update s c true ∧
        (∀ d : D.Dart, D.dartCircle s d ≠ D.dartCircle s (c, 0) →
          D.dartCircle s d ≠ D.dartCircle s (c, 2) →
          l' (D.dartCircle (Function.update s c true) d) = l (D.dartCircle s d)) ∧
        ∀ i : Fin D.loops, l' (D.loopCircle (Function.update s c true) i) = l (D.loopCircle s i)
    · rw [if_pos hC] at h0
      refine ⟨fun u v huv => congrArg l huv, fun u v huv => congrArg l' huv, hcond.1 hC.2.2, ?_, ?_⟩
      · intro he
        have he' : D.dartCircle s (c, 0) = D.dartCircle s (c, 2) := he
        rw [if_neg (fun hh => hh.1 he')] at h0
        by_cases hS : D.dartCircle s (c, 0) = D.dartCircle s (c, 2) ∧
            D.dartCircle (Function.update s c true) (c, 0) ≠
              D.dartCircle (Function.update s c true) (c, 2)
        · rw [if_pos hS] at h0
          exact (comulCoeff_ne_zero_iff _ _ _).1 h0
        · rw [if_neg hS] at h0
          exact absurd rfl h0
      · intro hne
        have hne' : D.dartCircle s (c, 0) ≠ D.dartCircle s (c, 2) := hne
        by_cases hM : D.dartCircle s (c, 0) ≠ D.dartCircle s (c, 2) ∧
            D.dartCircle (Function.update s c true) (c, 0) =
              D.dartCircle (Function.update s c true) (c, 2)
        · rw [if_pos hM] at h0
          exact (mulCoeff_ne_zero_iff _ _ _).1 h0
        · rw [if_neg hM, if_neg (fun hh => hne' hh.1)] at h0
          exact absurd rfl h0
    · rw [if_neg hC] at h0
      exact absurd rfl h0
  · rintro ⟨-, -, hoff, hsplit, hmerge⟩
    rw [if_pos ⟨hs, rfl, hcond.2 hoff⟩]
    rcases hms with ⟨k1, k2, -⟩ | ⟨k1, k2, -⟩
    · have k1' : D.dartCircle s (c, 0) ≠ D.dartCircle s (c, 2) := k1
      have k2' : D.dartCircle (Function.update s c true) (c, 0) =
          D.dartCircle (Function.update s c true) (c, 2) := k2
      rw [if_pos ⟨k1', k2'⟩]
      exact (mulCoeff_ne_zero_iff _ _ _).2 (hmerge k1)
    · have k1' : D.dartCircle s (c, 0) = D.dartCircle s (c, 2) := k1
      have k2' : D.dartCircle (Function.update s c true) (c, 0) ≠
          D.dartCircle (Function.update s c true) (c, 2) := k2
      rw [if_neg (fun hh => hh.1 k1'), if_pos ⟨k1', k2'⟩]
      exact (comulCoeff_ne_zero_iff _ _ _).2 (hsplit k1)

/-- **Edges of the cube, at any pair of opposite darts.**  For a planar code and a state with
the `0`-smoothing at the crossing `c`, a labelling of the state with the `1`-smoothing at `c`
occurs in the Khovanov differential of a labelling of the state exactly when the two are related
by the edge relation on labellings of the arcs, marked at the arcs through two opposite darts
`(c, k)` and `(c, k + 2)`. -/
theorem incidence_ne_zero_iff_edge (h : D.IsPlanar) (s : D.State) (c : D.Crossing)
    (hs : s c = false) (k : ZMod 4) (l : D.Circle s → Bool)
    (l' : D.Circle (Function.update s c true) → Bool) :
    incidence D ⟨s, l⟩ ⟨Function.update s c true, l'⟩ ≠ 0 ↔
      Edge (D.circleOf s) (D.circleOf (Function.update s c true)) (D.edgeOf (c, k))
        (D.edgeOf (c, k + 2)) (l ∘ D.circleOf s) (l' ∘ D.circleOf (Function.update s c true)) := by
  rw [incidence_ne_zero_iff_edge_zero h s c hs]
  have e1 := D.dartCircle_pair_zero s c k
  have e2 := D.dartCircle_pair_zero (Function.update s c true) c k
  have hflip : ∀ (t : D.State), ((D.dartCircle t (c, k) = D.dartCircle t (c, 0) ∧
        D.dartCircle t (c, k + 2) = D.dartCircle t (c, 2)) ∨
      (D.dartCircle t (c, k) = D.dartCircle t (c, 2) ∧
        D.dartCircle t (c, k + 2) = D.dartCircle t (c, 0))) →
      ((D.dartCircle t (c, 0) = D.dartCircle t (c, k) ∧
        D.dartCircle t (c, 2) = D.dartCircle t (c, k + 2)) ∨
      (D.dartCircle t (c, 0) = D.dartCircle t (c, k + 2) ∧
        D.dartCircle t (c, 2) = D.dartCircle t (c, k))) := by
    rintro t (⟨a, b⟩ | ⟨a, b⟩)
    · exact Or.inl ⟨a.symm, b.symm⟩
    · exact Or.inr ⟨b.symm, a.symm⟩
  constructor
  · exact fun he => he.of_pair (h.mergeOrSplit_dart s c hs 0) e1 e2
  · exact fun he => he.of_pair (h.mergeOrSplit_dart s c hs k) (hflip s e1) (hflip _ e2)

/-- **Ladybug faces of the cube.**  In a ladybug configuration of a planar code, the arcs
through two opposite darts of either crossing lie on one circle of the state and on different
circles once the smoothing of the other crossing is changed. -/
theorem ladybug_of_isLadybug (h : D.IsPlanar) {s : D.State} {a b : D.Crossing}
    (hl : IsLadybug D s a b) (i j : ZMod 4) :
    Ladybug (D.circleOf s) (D.circleOf (Function.update s b true)) (D.edgeOf (a, i))
        (D.edgeOf (a, i + 2)) ∧
      Ladybug (D.circleOf s) (D.circleOf (Function.update s a true)) (D.edgeOf (b, j))
        (D.edgeOf (b, j + 2)) := by
  obtain ⟨hab, hsa, hsb, hall, hne⟩ := hl
  refine ⟨⟨(hall i 0).trans (hall (i + 2) 0).symm, fun he => ?_⟩,
    ⟨(hall 0 j).symm.trans (hall 0 (j + 2)), fun he => ?_⟩⟩
  · exact LadybugFace.ne_swap h hab hsa hsb hall hne
      ((D.dartCircle_opp_iff_zero (Function.update s b true) a i).1 he)
  · exact hne ((D.dartCircle_opp_iff_zero (Function.update s a true) b j).1 he)

/-- **The matching of a ladybug face, on the arcs of the right pair.**  Let the crossings `a`
and `b` of a planar code form a ladybug configuration in the state `s`, and let two labellings
`M` of the state changed at `a` and `M'` of the state changed at `b` be matched around the
face, the crossings being marked at darts of their undercrossing strands.  Then `M` and `M'`
agree at both darts of the undercrossing strand of `a`. -/
theorem swapRel_under (h : D.IsPlanar) {s : D.State} {a b : D.Crossing}
    (hl : IsLadybug D s a b) {i j : ZMod 4} (hi : D.isOver (a, i) = false)
    {A11 : Type*} {f11 : D.Edge → A11} {L₀ M M' L₂ : D.Edge → Bool}
    (hsw : SwapRel (D.circleOf s) (D.circleOf (Function.update s a true))
      (D.circleOf (Function.update s b true)) f11 (D.edgeOf (a, i)) (D.edgeOf (a, i + 2))
      (D.edgeOf (b, j)) (D.edgeOf (b, j + 2)) L₀ M M' L₂)
    {k : ZMod 4} (hk : D.isOver (a, k) = false) :
    M (D.edgeOf (a, k)) = M' (D.edgeOf (a, k)) := by
  obtain ⟨lb1, lb2⟩ := ladybug_of_isLadybug h hl i j
  obtain ⟨e, g, e', -, hlb⟩ := hsw
  have hp1 := (hlb lb1 lb2).1
  have hk' : k = i ∨ k = i + 2 := by
    have key : ∀ i k : ZMod 4, k = i ∨ k = i + 2 ∨ k = i + 1 ∨ k = i + 2 + 1 := by decide
    rcases key i k with e0 | e0 | e0 | e0
    · exact Or.inl e0
    · exact Or.inr e0
    · rw [e0, D.isOver_rot, hi] at hk
      exact absurd hk (by decide)
    · rw [e0, D.isOver_rot, LadybugFace.isOver_add_two, hi] at hk
      exact absurd hk (by decide)
  rcases hk' with rfl | rfl
  · exact hp1
  · obtain ⟨hab, hsa, hsb, hall, hne⟩ := hl
    have R1 := (h.mergeOrSplit_dart s a hsa i).split lb1.1
    have R2 := (h.mergeOrSplit_dart s b hsb j).split lb2.1
    have hZ : D.circleOf s (D.edgeOf (a, i)) = D.circleOf s (D.edgeOf (b, j)) := hall i j
    have hZq : D.circleOf s (D.edgeOf (b, j + 2)) = D.circleOf s (D.edgeOf (a, i)) :=
      (hall i (j + 2)).symm
    -- the circle that is cut carries the label `1`
    have hL1 : L₀ (D.edgeOf (a, i)) = false := by
      by_contra hL
      have hL' : L₀ (D.edgeOf (a, i)) = true := by simpa using hL
      obtain ⟨x1, x2⟩ := (e.2.2.2.1 lb1.1).1 hL'
      have hall' : ∀ u, D.circleOf s u = D.circleOf s (D.edgeOf (a, i)) → M u = true := by
        intro u hu
        rcases Refines.fine_of_coarse R1 hu with h' | h'
        · rw [e.resp_right u _ h']; exact x1
        · rw [e.resp_right u _ h']; exact x2
      exact (g.2.2.2.2 lb2.2).1 ⟨hall' _ hZ.symm, hall' _ hZq⟩
    have hL2 : L₀ (D.edgeOf (b, j)) = false := by
      rw [← e.resp_left _ _ hZ]; exact hL1
    have hM : M (D.edgeOf (a, i)) ≠ M (D.edgeOf (a, i + 2)) := (e.2.2.2.1 lb1.1).2 hL1
    have hM' : M' (D.edgeOf (b, j)) ≠ M' (D.edgeOf (b, j + 2)) := (e'.2.2.2.1 lb2.1).2 hL2
    have hM'a : M' (D.edgeOf (a, i)) ≠ M' (D.edgeOf (a, i + 2)) := by
      rcases Refines.fine_of_coarse R2 hZ with x | x <;>
        rcases Refines.fine_of_coarse R2 (lb1.1.symm.trans hZ) with y | y
      · exact absurd (x.trans y.symm) lb1.2
      · rw [e'.resp_right _ _ x, e'.resp_right _ _ y]; exact hM'
      · rw [e'.resp_right _ _ x, e'.resp_right _ _ y]; exact hM'.symm
      · exact absurd (x.trans y.symm) lb1.2
    revert hM hM'a hp1
    cases M (D.edgeOf (a, i)) <;> cases M (D.edgeOf (a, i + 2)) <;>
      cases M' (D.edgeOf (a, i)) <;> cases M' (D.edgeOf (a, i + 2)) <;> simp

/-- **The matching of a ladybug face is the ladybug matching.**  Let the crossings `a` and `b`
of a planar code form a ladybug configuration in the state `s`, and let labellings `m` of the
circles of the state changed at `a` and `m'` of the circles of the state changed at `b` be
matched around the face.  Then `m` and `m'` agree on circles that correspond under the ladybug
matching. -/
theorem label_eq_of_swapRel (h : D.IsPlanar) {s : D.State} {a b : D.Crossing}
    (hl : IsLadybug D s a b) {i j : ZMod 4} (hi : D.isOver (a, i) = false)
    {A11 : Type*} {f11 : D.Edge → A11} {L₀ L₂ : D.Edge → Bool}
    {m : D.Circle (Function.update s a true) → Bool}
    {m' : D.Circle (Function.update s b true) → Bool}
    (hsw : SwapRel (D.circleOf s) (D.circleOf (Function.update s a true))
      (D.circleOf (Function.update s b true)) f11 (D.edgeOf (a, i)) (D.edgeOf (a, i + 2))
      (D.edgeOf (b, j)) (D.edgeOf (b, j + 2)) L₀ (m ∘ D.circleOf (Function.update s a true))
      (m' ∘ D.circleOf (Function.update s b true)) L₂)
    {Z₁ : D.Circle (Function.update s a true)} {Z₂ : D.Circle (Function.update s b true)}
    (hZ : LadybugMatched D s a b Z₁ Z₂) : m Z₁ = m' Z₂ := by
  obtain ⟨k, hk, rfl, rfl⟩ := hZ
  have hk' : D.isOver (a, k) = false := by
    rw [LadybugFace.smooth_eq_succ_iff] at hk
    rw [hk]
    exact hl.2.1
  exact swapRel_under h hl hi hsw hk'

end BurnsideBridge

end KhovanovB
