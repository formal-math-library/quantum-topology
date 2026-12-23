import Canon.Lemmas.SharedLemmasB.Proofs.PlaneDiagram.Triangle
import Canon.Lemmas.Diagram.ClaspKink
import Canon.Lemmas.Diagram.FramedTrade

/-!
# Reidemeister moves of plane diagrams in two parametrisations

A plane diagram is written in the library in two ways: as `Diagram.PlaneDiagram`, with curves of
period `2π` and the number of components in the type, and as `Canon.PlaneDiagram`, with curves of
period one and the number of components as a field.  The bijection
`SharedLemmasB.PlaneDiagram.equivPeriodOne` between the two is the change of parameter `t ↦ 2πt`.

The moves `Diagram.PlaneDiagram.IsOmega1`, `IsOmega2`, `IsOmega3` and `IsReidemeisterMove` keep the
numbers of the components, and the moves of the same names for `Canon.PlaneDiagram` may change
them.  This is the only difference: the moves of the second kind are those of the first kind
followed by a renumbering of the components.  For knots the two kinds of moves are the same.

## Main results

* `Published.Links.PlaneMoves.isOmega1_iff`, `isOmega2_iff`, `isOmega3_iff`,
  `isReidemeisterMove_iff`: the moves agree up to the numbers of the components.
* `Published.Links.PlaneMoves.isOmega1_knot_iff`, `isOmega2_knot_iff`, `isOmega3_knot_iff`,
  `isReidemeisterMove_knot_iff`: the moves of knot diagrams agree.
* `Published.Links.PlaneMoves.exists_isOmega1_not_isReidemeisterMove`: for links with more
  components the renumbering cannot be left out.
-/

noncomputable section

open SharedLemmasB.PlaneDiagram (equivPeriodOne)

namespace Published.Links.PlaneMoves

variable {n : ℕ}

/-- Two relations, one between diagrams of period one and one between diagrams of period `2π`, that
agree up to renumbering for diagrams with equally many components agree up to renumbering for all
diagrams, if related diagrams of period one have equally many components. -/
theorem iff_exists_reindex {P : Canon.PlaneDiagram → Canon.PlaneDiagram → Prop}
    {Q : ∀ {n : ℕ}, Diagram.PlaneDiagram n → Diagram.PlaneDiagram n → Prop}
    (hP : ∀ {D D' : Canon.PlaneDiagram}, P D D' → D.numComponents = D'.numComponents)
    (h : ∀ {n : ℕ} {D D' : Diagram.PlaneDiagram n},
      P (equivPeriodOne ⟨n, D⟩) (equivPeriodOne ⟨n, D'⟩) ↔ ∃ σ, Q D (D'.reindex σ))
    (X Y : Σ n, Diagram.PlaneDiagram n) :
    P (equivPeriodOne X) (equivPeriodOne Y) ↔
      ∃ (n : ℕ) (D D' : Diagram.PlaneDiagram n) (σ : Equiv.Perm (Fin n)),
        X = ⟨n, D⟩ ∧ Y = ⟨n, D'.reindex σ⟩ ∧ Q D D' := by
  constructor
  · intro hXY
    obtain ⟨n, D⟩ := X
    obtain ⟨m, D'⟩ := Y
    obtain rfl : n = m := hP hXY
    obtain ⟨σ, hσ⟩ := h.1 hXY
    exact ⟨n, D, D'.reindex σ, σ.symm, rfl,
      by rw [SharedLemmasB.PlaneDiagram.reindex_reindex_symm], hσ⟩
  · rintro ⟨n, D, D', σ, rfl, rfl, hD⟩
    exact h.2 ⟨σ.symm, by rwa [SharedLemmasB.PlaneDiagram.reindex_reindex_symm]⟩

/-- **The first Reidemeister moves agree.**  Two diagrams differ by a move
`Canon.PlaneDiagram.IsOmega1` exactly when, written with period `2π` and with the components of the
second one renumbered, they differ by a move `Diagram.PlaneDiagram.IsOmega1`. -/
theorem isOmega1_iff (X Y : Σ n, Diagram.PlaneDiagram n) :
    Canon.PlaneDiagram.IsOmega1 (equivPeriodOne X) (equivPeriodOne Y) ↔
      ∃ (n : ℕ) (D D' : Diagram.PlaneDiagram n) (σ : Equiv.Perm (Fin n)),
        X = ⟨n, D⟩ ∧ Y = ⟨n, D'.reindex σ⟩ ∧ Diagram.PlaneDiagram.IsOmega1 D D' :=
  iff_exists_reindex (fun h => h.elim (fun ⟨e, _⟩ => Fin.equiv_iff_eq.1 ⟨e⟩)
      fun ⟨e, _⟩ => (Fin.equiv_iff_eq.1 ⟨e⟩).symm)
    SharedLemmasB.PlaneDiagram.isOmega1_toPeriodOne_iff X Y

/-- **The second Reidemeister moves agree.**  Two diagrams differ by a move
`Canon.PlaneDiagram.IsOmega2` exactly when, written with period `2π` and with the components of the
second one renumbered, they differ by a move `Diagram.PlaneDiagram.IsOmega2`. -/
theorem isOmega2_iff (X Y : Σ n, Diagram.PlaneDiagram n) :
    Canon.PlaneDiagram.IsOmega2 (equivPeriodOne X) (equivPeriodOne Y) ↔
      ∃ (n : ℕ) (D D' : Diagram.PlaneDiagram n) (σ : Equiv.Perm (Fin n)),
        X = ⟨n, D⟩ ∧ Y = ⟨n, D'.reindex σ⟩ ∧ Diagram.PlaneDiagram.IsOmega2 D D' :=
  iff_exists_reindex (fun h => h.elim (fun ⟨e, _⟩ => Fin.equiv_iff_eq.1 ⟨e⟩)
      fun ⟨e, _⟩ => (Fin.equiv_iff_eq.1 ⟨e⟩).symm)
    SharedLemmasB.PlaneDiagram.isOmega2_toPeriodOne_iff X Y

/-- **The third Reidemeister moves agree.**  Two diagrams differ by a move
`Canon.PlaneDiagram.IsOmega3` exactly when, written with period `2π` and with the components of the
second one renumbered, they differ by a move `Diagram.PlaneDiagram.IsOmega3`. -/
theorem isOmega3_iff (X Y : Σ n, Diagram.PlaneDiagram n) :
    Canon.PlaneDiagram.IsOmega3 (equivPeriodOne X) (equivPeriodOne Y) ↔
      ∃ (n : ℕ) (D D' : Diagram.PlaneDiagram n) (σ : Equiv.Perm (Fin n)),
        X = ⟨n, D⟩ ∧ Y = ⟨n, D'.reindex σ⟩ ∧ Diagram.PlaneDiagram.IsOmega3 D D' :=
  iff_exists_reindex (fun ⟨e, _⟩ => Fin.equiv_iff_eq.1 ⟨e⟩)
    SharedLemmasB.PlaneDiagram.isOmega3_toPeriodOne_iff X Y

/-- **Reidemeister moves agree.**  Two diagrams differ by a move
`Canon.PlaneDiagram.IsReidemeisterMove` exactly when, written with period `2π` and with the
components of the second one renumbered, they differ by a move
`Diagram.PlaneDiagram.IsReidemeisterMove`. -/
theorem isReidemeisterMove_iff (X Y : Σ n, Diagram.PlaneDiagram n) :
    Canon.PlaneDiagram.IsReidemeisterMove (equivPeriodOne X) (equivPeriodOne Y) ↔
      ∃ (n : ℕ) (D D' : Diagram.PlaneDiagram n) (σ : Equiv.Perm (Fin n)),
        X = ⟨n, D⟩ ∧ Y = ⟨n, D'.reindex σ⟩ ∧ Diagram.PlaneDiagram.IsReidemeisterMove D D' := by
  simp only [Canon.PlaneDiagram.IsReidemeisterMove, Diagram.PlaneDiagram.IsReidemeisterMove,
    isOmega1_iff, isOmega2_iff, isOmega3_iff, and_or_left, exists_or]

/-- There is only one way to number the components of a knot diagram. -/
theorem exists_reindex_iff {Q : Diagram.PlaneDiagram 1 → Prop} (D : Diagram.PlaneDiagram 1) :
    (∃ σ, Q (D.reindex σ)) ↔ Q D :=
  ⟨fun ⟨σ, h⟩ => by rwa [Subsingleton.elim σ 1] at h, fun h => ⟨1, h⟩⟩

variable (D D' : Diagram.PlaneDiagram 1)

/-- The first Reidemeister moves `Canon.PlaneDiagram.IsOmega1` and
`Diagram.PlaneDiagram.IsOmega1` of knot diagrams are the same. -/
theorem isOmega1_knot_iff :
    Canon.PlaneDiagram.IsOmega1 (equivPeriodOne ⟨1, D⟩) (equivPeriodOne ⟨1, D'⟩) ↔
      Diagram.PlaneDiagram.IsOmega1 D D' :=
  SharedLemmasB.PlaneDiagram.isOmega1_toPeriodOne_iff.trans (exists_reindex_iff D')

/-- The second Reidemeister moves `Canon.PlaneDiagram.IsOmega2` and
`Diagram.PlaneDiagram.IsOmega2` of knot diagrams are the same. -/
theorem isOmega2_knot_iff :
    Canon.PlaneDiagram.IsOmega2 (equivPeriodOne ⟨1, D⟩) (equivPeriodOne ⟨1, D'⟩) ↔
      Diagram.PlaneDiagram.IsOmega2 D D' :=
  SharedLemmasB.PlaneDiagram.isOmega2_toPeriodOne_iff.trans (exists_reindex_iff D')

/-- The third Reidemeister moves `Canon.PlaneDiagram.IsOmega3` and
`Diagram.PlaneDiagram.IsOmega3` of knot diagrams are the same. -/
theorem isOmega3_knot_iff :
    Canon.PlaneDiagram.IsOmega3 (equivPeriodOne ⟨1, D⟩) (equivPeriodOne ⟨1, D'⟩) ↔
      Diagram.PlaneDiagram.IsOmega3 D D' :=
  SharedLemmasB.PlaneDiagram.isOmega3_toPeriodOne_iff.trans (exists_reindex_iff D')

/-- The Reidemeister moves `Canon.PlaneDiagram.IsReidemeisterMove` and
`Diagram.PlaneDiagram.IsReidemeisterMove` of knot diagrams are the same. -/
theorem isReidemeisterMove_knot_iff :
    Canon.PlaneDiagram.IsReidemeisterMove (equivPeriodOne ⟨1, D⟩) (equivPeriodOne ⟨1, D'⟩) ↔
      Diagram.PlaneDiagram.IsReidemeisterMove D D' :=
  SharedLemmasB.PlaneDiagram.isReidemeisterMove_toPeriodOne_iff.trans (exists_reindex_iff D')

/-- A Reidemeister move leaves a point of some component where it is. -/
theorem exists_apply_eq {D D' : Diagram.PlaneDiagram n} (h : D.IsReidemeisterMove D') :
    ∃ i u, D' i u = D i u := by
  have key {D D' : Diagram.PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
      {C O : Fin n → ℝ → Prop} (h : Diagram.PlaneDiagram.ChangedInDisc D D' c r C O) {i : Fin n}
      (hi : ∃ u, D i u ∉ Metric.closedBall c r) : ∃ i u, D' i u = D i u := by
    obtain ⟨u, hu⟩ := hi
    exact ⟨i, u, (h.1 i u fun ho => hu (Metric.ball_subset_closedBall ((h.2.1.2 i u).2 ho))).1⟩
  have kink {D D' : Diagram.PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {i : Fin n}
      {a b s t : ℝ} (h : D.AddsKink D' c r i a b s t) : ∃ i u, D' i u = D i u := by
    obtain ⟨u, hu, -⟩ := Diagram.PlaneDiagram.exists_not_onArc_notMem (i := i) h.lt_add_two_pi
      isClosed_empty (Set.notMem_empty a)
    exact key h.1 ⟨u, fun hb => hu ((h.1.2.1.1 i u).1 hb)⟩
  have symm {D D' : Diagram.PlaneDiagram n} (h : ∃ i u, D i u = D' i u) : ∃ i u, D' i u = D i u :=
    h.imp fun _ h => h.imp fun _ h => h.symm
  rcases h with (⟨_, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, h⟩) |
    (⟨_, _, _, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, _, _, h⟩) |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩
  · exact kink h
  · exact symm (kink h)
  · exact key h.1 h.exists_notMem_closedBall
  · exact symm (key h.1 h.exists_notMem_closedBall)
  · exact key h.changedInDisc h.exists_notMem_closedBall

/-- **The renumbering cannot be left out** for links: there are diagrams with three components that
differ by a move `Canon.PlaneDiagram.IsOmega1` but by no move
`Diagram.PlaneDiagram.IsReidemeisterMove`.  A kink is added to one component, and then the three
components exchange their numbers. -/
theorem exists_isOmega1_not_isReidemeisterMove : ∃ D D' : Diagram.PlaneDiagram 3,
    Canon.PlaneDiagram.IsOmega1 (equivPeriodOne ⟨3, D⟩) (equivPeriodOne ⟨3, D'⟩) ∧
      ¬ Diagram.PlaneDiagram.IsReidemeisterMove D D' := by
  refine ⟨_, _, (isOmega1_iff _ _).2 ⟨3, _, _, finRotate 3, rfl, rfl,
    .inl ⟨_, _, _, _, _, _, _, Diagram.Witness.addsKink_claspKinkPlane⟩⟩, fun h => ?_⟩
  obtain ⟨i, u, hu⟩ := exists_apply_eq h
  fin_cases i
  · exact Diagram.Witness.kinkDiagram_add_ne_bigonDiagram false 0 u u hu.symm
  · have := (Diagram.Witness.bigonDiagram_zero_eq_one_iff true true false u u).1 hu.symm
    linarith [this.2.2.1, this.2.2.2]
  · exact Diagram.Witness.kinkDiagram_add_ne_bigonDiagram true 1 u u hu

end Published.Links.PlaneMoves
