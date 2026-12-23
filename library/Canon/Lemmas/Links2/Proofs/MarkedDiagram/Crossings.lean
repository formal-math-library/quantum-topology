import Canon.Lemmas.Diagram.MarkedShadow.Regular
import Canon.Lemmas.Links2.Proofs.MarkedDiagram.LocalChange

/-!
# The vertices on the arcs of a move

The moves of marked diagrams are described by the vertices on the arcs in the disc of the move and
by the branch that passes over at each vertex.  The proofs use sets of pairs of parameters of period
one, and call a branch the upper one in a window; the official moves use sets of pairs of parameters
of period `2π`, and call a branch the upper one in a chart.

## Main results

* `Published2.Links.MarkedDiagram.arcSelfMeet_eq_image`,
  `Published2.Links.MarkedDiagram.arcMeet_eq_image`: the vertices on the arcs.
* `Published2.Links.MarkedDiagram.overIn_iff`, `Published2.Links.MarkedDiagram.isAboveIn_iff`: the
  upper branch.
-/

open Set Function
open scoped Real Manifold ContDiff

namespace Published2.Links.MarkedDiagram

open Diagram.MarkedDiagram (IsDiscChart disc)
open Diagram.PlaneDiagram (OnArc InArc)
open Published2.Links.PlaneDiagram hiding toPeriodOne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {n : ℕ}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {D : Diagram.MarkedDiagram J F n}
  {i j : Fin n}

/-- The velocities of the two branches at a vertex, read in a chart, are transversal. -/
theorem planeDet_deriv_ne_zero (he : IsDiscChart J e) {s t : ℝ} (h : D i s = D j t)
    (hne : ¬ Diagram.SameParam i j s t) (hs : D i s ∈ e.source) :
    Diagram.planeDet (deriv (fun u => e (D i u)) s) (deriv (fun u => e (D j u)) t) ≠ 0 :=
  (linearIndependent_iff_planeCross _ _).1 (D.linearIndependent_deriv_chart he.1 he.2.1 h hne hs)

/-- The branch that passes over at a vertex, in terms of the marked corner and of the velocities. -/
theorem overIn_iff (he : IsDiscChart J e) {s t : ℝ} (h : D i s = D j t)
    (hne : ¬ Diagram.SameParam i j s t) (hs : D i s ∈ e.source) :
    D.OverIn e i s j t ↔ ((D.IsAhead i s ↔ D.IsAhead j t) ↔
      0 < Diagram.planeDet (deriv (fun u => e (D i u)) s) (deriv (fun u => e (D j u)) t)) := by
  classical
  have h0 := planeDet_deriv_ne_zero he h hne hs
  rw [Diagram.MarkedDiagram.overIn_iff_aheadSign, Diagram.MarkedDiagram.aheadSign_mul_aheadSign]
  by_cases hA : (D.IsAhead i s ↔ D.IsAhead j t)
  · simp [hA]
  · simp only [hA, if_false, false_iff, not_lt]
    rw [neg_one_mul, neg_pos]
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h h0⟩

variable [IsManifold J ∞ F] [T2Space F]

/-- **The upper branch in a window** of the proofs is the branch that passes over in the chart. -/
theorem isAboveIn_iff (he : IsDiscChart J e) (htar : e.target = univ) {s t : ℝ}
    (h : D i (2 * π * s) = D j (2 * π * t))
    (hne : ¬ Diagram.SameParam i j (2 * π * s) (2 * π * t)) (hs : D i (2 * π * s) ∈ e.source) :
    (toPeriodOne D).IsAboveIn (chartWindow e) (i, s) (j, t) ↔
      D.OverIn e i (2 * π * s) j (2 * π * t) := by
  have hv : ∀ (i : Fin n) (s : ℝ), D i (2 * π * s) ∈ e.source →
      Canon.windowVelocity (chartWindow e) ((toPeriodOne D).curve i) s =
        planeCoord ((2 * π) • deriv (fun u => e (D i u)) (2 * π * s)) := fun i s hs => by
    have h₁ : ContinuousAt ((toPeriodOne D).curve i) s :=
      ((toPeriodOne D).smooth i).continuous.continuousAt
    rw [windowVelocity_chartWindow htar h₁ hs]
    refine congrArg planeCoord ?_
    have h₂ := ((D.contDiffAt_chart he.1 i hs).differentiableAt (by simp)).hasDerivAt
    have h₃ := h₂.scomp s ((hasDerivAt_id s).const_mul (2 * π))
    rw [mul_one] at h₃
    exact h₃.deriv
  rw [overIn_iff he h hne hs]
  refine iff_congr (and_iff_right ⟨h, fun h' => hne (sameParam_iff.1 h')⟩) ?_
  change 0 < Canon.Link.planeCross (Canon.windowVelocity _ _ s) (Canon.windowVelocity _ _ t) ↔ _
  rw [hv i s hs, hv j t (h ▸ hs), planeCross_planeCoord, Diagram.MarkedDiagram.planeDet_smul_smul]
  exact mul_pos_iff_of_pos_left (by positivity)

omit [IsManifold J ∞ F] [T2Space F] in
/-- An inner parameter of an arc: no end of it, and the ends are no vertices. -/
private theorem mem_Ioo_of_vertex {α : Canon.DiagramArc n}
    (hα : ∀ u ∈ ({arcStart α, arcFinish α} : Set ℝ), ∀ j t, D α.component u = D j t →
      Diagram.SameParam α.component j u t) {s t : ℝ} {j : Fin n}
    (hs : 2 * π * s ∈ Icc (arcStart α) (arcFinish α)) (h : D α.component (2 * π * s) = D j t)
    (hne : ¬ Diagram.SameParam α.component j (2 * π * s) t) : s ∈ Ioo α.start α.finish := by
  have key : ∀ u ∈ ({α.start, α.finish} : Set ℝ), s ≠ u := by
    rintro u hu rfl
    exact hne (hα _ (two_pi_mul_mem_ends.2 hu) j t h)
  exact ⟨lt_of_le_of_ne (two_pi_mul_mem_Icc.1 hs).1 (key _ (by simp)).symm,
    lt_of_le_of_ne (two_pi_mul_mem_Icc.1 hs).2 (key _ (by simp))⟩

/-- The pairs of parameters of the double points of an arc, with periods one and `2π`. -/
private theorem mem_arcSelfMeet_iff {α : Canon.DiagramArc n}
    (hα : ∀ u ∈ ({arcStart α, arcFinish α} : Set ℝ), ∀ j t, D α.component u = D j t →
      Diagram.SameParam α.component j u t) {s t : ℝ} :
    (2 * π * s, 2 * π * t) ∈ D.arcSelfMeet α.component (arcStart α) (arcFinish α) ↔
      (s, t) ∈ (toPeriodOne D).selfCrossings α ∨ (t, s) ∈ (toPeriodOne D).selfCrossings α := by
  have h0 : 2 * π ≠ 0 := by positivity
  constructor
  · rintro ⟨hs, ht, hst, h⟩
    have hne : ¬ Diagram.SameParam α.component α.component (2 * π * s) (2 * π * t) := fun h =>
      hst (Diagram.PlaneDiagram.eq_of_sameParam_of_mem_Icc (arcFinish_lt α) hs ht h)
    have hs' := mem_Ioo_of_vertex hα hs h hne
    have ht' := mem_Ioo_of_vertex hα ht h.symm fun h => hne h.symm
    rcases lt_or_gt_of_ne fun e : s = t => hst (congrArg (2 * π * ·) e) with hlt | hlt
    · exact .inl ⟨hs'.1, hlt, ht'.2, h⟩
    · exact .inr ⟨ht'.1, hlt, hs'.2, h.symm⟩
  · rintro (⟨hs, hst, ht, h⟩ | ⟨ht, hst, hs, h⟩)
    · exact ⟨two_pi_mul_mem_Icc.2 ⟨hs.le, (hst.trans ht).le⟩,
        two_pi_mul_mem_Icc.2 ⟨(hs.trans hst).le, ht.le⟩, fun e => hst.ne (mul_left_cancel₀ h0 e), h⟩
    · exact ⟨two_pi_mul_mem_Icc.2 ⟨(ht.trans hst).le, hs.le⟩,
        two_pi_mul_mem_Icc.2 ⟨ht.le, (hst.trans hs).le⟩, fun e => hst.ne' (mul_left_cancel₀ h0 e),
        h.symm⟩

/-- **The double points of an arc** whose ends are no vertices, with periods
one and `2π`: the pairs of parameters of the proofs are increasing. -/
theorem arcSelfMeet_eq_image {α : Canon.DiagramArc n}
    (hα : ∀ u ∈ ({arcStart α, arcFinish α} : Set ℝ), ∀ j t, D α.component u = D j t →
      Diagram.SameParam α.component j u t) :
    D.arcSelfMeet α.component (arcStart α) (arcFinish α) =
      scalePair '' ((toPeriodOne D).selfCrossings α ∪
        Prod.swap '' (toPeriodOne D).selfCrossings α) := by
  refine eq_image_scalePair fun s t => (mem_arcSelfMeet_iff hα).trans (or_congr Iff.rfl
    ⟨fun h => ⟨(t, s), h, rfl⟩, ?_⟩)
  rintro ⟨⟨_, _⟩, h, h'⟩
  cases h'
  exact h

/-- **The meeting points of two disjoint arcs** whose ends are no vertices, with periods one and
`2π`. -/
theorem arcMeet_eq_image {α β : Canon.DiagramArc n}
    (hα : ∀ u ∈ ({arcStart α, arcFinish α} : Set ℝ), ∀ j t, D α.component u = D j t →
      Diagram.SameParam α.component j u t)
    (hβ : ∀ u ∈ ({arcStart β, arcFinish β} : Set ℝ), ∀ j t, D β.component u = D j t →
      Diagram.SameParam β.component j u t) (h : ∀ p, α.Contains p → ¬ β.Contains p) :
    D.arcMeet α.component (arcStart α) (arcFinish α) β.component (arcStart β) (arcFinish β) =
      scalePair '' (toPeriodOne D).mutualCrossings α β := by
  refine eq_image_scalePair fun s t => ⟨fun ⟨hs, ht, he⟩ => ?_, fun ⟨hs, ht, he⟩ =>
    ⟨two_pi_mul_mem_Icc.2 (Ioo_subset_Icc_self hs), two_pi_mul_mem_Icc.2 (Ioo_subset_Icc_self ht),
      he⟩⟩
  have hne : ¬ Diagram.SameParam α.component β.component (2 * π * s) (2 * π * t) := fun hst => by
    refine h (α.component, s) ⟨rfl, 0, by simpa using two_pi_mul_mem_Icc.1 hs⟩ ?_
    obtain ⟨hi, m, hm⟩ := sameParam_iff.2 hst
    refine ⟨hi, m, ?_⟩
    change t = s + m at hm
    change s + m ∈ _
    rw [← hm]
    exact two_pi_mul_mem_Icc.1 ht
  exact ⟨mem_Ioo_of_vertex hα hs he hne, mem_Ioo_of_vertex hβ ht he.symm fun h => hne h.symm, he⟩

variable {n' : ℕ} {G : Diagram.MarkedDiagram J F n'} {σ : Fin n ≃ Fin n'}

/-- The double points of an arc do not depend on the choice of opposite marked corners. -/
theorem selfCrossings_eq_of_flipEquivalent {X : Diagram.MarkedDiagram J F n}
    (h : (G.reindex σ).FlipEquivalent X) (α : Canon.DiagramArc n) :
    (toPeriodOne X).selfCrossings α = (toPeriodOne G).selfCrossings (α.map σ) := by
  refine Set.ext fun p => and_congr_right fun _ => and_congr_right fun _ => and_congr_right
    fun _ => ?_
  change X _ _ = X _ _ ↔ (G.reindex σ) _ _ = (G.reindex σ) _ _
  rw [h.1, h.1]

/-- The meeting points of two arcs do not depend on the choice of opposite marked corners. -/
theorem mutualCrossings_eq_of_flipEquivalent {X : Diagram.MarkedDiagram J F n}
    (h : (G.reindex σ).FlipEquivalent X) (α β : Canon.DiagramArc n) :
    (toPeriodOne X).mutualCrossings α β = (toPeriodOne G).mutualCrossings (α.map σ) (β.map σ) := by
  refine Set.ext fun p => and_congr_right fun _ => and_congr_right fun _ => ?_
  change X _ _ = X _ _ ↔ (G.reindex σ) _ _ = (G.reindex σ) _ _
  rw [h.1, h.1]

end Published2.Links.MarkedDiagram
