/-
Changes of a plane diagram inside a disc, for the diagrams of the proofs and the official ones.
-/
import Canon.Diagram.PlaneMoves
import Canon.Lemmas.Diagram.MoveCrossings
import Canon.Lemmas.Links2.Proofs.PlaneDiagram.Basic
import Canon.Other.Proofs.Knot.Diagram.PlaneMoves

/-!
# Changes of a plane diagram inside a disc

The Reidemeister moves of the proofs change a diagram inside a round disc which it meets in arcs of
period one (`Canon.PlaneDiagram.IsLocalChange`), the official moves inside a round disc which it
meets in arcs of period `2π` (`Diagram.PlaneDiagram.ChangedInDisc`).  The arcs of the proofs are
disjoint and their ends are no crossings; this is shown here to be the only difference.

## Main results

* `Published2.Links.PlaneDiagram.isLocalChange_iff`: the two kinds of change.
* `Published2.Links.PlaneDiagram.arcSelfMeet_eq_image`,
  `Published2.Links.PlaneDiagram.arcMeet_eq_image`: the crossings of the arcs.
-/

noncomputable section

open scoped Real
open Diagram.PlaneDiagram (OnArc InArc ChangedInDisc)

namespace Published2.Links.PlaneDiagram

variable {n k : ℕ}

/-- The parameter of period `2π` at which an arc begins. -/
def arcStart (α : Canon.DiagramArc n) : ℝ := 2 * π * α.start

/-- The parameter of period `2π` at which an arc ends. -/
def arcFinish (α : Canon.DiagramArc n) : ℝ := 2 * π * α.finish

/-- An arc begins before it ends. -/
theorem arcStart_lt (α : Canon.DiagramArc n) : arcStart α < arcFinish α :=
  mul_lt_mul_of_pos_left α.start_lt (by positivity)

/-- An arc is shorter than the circle. -/
theorem arcFinish_lt (α : Canon.DiagramArc n) : arcFinish α < arcStart α + 2 * π := by
  have h := mul_lt_mul_of_pos_left α.finish_lt (by positivity : 0 < 2 * π)
  rw [mul_add, mul_one] at h
  exact h

/-- Scaling by `2π` keeps closed intervals. -/
theorem two_pi_mul_mem_Icc {a b t : ℝ} :
    2 * π * t ∈ Set.Icc (2 * π * a) (2 * π * b) ↔ t ∈ Set.Icc a b := by
  have h : 0 < 2 * π := by positivity
  rw [Set.mem_Icc, Set.mem_Icc, mul_le_mul_iff_right₀ h, mul_le_mul_iff_right₀ h]

/-- Scaling by `2π` keeps open intervals. -/
theorem two_pi_mul_mem_Ioo {a b t : ℝ} :
    2 * π * t ∈ Set.Ioo (2 * π * a) (2 * π * b) ↔ t ∈ Set.Ioo a b := by
  have h : 0 < 2 * π := by positivity
  rw [Set.mem_Ioo, Set.mem_Ioo, mul_lt_mul_iff_right₀ h, mul_lt_mul_iff_right₀ h]

/-- The points of a closed arc, with periods one and `2π`. -/
theorem contains_iff (α : Canon.DiagramArc n) (j : Fin n) (t : ℝ) :
    α.Contains (j, t) ↔ OnArc α.component (arcStart α) (arcFinish α) j (2 * π * t) := by
  refine and_congr_right fun _ => exists_congr fun m => ?_
  rw [arcStart, arcFinish, show 2 * π * t + m * (2 * π) = 2 * π * (t + m) by ring,
    two_pi_mul_mem_Icc]

/-- The points of an open arc, with periods one and `2π`. -/
theorem containsInterior_iff (α : Canon.DiagramArc n) (j : Fin n) (t : ℝ) :
    α.ContainsInterior (j, t) ↔ InArc α.component (arcStart α) (arcFinish α) j (2 * π * t) := by
  refine and_congr_right fun _ => exists_congr fun m => ?_
  rw [arcStart, arcFinish, show 2 * π * t + m * (2 * π) = 2 * π * (t + m) by ring,
    two_pi_mul_mem_Ioo]

/-- The coordinates of the points of a closed disc. -/
theorem mem_roundDisc_iff {c : ℝ × ℝ} {r : ℝ} (hr : 0 < r) (x : EuclideanSpace ℝ (Fin 2)) :
    planeCoord x ∈ Canon.roundDisc c r ↔ x ∈ Metric.closedBall (planeCoord.symm c) r := by
  rw [Metric.mem_closedBall, EuclideanSpace.dist_eq, Real.sqrt_le_left hr.le]
  simp [Canon.roundDisc, Real.dist_eq, sq_abs]

/-- The coordinates of the points of an open disc. -/
theorem mem_openRoundDisc_iff {c : ℝ × ℝ} {r : ℝ} (hr : 0 < r) (x : EuclideanSpace ℝ (Fin 2)) :
    planeCoord x ∈ Canon.openRoundDisc c r ↔ x ∈ Metric.ball (planeCoord.symm c) r := by
  rw [Metric.mem_ball, EuclideanSpace.dist_eq, Real.sqrt_lt' hr]
  simp [Canon.openRoundDisc, Real.dist_eq, sq_abs]

/-- A point of a diagram is no crossing exactly when only one point of the circles is mapped
to it. -/
theorem notMem_crossings_iff {D : Diagram.PlaneDiagram n} {i : Fin n} {u : ℝ} :
    D i u ∉ D.crossings ↔ ∀ j v, D i u = D j v → Diagram.SameParam i j u v := by
  constructor
  · intro h j v hv
    by_contra hne
    exact h (D.mem_crossings hv hne)
  · rintro h ⟨j, k, s, t, hs, ht, hne⟩
    exact hne ((h j s hs.symm).symm.trans (h k t ht.symm))

/-- **A disc that meets a diagram in arcs**, for the proofs: the official notion, with disjoint arcs
whose ends are no crossings. -/
theorem meetsDiscIn_iff {D : Diagram.PlaneDiagram n} {c : ℝ × ℝ} {r : ℝ}
    {arc : Fin k → Canon.DiagramArc n} :
    (toPeriodOne D).MeetsDiscIn c r arc ↔ 0 < r ∧
      D.MeetsDisc (planeCoord.symm c) r
        (fun j u => ∃ a, OnArc (arc a).component (arcStart (arc a)) (arcFinish (arc a)) j u)
        (fun j u => ∃ a, InArc (arc a).component (arcStart (arc a)) (arcFinish (arc a)) j u) ∧
      (∀ a b p, (arc a).Contains p → (arc b).Contains p → a = b) ∧
      ∀ a, D (arc a).component (arcStart (arc a)) ∉ D.crossings ∧
        D (arc a).component (arcFinish (arc a)) ∉ D.crossings := by
  have hq : ∀ t : ℝ, 2 * π * ((2 * π)⁻¹ * t) = t := mul_inv_cancel_left₀ (by positivity)
  have hend : ∀ (a : Fin k) (t : ℝ), (∀ q : Fin n × ℝ,
      (toPeriodOne D).curve (arc a).component t = (toPeriodOne D).curve q.1 q.2 →
        Canon.SameParam ((arc a).component, t) q) ↔
      D (arc a).component (2 * π * t) ∉ D.crossings := fun a t => by
    rw [notMem_crossings_iff]
    refine ⟨fun h j v hv => ?_, fun h q hq' => ?_⟩
    · have h₁ := sameParam_iff.1 (h (j, (2 * π)⁻¹ * v) (by
        change planeCoord _ = planeCoord (D j (2 * π * ((2 * π)⁻¹ * v)))
        rw [hq, hv]))
      rwa [hq] at h₁
    · exact sameParam_iff.2 (h q.1 _ (planeCoord.injective hq'))
  constructor
  · rintro ⟨hr, h₁, h₂, h₃⟩
    have hC : ∀ j u, D j u ∈ Metric.closedBall (planeCoord.symm c) r ↔
        ∃ a, OnArc (arc a).component (arcStart (arc a)) (arcFinish (arc a)) j u := fun j u => by
      have h := h₁ (j, (2 * π)⁻¹ * u)
      change planeCoord (D j (2 * π * ((2 * π)⁻¹ * u))) ∈ _ ↔ _ at h
      rw [hq, mem_roundDisc_iff hr] at h
      exact h.trans (exists_congr fun a => (contains_iff (arc a) j _).trans (by rw [hq]))
    refine ⟨hr, ⟨hC, fun j u => ⟨fun h => ?_, ?_⟩⟩, h₂, fun a => ⟨?_, ?_⟩⟩
    · obtain ⟨a, hj, m, hm⟩ := (hC j u).1 (Metric.ball_subset_closedBall h)
      refine ⟨a, hj, m, ?_⟩
      have hb : ∀ t ∈ ({(arc a).start, (arc a).finish} : Set ℝ),
          u + m * (2 * π) ≠ 2 * π * t := fun t ht he => by
        refine ((h₃ a).2 t ht).1 ((mem_openRoundDisc_iff hr _).2 ?_)
        change D (arc a).component (2 * π * t) ∈ _
        rw [← he, ← hj, D.apply_eq_of_sameParam (⟨rfl, m, by ring⟩ :
          Diagram.SameParam j j (u + m * (2 * π)) u)]
        exact h
      exact ⟨lt_of_le_of_ne hm.1 (hb _ (by simp)).symm, lt_of_le_of_ne hm.2 (hb _ (by simp))⟩
    · rintro ⟨a, hj, m, hm⟩
      have h := (h₃ a).1 ((2 * π)⁻¹ * (u + m * (2 * π))) (by
        rw [← two_pi_mul_mem_Ioo, hq]
        exact hm)
      change planeCoord (D (arc a).component (2 * π * ((2 * π)⁻¹ * (u + m * (2 * π))))) ∈ _ at h
      rw [hq, mem_openRoundDisc_iff hr, ← hj, D.apply_eq_of_sameParam (⟨rfl, m, by ring⟩ :
        Diagram.SameParam j j (u + m * (2 * π)) u)] at h
      exact h
    · exact (hend a _).1 ((h₃ a).2 _ (by simp)).2
    · exact (hend a _).1 ((h₃ a).2 _ (by simp)).2
  · rintro ⟨hr, ⟨h₁, h₂⟩, h₃, h₄⟩
    have hout : ∀ (a : Fin k) (t : ℝ), t ∈ ({(arc a).start, (arc a).finish} : Set ℝ) →
        D (arc a).component (2 * π * t) ∉ Metric.ball (planeCoord.symm c) r := fun a t ht h => by
      obtain ⟨b, hb⟩ := (h₂ _ _).1 h
      obtain rfl : a = b := by
        refine h₃ a b ((arc a).component, t) ⟨rfl, 0, ?_⟩
          ((contains_iff _ _ _).2 (Diagram.PlaneDiagram.InArc.onArc hb))
        rcases ht with rfl | rfl
        · simpa using (arc a).start_lt.le
        · simpa using (arc a).start_lt.le
      rcases ht with rfl | rfl
      · exact Diagram.PlaneDiagram.not_inArc_left (arcFinish_lt (arc a)) hb
      · exact Diagram.PlaneDiagram.not_inArc_right (arcFinish_lt (arc a)) hb
    refine ⟨hr, fun p => ?_, h₃, fun a => ⟨fun t ht => ?_, fun t ht => ⟨fun h => ?_, ?_⟩⟩⟩
    · exact (mem_roundDisc_iff hr _).trans ((h₁ _ _).trans
        (exists_congr fun a => (contains_iff (arc a) p.1 p.2).symm))
    · change planeCoord (D (arc a).component (2 * π * t)) ∈ _
      rw [mem_openRoundDisc_iff hr]
      exact (h₂ _ _).2 ⟨a, Diagram.PlaneDiagram.inArc_of_mem (two_pi_mul_mem_Ioo.2 ht)⟩
    · exact hout a t ht ((mem_openRoundDisc_iff hr _).1 h)
    · refine (hend a t).2 ?_
      rcases ht with rfl | rfl
      · exact (h₄ a).1
      · exact (h₄ a).2

/-- Both parameters of a pair multiplied by `2π`. -/
def scalePair : ℝ × ℝ ≃ ℝ × ℝ where
  toFun x := (2 * π * x.1, 2 * π * x.2)
  invFun x := ((2 * π)⁻¹ * x.1, (2 * π)⁻¹ * x.2)
  left_inv x := Prod.ext (inv_mul_cancel_left₀ (by positivity) _)
    (inv_mul_cancel_left₀ (by positivity) _)
  right_inv x := Prod.ext (mul_inv_cancel_left₀ (by positivity) _)
    (mul_inv_cancel_left₀ (by positivity) _)

/-- Sets of pairs of parameters of periods one and `2π` that correspond. -/
theorem eq_image_scalePair {S T : Set (ℝ × ℝ)}
    (h : ∀ s t, (2 * π * s, 2 * π * t) ∈ T ↔ (s, t) ∈ S) :
    T = scalePair '' S := by
  refine Set.ext fun y => ?_
  rw [Equiv.image_eq_preimage_symm, Set.mem_preimage, ← h]
  exact iff_of_eq (congrArg (· ∈ T) (scalePair.apply_symm_apply y).symm)

/-- **The double points of an arc** whose ends are no crossings, with periods one and `2π`. -/
theorem arcSelfMeet_eq_image {D : Diagram.PlaneDiagram n} {α : Canon.DiagramArc n}
    (h₁ : D α.component (arcStart α) ∉ D.crossings)
    (h₂ : D α.component (arcFinish α) ∉ D.crossings) :
    D.arcSelfMeet α.component (arcStart α) (arcFinish α) =
      scalePair '' (toPeriodOne D).selfCrossings α := by
  refine eq_image_scalePair fun s t => ⟨fun h => ?_, fun ⟨hs, hst, ht, h⟩ => ?_⟩
  · obtain ⟨hs, ht, hst, he⟩ := h
    have hc := Diagram.PlaneDiagram.mem_crossings_of_mem_arcSelfMeet (arcFinish_lt α)
      ⟨hs, ht, hst, he⟩
    refine ⟨lt_of_le_of_ne (two_pi_mul_mem_Icc.1 hs).1 fun e => h₁ ?_,
      lt_of_mul_lt_mul_left hst (by positivity),
      lt_of_le_of_ne (two_pi_mul_mem_Icc.1 ht).2 fun e => h₂ ?_, congrArg planeCoord he⟩
    · rw [arcStart, e]
      exact hc
    · rw [arcFinish, ← e]
      exact he ▸ hc
  · have h0 : 0 < 2 * π := by positivity
    exact ⟨two_pi_mul_mem_Icc.2 ⟨hs.le, (hst.trans ht).le⟩,
      two_pi_mul_mem_Icc.2 ⟨(hs.trans hst).le, ht.le⟩, mul_lt_mul_of_pos_left hst h0,
      planeCoord.injective h⟩

/-- **The meeting points of two disjoint arcs** whose ends are no crossings, with periods one and
`2π`. -/
theorem arcMeet_eq_image {D : Diagram.PlaneDiagram n} {α β : Canon.DiagramArc n}
    (h₁ : D α.component (arcStart α) ∉ D.crossings ∧ D α.component (arcFinish α) ∉ D.crossings)
    (h₂ : D β.component (arcStart β) ∉ D.crossings ∧ D β.component (arcFinish β) ∉ D.crossings)
    (h : ∀ p, α.Contains p → ¬ β.Contains p) :
    D.arcMeet α.component (arcStart α) (arcFinish α) β.component (arcStart β) (arcFinish β) =
      scalePair '' (toPeriodOne D).mutualCrossings α β := by
  refine eq_image_scalePair fun s t => ⟨fun ⟨hs, ht, he⟩ => ?_, fun ⟨hs, ht, he⟩ => ?_⟩
  · have hc : D α.component (2 * π * s) ∈ D.crossings := D.mem_crossings he fun hst => by
      refine h (α.component, s) ⟨rfl, 0, by simpa using two_pi_mul_mem_Icc.1 hs⟩ ?_
      obtain ⟨hi, m, hm⟩ := sameParam_iff.2 hst
      refine ⟨hi, m, ?_⟩
      change t = s + m at hm
      change s + m ∈ _
      rw [← hm]
      exact two_pi_mul_mem_Icc.1 ht
    have hs' := two_pi_mul_mem_Icc.1 hs
    have ht' := two_pi_mul_mem_Icc.1 ht
    refine ⟨⟨lt_of_le_of_ne hs'.1 fun e => h₁.1 ?_, lt_of_le_of_ne hs'.2 fun e => h₁.2 ?_⟩,
      ⟨lt_of_le_of_ne ht'.1 fun e => h₂.1 ?_, lt_of_le_of_ne ht'.2 fun e => h₂.2 ?_⟩,
      congrArg planeCoord he⟩
    · rw [arcStart, e]
      exact hc
    · rw [arcFinish, ← e]
      exact hc
    · rw [arcStart, e]
      exact he ▸ hc
    · rw [arcFinish, ← e]
      exact he ▸ hc
  · exact ⟨two_pi_mul_mem_Icc.2 (Set.Ioo_subset_Icc_self hs),
      two_pi_mul_mem_Icc.2 (Set.Ioo_subset_Icc_self ht), planeCoord.injective he⟩

/-- The diagrams of period one with renumbered components: the parameters of an arc. -/
theorem contains_map_iff (e : Equiv.Perm (Fin n)) (α : Canon.DiagramArc n) (j : Fin n) (t : ℝ) :
    (α.map e).Contains (e j, t) ↔ α.Contains (j, t) :=
  and_congr_left fun _ => e.injective.eq_iff

/-- Renumbering the components of a diagram instead of those of the arcs in its disc. -/
theorem meetsDiscIn_map_iff {D : Diagram.PlaneDiagram n} {c : ℝ × ℝ} {r : ℝ}
    (e : Equiv.Perm (Fin n)) {arc : Fin k → Canon.DiagramArc n} :
    (toPeriodOne D).MeetsDiscIn c r (fun a => (arc a).map e) ↔
      (toPeriodOne (D.reindex e)).MeetsDiscIn c r arc := by
  have hall : ∀ {P : Fin n × ℝ → Prop}, (∀ p, P p) ↔ ∀ p : Fin n × ℝ, P (e p.1, p.2) :=
    fun {P} => ⟨fun h p => h _, fun h p => by simpa using h (e.symm p.1, p.2)⟩
  have hsame : ∀ (i j : Fin n) (s t : ℝ),
      Canon.SameParam (e i, s) (e j, t) ↔ Canon.SameParam (i, s) (j, t) := fun i j s t =>
    and_congr_left fun _ => e.injective.eq_iff
  refine and_congr_right fun hr => and_congr ?_ (and_congr ?_ ?_)
  · refine hall.trans (forall_congr' fun p => iff_congr Iff.rfl (exists_congr fun a => ?_))
    exact contains_map_iff e (arc a) p.1 p.2
  · refine forall_congr' fun a => forall_congr' fun b => hall.trans (forall_congr' fun p => ?_)
    exact imp_congr (contains_map_iff e (arc a) p.1 p.2)
      (imp_congr (contains_map_iff e (arc b) p.1 p.2) Iff.rfl)
  · refine forall_congr' fun a => and_congr Iff.rfl (forall₂_congr fun t _ => and_congr Iff.rfl ?_)
    refine hall.trans (forall_congr' fun p => imp_congr Iff.rfl ?_)
    exact hsame _ _ _ _

/-- The ends of the arcs are no crossings of the diagram. -/
def EndsClear (D : Diagram.PlaneDiagram n) (arc : Fin k → Canon.DiagramArc n) : Prop :=
  ∀ a, D (arc a).component (arcStart (arc a)) ∉ D.crossings ∧
    D (arc a).component (arcFinish (arc a)) ∉ D.crossings

/-- **A change inside a disc** of the proofs, with a renumbering `e` of the components, is an
official change inside a disc to the diagram with its components renumbered, where the arcs are
disjoint and their ends are crossings of neither diagram. -/
theorem isLocalChange_iff {D D' : Diagram.PlaneDiagram n} (e : Equiv.Perm (Fin n))
    {arc : Fin k → Canon.DiagramArc n} :
    Canon.PlaneDiagram.IsLocalChange (toPeriodOne D) (toPeriodOne D') e arc ↔
      (∃ c r, 0 < r ∧ ChangedInDisc D (D'.reindex e) c r
        (fun j u => ∃ a, OnArc (arc a).component (arcStart (arc a)) (arcFinish (arc a)) j u)
        fun j u => ∃ a, InArc (arc a).component (arcStart (arc a)) (arcFinish (arc a)) j u) ∧
      (∀ a b p, (arc a).Contains p → (arc b).Contains p → a = b) ∧
      EndsClear D arc ∧ EndsClear (D'.reindex e) arc := by
  have hq : ∀ t : ℝ, 2 * π * ((2 * π)⁻¹ * t) = t := mul_inv_cancel_left₀ (by positivity)
  have hout : (∀ p : Fin n × ℝ, (∀ a, ¬ (arc a).ContainsInterior p) →
      (toPeriodOne D').curve (e p.1) p.2 = (toPeriodOne D).curve p.1 p.2 ∧
        ((toPeriodOne D').IsOver (e p.1) p.2 ↔ (toPeriodOne D).IsOver p.1 p.2)) ↔
      ∀ j u, ¬ (∃ a, InArc (arc a).component (arcStart (arc a)) (arcFinish (arc a)) j u) →
        D'.reindex e j u = D j u ∧ ((D'.reindex e).IsOver j u ↔ D.IsOver j u) := by
    constructor
    · intro h j u hu
      have h₁ := h (j, (2 * π)⁻¹ * u) fun a ha => hu ⟨a, by
        have h₂ := (containsInterior_iff (arc a) j _).1 ha
        rwa [hq] at h₂⟩
      change planeCoord (D' (e j) (2 * π * ((2 * π)⁻¹ * u))) =
        planeCoord (D j (2 * π * ((2 * π)⁻¹ * u))) ∧ (D'.IsOver (e j) (2 * π * ((2 * π)⁻¹ * u)) ↔
          D.IsOver j (2 * π * ((2 * π)⁻¹ * u))) at h₁
      rw [hq] at h₁
      exact ⟨planeCoord.injective h₁.1, h₁.2⟩
    · intro h p hp
      obtain ⟨h₁, h₂⟩ := h p.1 (2 * π * p.2) fun ⟨a, ha⟩ =>
        hp a ((containsInterior_iff (arc a) p.1 p.2).2 ha)
      exact ⟨congrArg planeCoord h₁, h₂⟩
  constructor
  · rintro ⟨c, r, h₁, h₂, h₃⟩
    obtain ⟨hr, hD, hdis, hends⟩ := meetsDiscIn_iff.1 h₁
    obtain ⟨-, hD', -, hends'⟩ := meetsDiscIn_iff.1 ((meetsDiscIn_map_iff e).1 h₂)
    exact ⟨⟨_, r, hr, hout.1 h₃, hD, hD'⟩, hdis, hends, hends'⟩
  · rintro ⟨⟨c, r, hr, h, hD, hD'⟩, hdis, hends, hends'⟩
    refine ⟨planeCoord c, r, meetsDiscIn_iff.2 ⟨hr, ?_, hdis, hends⟩,
      (meetsDiscIn_map_iff e).2 (meetsDiscIn_iff.2 ⟨hr, ?_, hdis, hends'⟩), hout.2 h⟩
    · rwa [planeCoord.symm_apply_apply]
    · rwa [planeCoord.symm_apply_apply]

/-- An arc of period `2π`, shorter than the circle, read with period one. -/
def arcOf (i : Fin n) (a b : ℝ) (h : a < b) (h' : b < a + 2 * π) : Canon.DiagramArc n where
  component := i
  start := (2 * π)⁻¹ * a
  finish := (2 * π)⁻¹ * b
  start_lt := mul_lt_mul_of_pos_left h (by positivity)
  finish_lt := by
    have h₁ := mul_lt_mul_of_pos_left h' (by positivity : 0 < (2 * π)⁻¹)
    rwa [mul_add, inv_mul_cancel₀ (by positivity)] at h₁

/-- The beginning of an arc of period `2π` read with period one. -/
@[simp] theorem arcStart_arcOf (i : Fin n) (a b : ℝ) (h : a < b) (h' : b < a + 2 * π) :
    arcStart (arcOf i a b h h') = a :=
  mul_inv_cancel_left₀ (by positivity) a

/-- The end of an arc of period `2π` read with period one. -/
@[simp] theorem arcFinish_arcOf (i : Fin n) (a b : ℝ) (h : a < b) (h' : b < a + 2 * π) :
    arcFinish (arcOf i a b h h') = b :=
  mul_inv_cancel_left₀ (by positivity) b

/-- The component of an arc of period `2π` read with period one. -/
@[simp] theorem component_arcOf (i : Fin n) (a b : ℝ) (h : a < b) (h' : b < a + 2 * π) :
    (arcOf i a b h h').component = i := rfl

/-- A change inside a disc keeps the ends of disjoint arcs off the crossings. -/
theorem EndsClear.of_changedInDisc {D E : Diagram.PlaneDiagram n}
    {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {arc : Fin k → Canon.DiagramArc n}
    (hdis : ∀ a b p, (arc a).Contains p → (arc b).Contains p → a = b)
    (h : ChangedInDisc D E c r
      (fun j u => ∃ a, OnArc (arc a).component (arcStart (arc a)) (arcFinish (arc a)) j u)
      fun j u => ∃ a, InArc (arc a).component (arcStart (arc a)) (arcFinish (arc a)) j u)
    (hD : EndsClear D arc) : EndsClear E arc := by
  have hout : ∀ (a : Fin k) (t : ℝ), t = (arc a).start ∨ t = (arc a).finish →
      ¬ ∃ b, InArc (arc b).component (arcStart (arc b)) (arcFinish (arc b)) (arc a).component
        (2 * π * t) := by
    rintro a t ht ⟨b, hb⟩
    obtain rfl : a = b := by
      refine hdis a b ((arc a).component, t) ⟨rfl, 0, ?_⟩
        ((contains_iff _ _ _).2 (Diagram.PlaneDiagram.InArc.onArc hb))
      rcases ht with rfl | rfl
      · simpa using (arc a).start_lt.le
      · simpa using (arc a).start_lt.le
    rcases ht with rfl | rfl
    · exact Diagram.PlaneDiagram.not_inArc_left (arcFinish_lt (arc a)) hb
    · exact Diagram.PlaneDiagram.not_inArc_right (arcFinish_lt (arc a)) hb
  have key : ∀ (a : Fin k) (t : ℝ), t = (arc a).start ∨ t = (arc a).finish →
      D (arc a).component (2 * π * t) ∉ D.crossings →
        E (arc a).component (2 * π * t) ∉ E.crossings := fun a t ht hc => by
    rw [(h.1 _ _ (hout a t ht)).1, h.mem_crossings_iff fun hb => hout a t ht ((h.2.1.2 _ _).1 hb)]
    exact hc
  exact fun a => ⟨key a _ (.inl rfl) (hD a).1, key a _ (.inr rfl) (hD a).2⟩

end Published2.Links.PlaneDiagram
