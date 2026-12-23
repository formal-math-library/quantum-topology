import Canon.Bridge.Proofs.Diagram.Projection
import Canon.Diagram.PlaneMoves
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.MovieColumns
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.ElementaryExamples
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.RenumberedDrawing
import Canon.Other.Proofs.Lemmas.Knot.Drawing.Side
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.MoveTangle

/-!
# The crossings of a drawn link on the arcs in a round disc

A round disc meets a plane diagram in arcs.  When a link with this projection is drawn by a code,
each visit of a crossing over the disc is passed at one parameter of one arc, and the edges between
the visits on an arc are drawn over the disc.

## Main definitions

* `Published3.Links.DiscMove.MeetsInArcs`, `ChangedInArcs`: the arcs in which a disc meets a
  diagram; two diagrams that differ only on these arcs.
* `Published3.Links.DiscMove.PassesOver`: an arc passes over another one.
* `Published3.Links.DiscMove.PassedAt`: a visit is passed at a parameter of an arc.

## Main results

* `Published3.Links.DiscMove.PassedAt.edgeInside`, `PassedAt.of_isSide`: edges on an arc.
* `Published3.Links.DiscMove.MeetsInArcs.exists_crossing`: two points of the arcs with one image.
-/

noncomputable section

open Set Real
open scoped Manifold
open Canon (openRoundDisc roundDisc)
open Diagram (PlaneDiagram coordPairL)
open Diagram.PlaneDiagram (OnArc InArc)

namespace Published3.Links.DiscMove

variable {n : ℕ} {ι : Type*} {E E' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
  {A : ι → Fin n × ℝ × ℝ}

/-- The closed disc with centre `c` and radius `r` meets the diagram `E` exactly in the arcs `A`,
each given by its circle and the parameters of its ends: they are shorter than a full turn, have no
common points, and only their end points lie on the boundary circle. -/
structure MeetsInArcs (E : PlaneDiagram n) (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (A : ι → Fin n × ℝ × ℝ) : Prop where
  /-- The arcs are all that the disc contains, with only their end points on the circle. -/
  meetsDisc : E.MeetsDisc c r (fun j u => ∃ κ, OnArc (A κ).1 (A κ).2.1 (A κ).2.2 j u)
    fun j u => ∃ κ, InArc (A κ).1 (A κ).2.1 (A κ).2.2 j u
  /-- The arcs are shorter than a full turn. -/
  lt_turn : ∀ κ, (A κ).2.2 < (A κ).2.1 + 2 * π
  /-- The arcs are disjoint. -/
  eq_of_onArc : ∀ κ μ j u, OnArc (A κ).1 (A κ).2.1 (A κ).2.2 j u →
    OnArc (A μ).1 (A μ).2.1 (A μ).2.2 j u → κ = μ

/-- The diagrams `E` and `E'` differ only on the arcs `A`, which are all that the closed disc with
centre `c` and radius `r` contains of either of them. -/
structure ChangedInArcs (E E' : PlaneDiagram n) (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (A : ι → Fin n × ℝ × ℝ) : Prop where
  /-- The arcs of the first diagram. -/
  left : MeetsInArcs E c r A
  /-- The arcs of the second diagram. -/
  right : MeetsInArcs E' c r A
  /-- Off the open arcs the curves and the overcrossings are the same. -/
  same : ∀ j u, (¬ ∃ κ, InArc (A κ).1 (A κ).2.1 (A κ).2.2 j u) →
    E' j u = E j u ∧ (E'.IsOver j u ↔ E.IsOver j u)

/-- A change on arcs is a change in the disc, with the arcs described in any other way. -/
theorem ChangedInArcs.changedInDisc (h : ChangedInArcs E E' c r A) {C O : Fin n → ℝ → Prop}
    (hC : ∀ j u, (∃ κ, OnArc (A κ).1 (A κ).2.1 (A κ).2.2 j u) ↔ C j u)
    (hO : ∀ j u, (∃ κ, InArc (A κ).1 (A κ).2.1 (A κ).2.2 j u) ↔ O j u) :
    Diagram.PlaneDiagram.ChangedInDisc E E' c r C O := by
  obtain rfl := funext₂ fun j u => propext (hC j u)
  obtain rfl := funext₂ fun j u => propext (hO j u)
  exact ⟨h.same, h.left.meetsDisc, h.right.meetsDisc⟩

/-- The arc `κ` passes over another arc `μ` in the diagram `E`.  For `κ = μ` this only says that
some overcrossing lies on the arc. -/
def PassesOver (E : PlaneDiagram n) (A : ι → Fin n × ℝ × ℝ) (κ μ : ι) : Prop :=
  ∃ u ∈ Icc (A κ).2.1 (A κ).2.2, ∃ v ∈ Icc (A μ).2.1 (A μ).2.2,
    E (A κ).1 u = E (A μ).1 v ∧ E.IsOver (A κ).1 u

/-- A point of the plane lies in an open disc exactly if its pair of coordinates does. -/
theorem mem_openRoundDisc_iff (hr : 0 < r) {y : EuclideanSpace ℝ (Fin 2)} :
    coordPairL y ∈ openRoundDisc (coordPairL c) r ↔ y ∈ Metric.ball c r := by
  rw [Metric.mem_ball, EuclideanSpace.dist_eq, Real.sqrt_lt' hr, Fin.sum_univ_two]
  simp [openRoundDisc, Real.dist_eq, sq_abs]

/-- A point of the plane lies in the closure of an open disc exactly if its pair of coordinates
does. -/
theorem mem_closure_openRoundDisc_iff (hr : 0 < r) {y : EuclideanSpace ℝ (Fin 2)} :
    coordPairL y ∈ closure (openRoundDisc (coordPairL c) r) ↔ y ∈ Metric.closedBall c r := by
  rw [(Canon.closure_openRoundDisc_subset _ r).antisymm
    (Canon.roundDisc_subset_closure_openRoundDisc _ hr.ne'), Metric.mem_closedBall,
    EuclideanSpace.dist_eq, Real.sqrt_le_left hr.le, Fin.sum_univ_two]
  simp [roundDisc, Real.dist_eq, sq_abs]

namespace MeetsInArcs

variable (h : MeetsInArcs E c r A)
include h

/-- A parameter of a circle on an arc is, in one way, a translate of a parameter between the ends
of one arc. -/
theorem eq_of_mem {κ μ : ι} {u v : ℝ} (hu : u ∈ Icc (A κ).2.1 (A κ).2.2)
    (hv : v ∈ Icc (A μ).2.1 (A μ).2.2) (hs : Diagram.SameParam (A κ).1 (A μ).1 u v) :
    κ = μ ∧ u = v := by
  obtain ⟨hc, k, hk⟩ := hs
  obtain rfl : κ = μ := h.eq_of_onArc κ μ (A κ).1 u ⟨rfl, 0, by simpa using hu⟩
    ⟨hc, -k, by push_cast; rwa [show u + -k * (2 * π) = v by linarith]⟩
  refine ⟨rfl, ?_⟩
  have hp : (0 : ℝ) < 2 * π := by positivity
  have hlt := h.lt_turn κ
  have h₁ : ((-1 : ℤ) : ℝ) < k := by
    push_cast
    exact lt_of_mul_lt_mul_right (by linarith [hu.1, hv.2]) hp.le
  have h₂ : (k : ℝ) < ((1 : ℤ) : ℝ) := by
    push_cast
    exact lt_of_mul_lt_mul_right (by linarith [hu.2, hv.1]) hp.le
  rw [Int.cast_lt] at h₁ h₂
  obtain rfl : k = 0 := by omega
  simpa [sub_eq_zero] using hk

/-- A parameter between the ends of an arc is mapped into the open disc exactly if it is neither
end. -/
theorem mem_ball_iff {κ : ι} {u : ℝ} (hu : u ∈ Icc (A κ).2.1 (A κ).2.2) :
    E (A κ).1 u ∈ Metric.ball c r ↔ u ∈ Ioo (A κ).2.1 (A κ).2.2 := by
  rw [h.meetsDisc.2]
  constructor
  · rintro ⟨μ, hc, k, hk⟩
    obtain ⟨rfl, hk'⟩ := h.eq_of_mem (μ := μ) hu (Ioo_subset_Icc_self hk)
      ⟨hc, -k, by push_cast; ring⟩
    rwa [hk']
  · exact fun hu' => ⟨κ, rfl, 0, by simpa using hu'⟩

end MeetsInArcs

variable {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {D : Canon.LinkDiagram}
  {V : D.Drawing L.toPeriodOne}

/-- The visit `x` of a crossing is passed at the parameter `u` inside the arc `κ`. -/
def PassedAt (V : D.Drawing L.toPeriodOne) (A : ι → Fin n × ℝ × ℝ)
    (x : Fin D.numCrossings × Bool) (κ : ι) (u : ℝ) : Prop :=
  u ∈ Ioo (A κ).2.1 (A κ).2.2 ∧ Canon.SameParam (V.strand x) ((A κ).1, u / (2 * π))

/-- Points of the circles of period `2π`, read with period one. -/
theorem sameParam_div_iff {i j : Fin n} {u v : ℝ} :
    Canon.SameParam (i, u / (2 * π)) (j, v / (2 * π)) ↔ Diagram.SameParam i j u v := by
  have hp : (2 * π) ≠ 0 := by positivity
  refine and_congr_right fun _ => ⟨fun ⟨k, hk⟩ => ⟨-k, ?_⟩, fun ⟨k, hk⟩ => ⟨-k, ?_⟩⟩
  · have := congrArg (· * (2 * π)) hk
    simp only [div_mul_cancel₀ _ hp, add_mul] at this
    push_cast
    linarith
  · show v / (2 * π) = u / (2 * π) + ((-k : ℤ) : ℝ)
    rw [show v = u - k * (2 * π) by linarith, sub_div, mul_div_cancel_right₀ _ hp]
    push_cast
    ring

/-- A visit of a crossing over the open disc is passed inside one of the arcs. -/
theorem MeetsInArcs.exists_passedAt (h : MeetsInArcs E c r A) (hr : 0 < r)
    (hL : E.IsProjectionOf L) {x : Fin D.numCrossings × Bool}
    (hx : V.crossingPoint x.1 ∈ openRoundDisc (coordPairL c) r) : ∃ κ u, PassedAt V A x κ u := by
  have hs : coordPairL (E (V.strand x).1 (2 * π * (V.strand x).2)) = V.crossingPoint x.1 :=
    (Diagram.shadow_toPeriodOne hL _ _).symm.trans
      (V.shadow_eq_crossingPoint (v := x) ⟨rfl, 0, by simp⟩)
  rw [← hs, mem_openRoundDisc_iff hr] at hx
  obtain ⟨κ, hc, k, hk⟩ := (h.meetsDisc.2 _ _).1 hx
  refine ⟨κ, _, hk, hc, k, ?_⟩
  field_simp

namespace PassedAt

variable {x y z : Fin D.numCrossings × Bool} {κ μ : ι} {u v w : ℝ}

/-- Where a visit is passed, the diagram is at its crossing. -/
theorem apply_eq (hx : PassedAt V A x κ u) (hL : E.IsProjectionOf L) :
    coordPairL (E (A κ).1 u) = V.crossingPoint x.1 := by
  rw [← V.shadow_eq_crossingPoint hx.2, Diagram.shadow_toPeriodOne hL,
    mul_div_cancel₀ _ (by positivity)]

/-- At one parameter only one visit is passed. -/
theorem eq_visit (hx : PassedAt V A x κ u) (hy : PassedAt V A y κ u) : x = y :=
  V.eq_of_sameParam_strand hx.2 hy.2

variable (h : MeetsInArcs E c r A)
include h

/-- A visit is passed on one arc only, and only once. -/
theorem eq_place (hx : PassedAt V A x κ u) (hy : PassedAt V A x μ v) : κ = μ ∧ u = v :=
  h.eq_of_mem (Ioo_subset_Icc_self hx.1) (Ioo_subset_Icc_self hy.1)
    (sameParam_div_iff.1 (hx.2.symm.trans hy.2))

/-- The edge that leaves a visit towards another one on the same arc is drawn over the open
disc. -/
theorem edgeInside (hr : 0 < r) (hL : E.IsProjectionOf L) (hx : PassedAt V A x κ u)
    (hy : PassedAt V A y κ v) (hne : u ≠ v) :
    V.EdgeInside (x.1, D.sideSlot x (decide (u < v))) (openRoundDisc (coordPairL c) r) := by
  have hp : (0 : ℝ) < 2 * π := by positivity
  have hlt : u / (2 * π) < v / (2 * π) ↔ u < v := div_lt_div_iff_of_pos_right hp
  rw [← decide_eq_decide.2 hlt]
  refine V.edgeInside_sideSlot x hx.2 (fun e => hne ((div_left_inj' hp.ne').1 e))
    (V.isDoublePoint_of_sameParam hy.2) fun w hw => ?_
  have hw' : 2 * π * w ∈ Ioo (A κ).2.1 (A κ).2.2 := by
    rcases lt_or_gt_of_ne hne with e | e
    · rw [uIoo_of_lt (hlt.2 e), mem_Ioo, div_lt_iff₀ hp, lt_div_iff₀ hp] at hw
      exact ⟨by linarith [hx.1.1], by linarith [hy.1.2]⟩
    · rw [uIoo_of_gt (div_lt_div_of_pos_right e hp), mem_Ioo, div_lt_iff₀ hp, lt_div_iff₀ hp] at hw
      exact ⟨by linarith [hy.1.1], by linarith [hx.1.2]⟩
  rw [Diagram.shadow_toPeriodOne hL, mem_openRoundDisc_iff hr,
    h.mem_ball_iff (Ioo_subset_Icc_self hw')]
  exact hw'

/-- A side that joins a visit to another one over the open disc stays on the arc of the first: it
runs forwards exactly if the second is passed later. -/
theorem of_isSide (hr : 0 < r) (hL : E.IsProjectionOf L) (hx : PassedAt V A x κ u) {o : Bool}
    (hside : D.IsSide x y o)
    (hin : V.EdgeInside (x.1, D.sideSlot x o) (openRoundDisc (coordPairL c) r))
    (hy : V.crossingPoint y.1 ∈ openRoundDisc (coordPairL c) r) :
    ∃ v, PassedAt V A y κ v ∧ u ≠ v ∧ o = decide (u < v) := by
  have hp : (0 : ℝ) < 2 * π := by positivity
  have key : ∀ {x y : Fin D.numCrossings × Bool} {κ : ι} {u : ℝ}, PassedAt V A x κ u →
      D.IsSide x y true → V.EdgeInside (x.1, D.outSlot x.1 x.2) (openRoundDisc (coordPairL c) r) →
      V.crossingPoint y.1 ∈ openRoundDisc (coordPairL c) r → ∃ v, PassedAt V A y κ v ∧ u < v := by
    intro x y κ u hx hside hin hy
    obtain ⟨d', b', he, hcomp, δ, hδ, -, ⟨k, hk⟩, hgap⟩ := V.next x.1 x.2
    obtain rfl : (d', b') = y := by
      rw [← D.visitOfSlot_inSlot d' b', ← he]
      exact (congrArg D.visitOfSlot (Canon.LinkDiagram.isSide_iff.1 hside)).trans
        (D.visitOfSlot_inSlot y.1 y.2)
    obtain ⟨hc, m, hm⟩ := hx.2
    simp only at hc hm
    have hs : Canon.SameParam (V.strand (d', b')) ((A κ).1, (u + 2 * π * δ) / (2 * π)) :=
      ⟨hcomp.trans hc, k + m, by
        show (u + 2 * π * δ) / (2 * π) = _
        rw [add_div, hm, mul_div_cancel_left₀ _ hp.ne']
        push_cast
        linarith⟩
    have hlt : u < u + 2 * π * δ := lt_add_of_pos_right _ (by positivity)
    refine ⟨_, ⟨⟨hx.1.1.trans hlt, lt_of_not_ge fun hge => ?_⟩, hs⟩, hlt⟩
    have hend : ¬ E (A κ).1 (A κ).2.2 ∈ Metric.ball c r := fun hm => lt_irrefl _
      ((h.mem_ball_iff (right_mem_Icc.2 (hx.1.1.trans hx.1.2).le)).1 hm).2
    rcases hge.eq_or_lt with heq | hgt
    · refine hend ((mem_openRoundDisc_iff hr).1 ?_)
      rw [heq, ← mul_div_cancel₀ (u + 2 * π * δ) hp.ne', ← Diagram.shadow_toPeriodOne hL]
      exact (V.shadow_eq_crossingPoint hs).symm ▸ hy
    · refine hend ((mem_openRoundDisc_iff hr).1 ?_)
      rw [← mul_div_cancel₀ (A κ).2.2 hp.ne', ← Diagram.shadow_toPeriodOne hL]
      refine hin ((A κ).1, (A κ).2.2 / (2 * π)) (V.liesOn_outSlot.2
        ⟨hc.symm, ((A κ).2.2 - u) / (2 * π), div_pos (sub_pos.2 hx.1.2) hp, ⟨m, ?_⟩, ?_⟩)
      · show (A κ).2.2 / (2 * π) = (V.strand x).2 + _ + _
        rw [sub_div]
        linarith
      · rintro ε ⟨hε, hε'⟩
        rw [← hc]
        refine hgap _ ⟨by linarith, ?_⟩
        have : ((A κ).2.2 - u) / (2 * π) < δ := by
          rw [div_lt_iff₀ hp]
          linarith
        linarith
  cases o
  · obtain ⟨μ, v, hv⟩ := h.exists_passedAt hr hL hy
    have hside' : D.IsSide y x true := Canon.LinkDiagram.isSide_iff.2
      (by simpa using Canon.LinkDiagram.isSide_iff.1 hside)
    have hin' : V.EdgeInside (y.1, D.outSlot y.1 y.2) (openRoundDisc (coordPairL c) r) := by
      rw [← V.edgeInside_edge, show D.edge (y.1, D.outSlot y.1 y.2) = (x.1, D.inSlot x.1 x.2) from
        hside']
      exact hin
    obtain ⟨u', hu', hlt⟩ := key hv hside' hin' (hx.apply_eq hL ▸ (mem_openRoundDisc_iff hr).2
      ((h.mem_ball_iff (Ioo_subset_Icc_self hx.1)).2 hx.1))
    obtain ⟨rfl, rfl⟩ := hu'.eq_place h hx
    exact ⟨v, hv, hlt.ne', by simp [hlt.le]⟩
  · obtain ⟨v, hv, hlt⟩ := key hx hside hin hy
    exact ⟨v, hv, hlt.ne, by simp [hlt]⟩

end PassedAt

/-- A visit is the overcrossing of the diagram exactly if it is the upper one. -/
theorem PassedAt.isOver_iff {d : Fin D.numCrossings} {b : Bool} {κ : ι} {u : ℝ}
    (hL : E.IsProjectionOf L) (hx : PassedAt V A (d, b) κ u) :
    E.IsOver (A κ).1 u ↔ b = true := by
  have hp : (2 * π) ≠ 0 := by positivity
  let j : Fin n := (V.strand (d, !b)).1
  let t : ℝ := (V.strand (d, !b)).2
  have hy : Canon.SameParam (V.strand (d, !b)) (j, t) := ⟨rfl, 0, by simp [t]⟩
  have he : E (A κ).1 u = E j (2 * π * t) := Diagram.coordPairL_injective <|
    (hx.apply_eq hL).trans ((V.shadow_eq_crossingPoint hy).symm.trans
      (Diagram.shadow_toPeriodOne hL j t))
  have hne : ¬ Diagram.SameParam (A κ).1 j u (2 * π * t) := fun hs => by
    have hs' : Canon.SameParam ((A κ).1, u / (2 * π)) (j, t) := by
      rw [← mul_div_cancel_left₀ t hp]
      exact sameParam_div_iff.2 hs
    simpa using congrArg Prod.snd (V.eq_of_sameParam_strand (hx.2.trans hs') hy)
  have h₁ : L (A κ).1 u = L.toPeriodOne.curve (V.strand (d, b)).1 (V.strand (d, b)).2 := by
    rw [← V.curve_eq_strand hx.2, Knot.Link.toPeriodOne_curve, mul_div_cancel₀ _ hp]
  rw [hL.2 _ _ _ _ he hne, h₁]
  have hlt := V.higher d
  cases b
  · exact iff_of_false hlt.not_gt Bool.false_ne_true
  · exact iff_of_true hlt rfl

/-- Two different points of the arcs with one image are the two visits of a crossing over the
disc. -/
theorem MeetsInArcs.exists_crossing (h : MeetsInArcs E c r A) (hr : 0 < r)
    (hL : E.IsProjectionOf L)
    (hin : ∀ d, V.crossingPoint d ∈ closure (openRoundDisc (coordPairL c) r) →
      V.crossingPoint d ∈ openRoundDisc (coordPairL c) r)
    {κ μ : ι} {u v : ℝ} (hu : u ∈ Icc (A κ).2.1 (A κ).2.2) (hv : v ∈ Icc (A μ).2.1 (A μ).2.2)
    (he : E (A κ).1 u = E (A μ).1 v) (hne : ¬ (κ = μ ∧ u = v)) :
    ∃ d b, PassedAt V A (d, b) κ u ∧ PassedAt V A (d, !b) μ v := by
  have hp : (2 * π) ≠ 0 := by positivity
  have hsh : L.toPeriodOne.shadow (A κ).1 (u / (2 * π)) =
      L.toPeriodOne.shadow (A μ).1 (v / (2 * π)) := by
    rw [Diagram.shadow_eq_shadow_iff hL, mul_div_cancel₀ _ hp, mul_div_cancel₀ _ hp, he]
  have hz : L.toPeriodOne.curve (A κ).1 (u / (2 * π)) 2 ≠
      L.toPeriodOne.curve (A μ).1 (v / (2 * π)) 2 := fun hz => by
    refine hne (h.eq_of_mem hu hv ?_)
    obtain ⟨hc, k, hk⟩ := L.toPeriodOne.eq_imp (A κ).1 (A μ).1 (u / (2 * π)) (v / (2 * π)) (by
      have h₀ := congrArg Prod.fst hsh
      have h₁ := congrArg Prod.snd hsh
      ext l
      fin_cases l
      exacts [h₀, h₁, hz])
    exact sameParam_div_iff.1 ⟨hc, k, hk⟩
  have key : ∀ {κ μ : ι} {u v : ℝ} {x y : Fin D.numCrossings × Bool}, x.1 = y.1 →
      u ∈ Icc (A κ).2.1 (A κ).2.2 → v ∈ Icc (A μ).2.1 (A μ).2.2 →
      Canon.SameParam (V.strand x) ((A κ).1, u / (2 * π)) →
      Canon.SameParam (V.strand y) ((A μ).1, v / (2 * π)) →
      PassedAt V A x κ u ∧ PassedAt V A y μ v := by
    intro κ μ u v x y hxy hu hv hx hy
    have hmem : ∀ {κ : ι} {u : ℝ} {x : Fin D.numCrossings × Bool},
        u ∈ Icc (A κ).2.1 (A κ).2.2 → Canon.SameParam (V.strand x) ((A κ).1, u / (2 * π)) →
        PassedAt V A x κ u := by
      intro κ u x hu hx
      have hpt : coordPairL (E (A κ).1 u) = V.crossingPoint x.1 := by
        rw [← V.shadow_eq_crossingPoint hx, Diagram.shadow_toPeriodOne hL, mul_div_cancel₀ _ hp]
      refine ⟨(h.mem_ball_iff hu).1 ((mem_openRoundDisc_iff hr).1 (hpt ▸ hin _ (hpt ▸ ?_))), hx⟩
      rw [mem_closure_openRoundDisc_iff hr, h.meetsDisc.1]
      exact ⟨κ, rfl, 0, by simpa using hu⟩
    exact ⟨hmem hu hx, hmem hv hy⟩
  rcases lt_or_gt_of_ne hz with hlt | hlt
  · obtain ⟨d, hf, ht⟩ := V.exists_visits_of_lt hsh hlt
    exact ⟨d, false, key rfl hu hv hf ht⟩
  · obtain ⟨d, hf, ht⟩ := V.exists_visits_of_lt hsh.symm hlt
    exact ⟨d, true, key rfl hu hv ht hf⟩

end Published3.Links.DiscMove
