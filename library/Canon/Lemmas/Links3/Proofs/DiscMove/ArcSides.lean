import Canon.Lemmas.Links3.Proofs.DiscMove.DiscArcs
import Canon.Lemmas.Links3.Proofs.DiscMove.MoveSides

/-!
# The sides of a drawn move on the arcs in its disc

The sides of a drawn Reidemeister move over a round disc join visits on one arc, and an arc passes
at most two visits.  So the double points of the arcs are read off the crossings of the move.

## Main results

* `Published3.Links.DiscMove.HasSides.eq_or_eq`, `HasSides.exists_end`.
* `Published3.Links.DiscMove.HasSides.mem_arcSelfMeet_iff`, `HasSides.mem_arcMeet_iff`.
-/

noncomputable section

open Set Real
open scoped Manifold
open Canon (openRoundDisc)
open Diagram (PlaneDiagram coordPairL)

namespace Published3.Links.DiscMove

variable {n : ℕ} {ι : Type*} {E : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
  {A : ι → Fin n × ℝ × ℝ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {D : Canon.LinkDiagram} {V : D.Drawing L.toPeriodOne} {I : Finset (Fin D.numCrossings)}
  {S : Fin D.numCrossings × Fin 4 → Prop}

namespace HasSides

variable (hs : HasSides V (openRoundDisc (coordPairL c) r) I S) (h : MeetsInArcs E c r A)
  (hr : 0 < r) (hL : E.IsProjectionOf L)
include hs h hr hL

/-- A visit passed inside an arc is one of a crossing of the move. -/
theorem mem_of_passedAt {x : Fin D.numCrossings × Bool} {κ : ι} {u : ℝ}
    (hx : PassedAt V A x κ u) : x.1 ∈ I := by
  refine hs.mem_of_closure _ (subset_closure ?_)
  rw [← hx.apply_eq hL, mem_openRoundDisc_iff hr, h.mem_ball_iff (Ioo_subset_Icc_self hx.1)]
  exact hx.1

/-- The slot at which a visit is left towards another one on its arc is the end of a side. -/
theorem side_of_passedAt {x y : Fin D.numCrossings × Bool} {κ : ι} {u v : ℝ}
    (hx : PassedAt V A x κ u) (hy : PassedAt V A y κ v) (hne : u ≠ v) :
    S (x.1, D.sideSlot x (decide (u < v))) :=
  hs.of_inside _ (hs.mem_of_passedAt h hr hL hx) fun p hp =>
    subset_closure (hx.edgeInside h hr hL hy hne p hp)

/-- An arc passes at most two visits. -/
theorem eq_or_eq {x y z : Fin D.numCrossings × Bool} {κ : ι} {u v w : ℝ}
    (hx : PassedAt V A x κ u) (hy : PassedAt V A y κ v) (hz : PassedAt V A z κ w) (hxy : x ≠ y) :
    z = x ∨ z = y := by
  have middle : ∀ {x y z : Fin D.numCrossings × Bool} {u v w : ℝ}, PassedAt V A x κ u →
      PassedAt V A y κ v → PassedAt V A z κ w → u < v → v < w → False := by
    intro x y z u v w hx hy hz huv hvw
    have h₁ := hs.side_of_passedAt h hr hL hy hx huv.ne'
    have h₂ := hs.side_of_passedAt h hr hL hy hz hvw.ne
    rw [decide_eq_false huv.not_gt] at h₁
    rw [decide_eq_true hvw] at h₂
    refine hs.not_opposite _ h₂ ?_
    rwa [Canon.UnorientedDiagram.opposite, D.sideSlot_add_two y true]
  by_contra! hne
  have h₁ : u ≠ v := fun e => hxy (hx.eq_visit (e ▸ hy))
  have h₂ : w ≠ u := fun e => hne.1 (hz.eq_visit (e ▸ hx))
  have h₃ : w ≠ v := fun e => hne.2 (hz.eq_visit (e ▸ hy))
  rcases lt_or_gt_of_ne h₁ with e₁ | e₁ <;> rcases lt_or_gt_of_ne h₂ with e₂ | e₂ <;>
    rcases lt_or_gt_of_ne h₃ with e₃ | e₃
  exacts [middle hz hx hy e₂ e₁, (e₁.trans (e₃.trans e₂)).false, middle hx hz hy e₂ e₃,
    middle hx hy hz e₁ e₃, middle hz hy hx e₃ e₁, middle hy hz hx e₃ e₂,
    (e₁.trans (e₂.trans e₃)).false, middle hy hx hz e₁ e₂]

/-- A side that starts at a visit on an arc ends at another visit on the arc, which is passed
later exactly if the slot is outgoing. -/
theorem exists_end {x : Fin D.numCrossings × Fin 4} {κ : ι} {u : ℝ}
    (hx : PassedAt V A (D.visitOfSlot x) κ u) (hS : S x) (hin : (D.edge x).1 ∈ I) :
    ∃ v, PassedAt V A (D.visitOfSlot (D.edge x)) κ v ∧ u ≠ v ∧
      D.isOutgoing x = decide (u < v) := by
  have hslot : ∀ y : Fin D.numCrossings × Fin 4,
      (y.1, D.sideSlot (D.visitOfSlot y) (D.isOutgoing y)) = y := fun y => by
    cases ho : D.isOutgoing y
    · exact D.inSlot_visitOfSlot ho
    · exact D.outSlot_visitOfSlot ho
  refine hx.of_isSide h hr hL (o := D.isOutgoing x) ?_ ?_ (hs.mem _ hin)
  · show D.edge (x.1, D.sideSlot (D.visitOfSlot x) (D.isOutgoing x)) = _
    rw [hslot x]
    conv_lhs => rw [← hslot (D.edge x), D.isOutgoing_edge]
    rfl
  · show V.EdgeInside (x.1, D.sideSlot (D.visitOfSlot x) (D.isOutgoing x)) _
    rw [hslot x]
    exact hs.inside x hS

/-- A point of an arc at a crossing of the diagram is where a visit is passed, and the other visit
is passed on an arc too. -/
theorem exists_passedAt {κ : ι} {u : ℝ} (hu : u ∈ Icc (A κ).2.1 (A κ).2.2)
    (hc : E (A κ).1 u ∈ E.crossings) :
    ∃ d b μ v, PassedAt V A (d, b) κ u ∧ PassedAt V A (d, !b) μ v := by
  obtain ⟨j, t, he, hne⟩ : ∃ j t, E (A κ).1 u = E j t ∧ ¬ Diagram.SameParam (A κ).1 j u t := by
    obtain ⟨i, j, s, t, hi, hj, hne⟩ := hc
    by_cases hsame : Diagram.SameParam (A κ).1 i u s
    · exact ⟨j, t, hj.symm, fun h' => hne (hsame.symm.trans h')⟩
    · exact ⟨i, s, hi.symm, hsame⟩
  obtain ⟨μ, rfl, k, hk⟩ := (h.meetsDisc.1 j t).1 (he ▸ (h.meetsDisc.1 _ u).2
    ⟨κ, rfl, 0, by simpa using hu⟩)
  obtain ⟨d, b, h₁, h₂⟩ := h.exists_crossing hr hL (fun d hd => hs.mem d (hs.mem_of_closure d hd))
    hu hk (he.trans ((E.periodic _).int_mul k t).symm) fun ⟨e, e'⟩ => hne ⟨by rw [e], k, by
      rw [e']
      ring⟩
  exact ⟨d, b, μ, _, h₁, h₂⟩

/-- The double points of an arc are the crossings that it visits twice. -/
theorem mem_arcSelfMeet_iff {κ : ι} {p : ℝ × ℝ} :
    p ∈ E.arcSelfMeet (A κ).1 (A κ).2.1 (A κ).2.2 ↔
      p.1 < p.2 ∧ ∃ d b, PassedAt V A (d, b) κ p.1 ∧ PassedAt V A (d, !b) κ p.2 := by
  constructor
  · rintro ⟨h₁, h₂, hlt, he⟩
    exact ⟨hlt, h.exists_crossing hr hL (fun d hd => hs.mem d (hs.mem_of_closure d hd)) h₁ h₂ he
      fun e => hlt.ne e.2⟩
  · rintro ⟨hlt, d, b, h₁, h₂⟩
    exact ⟨Ioo_subset_Icc_self h₁.1, Ioo_subset_Icc_self h₂.1, hlt,
      Diagram.coordPairL_injective ((h₁.apply_eq hL).trans (h₂.apply_eq hL).symm)⟩

/-- The common points of two arcs are the crossings that both visit. -/
theorem mem_arcMeet_iff {κ μ : ι} (hne : κ ≠ μ) {p : ℝ × ℝ} :
    p ∈ E.arcMeet (A κ).1 (A κ).2.1 (A κ).2.2 (A μ).1 (A μ).2.1 (A μ).2.2 ↔
      ∃ d b, PassedAt V A (d, b) κ p.1 ∧ PassedAt V A (d, !b) μ p.2 := by
  constructor
  · rintro ⟨h₁, h₂, he⟩
    exact h.exists_crossing hr hL (fun d hd => hs.mem d (hs.mem_of_closure d hd)) h₁ h₂ he
      fun e => hne e.1
  · rintro ⟨d, b, h₁, h₂⟩
    exact ⟨Ioo_subset_Icc_self h₁.1, Ioo_subset_Icc_self h₂.1,
      Diagram.coordPairL_injective ((h₁.apply_eq hL).trans (h₂.apply_eq hL).symm)⟩

end HasSides

end Published3.Links.DiscMove
