import Canon.Lemmas.Links3.Proofs.DiscMove.ArcSides

/-!
# Three layered arcs in a round disc

Three arcs in a round disc, each two of which visit one crossing of a drawn link, the earlier arc as
the upper strand, form a triangle in the sense of plane diagrams.

## Main definitions

* `Published3.Links.DiscMove.HasLayers`.

## Main results

* `Published3.Links.DiscMove.HasLayers.isTriangle`.
-/

noncomputable section

open Set Real Function
open scoped Manifold
open Canon (openRoundDisc)
open Diagram (PlaneDiagram coordPairL)

namespace Published3.Links.DiscMove

variable {n : ℕ} {ι : Type*} {E : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
  {A : ι → Fin n × ℝ × ℝ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {D : Canon.LinkDiagram} {V : D.Drawing L.toPeriodOne} {I : Finset (Fin D.numCrossings)}
  {S : Fin D.numCrossings × Fin 4 → Prop} {κ : Fin 3 → ι} {P : Fin 3 → Fin 3 → ℝ}

/-- The arcs `κ 0`, `κ 1`, `κ 2` are different, and each passes over the later ones at a crossing of
the drawing: the arcs `κ i` and `κ j` at the parameters `P i j` and `P j i`. -/
structure HasLayers (V : D.Drawing L.toPeriodOne) (A : ι → Fin n × ℝ × ℝ) (κ : Fin 3 → ι)
    (P : Fin 3 → Fin 3 → ℝ) : Prop where
  /-- The arcs are different. -/
  injective : Injective κ
  /-- Each arc passes over the later ones. -/
  passed : ∀ i j, i < j → ∃ d, PassedAt V A (d, true) (κ i) (P i j) ∧
    PassedAt V A (d, false) (κ j) (P j i)

namespace HasLayers

variable (hκ : HasLayers V A κ P)
include hκ

/-- Each two of the arcs visit a crossing. -/
theorem passed_of_ne {i j : Fin 3} (hij : i ≠ j) :
    ∃ d, PassedAt V A (d, decide (i < j)) (κ i) (P i j) ∧
      PassedAt V A (d, !decide (i < j)) (κ j) (P j i) := by
  rcases lt_or_gt_of_ne hij with h | h
  · simpa [h] using hκ.passed i j h
  · obtain ⟨d, h₁, h₂⟩ := hκ.passed j i h
    exact ⟨d, by simpa [h.not_gt] using h₂, by simpa [h.not_gt] using h₁⟩

variable (hs : HasSides V (openRoundDisc (coordPairL c) r) I S) (h : MeetsInArcs E c r A)
  (hr : 0 < r) (hL : E.IsProjectionOf L)
include hs h hr hL

/-- The arcs visit only crossings with each other. -/
theorem exists_other {i : Fin 3} {d : Fin D.numCrossings} {b : Bool} {u : ℝ}
    (hd : PassedAt V A (d, b) (κ i) u) :
    ∃ j, i ≠ j ∧ b = decide (i < j) ∧ u = P i j ∧ PassedAt V A (d, !b) (κ j) (P j i) := by
  have h3 : ∀ i : Fin 3, i ≠ i + 1 ∧ i ≠ i + 2 ∧ i + 1 ≠ i + 2 := by decide
  obtain ⟨h₁, h₂, h₁₂⟩ := h3 i
  obtain ⟨d₁, hp₁, hq₁⟩ := hκ.passed_of_ne h₁
  obtain ⟨d₂, hp₂, hq₂⟩ := hκ.passed_of_ne h₂
  have hne : (d₁, decide (i < i + 1)) ≠ (d₂, decide (i < i + 2)) := fun e => by
    obtain ⟨rfl, e'⟩ := Prod.mk_inj.1 e
    rw [e'] at hq₁
    exact h₁₂ (hκ.injective (hq₁.eq_place h hq₂).1)
  rcases hs.eq_or_eq h hr hL hp₁ hp₂ hd hne with e | e <;> obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 e
  · exact ⟨_, h₁, rfl, (hd.eq_place h hp₁).2, hq₁⟩
  · exact ⟨_, h₂, rfl, (hd.eq_place h hp₂).2, hq₂⟩

/-- The arcs have no double points. -/
theorem arcSelfMeet_eq_empty (i : Fin 3) :
    E.arcSelfMeet (A (κ i)).1 (A (κ i)).2.1 (A (κ i)).2.2 = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp => ?_
  obtain ⟨-, d, b, h₁, h₂⟩ := (hs.mem_arcSelfMeet_iff h hr hL).1 hp
  obtain ⟨j, hj, -, -, h₃⟩ := hκ.exists_other hs h hr hL h₁
  exact hj (hκ.injective (h₂.eq_place h h₃).1)

/-- Two of the arcs meet once. -/
theorem arcMeet_eq_singleton {i j : Fin 3} (hij : i ≠ j) :
    E.arcMeet (A (κ i)).1 (A (κ i)).2.1 (A (κ i)).2.2 (A (κ j)).1 (A (κ j)).2.1 (A (κ j)).2.2 =
      {(P i j, P j i)} := by
  ext ⟨p, q⟩
  rw [hs.mem_arcMeet_iff h hr hL (hκ.injective.ne hij), mem_singleton_iff, Prod.mk_inj]
  constructor
  · rintro ⟨d, b, h₁, h₂⟩
    obtain ⟨k, hk, -, hp, h₃⟩ := hκ.exists_other hs h hr hL h₁
    obtain ⟨e, hq⟩ := h₂.eq_place h h₃
    obtain rfl := hκ.injective e
    exact ⟨hp, hq⟩
  · rintro ⟨rfl, rfl⟩
    obtain ⟨d, h₁, h₂⟩ := hκ.passed_of_ne hij
    exact ⟨d, _, h₁, h₂⟩

/-- If there are no other arcs in the disc, it contains a triangle. -/
theorem isTriangle (hsurj : Surjective κ) :
    E.IsTriangle c r (A (κ 0)).1 (A (κ 1)).1 (A (κ 2)).1 (A (κ 0)).2.1 (A (κ 0)).2.2 (A (κ 1)).2.1
      (A (κ 1)).2.2 (A (κ 2)).2.1 (A (κ 2)).2.2 (P 0 1, P 1 0) (P 0 2, P 2 0) (P 1 2, P 2 1) := by
  have hiff : ∀ p : ι → Prop, (∃ μ, p μ) ↔ p (κ 0) ∨ p (κ 1) ∨ p (κ 2) := fun p => by
    rw [hsurj.exists]
    simp [Fin.exists_fin_succ]
  have hover : ∀ i j, i < j → E.IsOver (A (κ i)).1 (P i j) := fun i j hij => by
    obtain ⟨d, h₁, -⟩ := hκ.passed i j hij
    exact (h₁.isOver_iff hL).2 rfl
  exact ⟨⟨fun l u => (h.meetsDisc.1 l u).trans (hiff _), fun l u => (h.meetsDisc.2 l u).trans
    (hiff _)⟩, hκ.arcSelfMeet_eq_empty hs h hr hL 0, hκ.arcSelfMeet_eq_empty hs h hr hL 1,
    hκ.arcSelfMeet_eq_empty hs h hr hL 2, hκ.arcMeet_eq_singleton hs h hr hL (by decide),
    hκ.arcMeet_eq_singleton hs h hr hL (by decide), hκ.arcMeet_eq_singleton hs h hr hL (by decide),
    hover 0 1 (by decide), hover 0 2 (by decide), hover 1 2 (by decide)⟩

end HasLayers

end Published3.Links.DiscMove
