import Canon.Lemmas.Links3.Proofs.DiscMove.ArcSides

/-!
# Drawn moves of the first and second type

If two plane diagrams differ only on arcs in a round disc, each of which passes a crossing of the
second diagram, then a drawn Reidemeister move of the first type over the disc adds a kink, and one
of the second type pushes one arc over another.

## Main results

* `Published3.Links.DiscMove.exists_addsKink`, `Published3.Links.DiscMove.exists_addsBigon`.
-/

noncomputable section

open Set Real
open scoped Manifold
open Canon (openRoundDisc)
open Canon.LinkHomology (ReidemeisterMove ReidemeisterOneData ReidemeisterTwoData)
open Diagram (PlaneDiagram coordPairL)

namespace Published3.Links.DiscMove

variable {n : ℕ} {ι : Type*} {E E' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
  {A : ι → Fin n × ℝ × ℝ} {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {D D' : Canon.LinkDiagram} {V : D.Drawing L.toPeriodOne} {V' : D'.Drawing L'.toPeriodOne}

/-- Arcs without crossings of the move have no double points. -/
theorem arcSelfMeet_eq_empty {S : Fin D.numCrossings × Fin 4 → Prop}
    (hs : HasSides V (openRoundDisc (coordPairL c) r) ∅ S) (h : MeetsInArcs E c r A)
    (hr : 0 < r) (hL : E.IsProjectionOf L) (κ : ι) :
    E.arcSelfMeet (A κ).1 (A κ).2.1 (A κ).2.2 = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp => ?_
  obtain ⟨-, d, b, h₁, -⟩ := (hs.mem_arcSelfMeet_iff h hr hL).1 hp
  exact Finset.notMem_empty _ (hs.mem_of_passedAt h hr hL h₁)

/-- Arcs without crossings of the move do not meet. -/
theorem arcMeet_eq_empty {S : Fin D.numCrossings × Fin 4 → Prop}
    (hs : HasSides V (openRoundDisc (coordPairL c) r) ∅ S) (h : MeetsInArcs E c r A)
    (hr : 0 < r) (hL : E.IsProjectionOf L) {κ μ : ι} (hne : κ ≠ μ) :
    E.arcMeet (A κ).1 (A κ).2.1 (A κ).2.2 (A μ).1 (A μ).2.1 (A μ).2.2 = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp => ?_
  obtain ⟨d, b, h₁, -⟩ := (hs.mem_arcMeet_iff h hr hL hne).1 hp
  exact Finset.notMem_empty _ (hs.mem_of_passedAt h hr hL h₁)

/-- The visit at a slot is the upper one at the odd slots. -/
theorem visitOfSlot_eq (D : Canon.LinkDiagram) (x : Fin D.numCrossings × Fin 4) :
    D.visitOfSlot x = (x.1, decide ((x.2 : ℕ) % 2 = 1)) := by
  obtain ⟨i, k⟩ := x
  fin_cases k <;> simp [Canon.LinkDiagram.visitOfSlot]

variable (h : ChangedInArcs E E' c r A) (hr : 0 < r) (hL : E.IsProjectionOf L)
  (hL' : E'.IsProjectionOf L')
  (hno : ∀ κ, ∃ u ∈ Icc (A κ).2.1 (A κ).2.2, E' (A κ).1 u ∈ E'.crossings)
include h hr hL hL' hno

/-- A drawn move of the first type adds a kink. -/
theorem exists_addsKink {M : ReidemeisterOneData D D'}
    (hm : (ReidemeisterMove.one M).IsDrawnOver V V' (openRoundDisc (coordPairL c) r)) :
    ∃ i a b s t, E.AddsKink E' c r i a b s t := by
  have hs := hasSides_old hm
  have hs' := hasSides_new hm
  have hI : ∀ d, d ∈ (ReidemeisterMove.one M).innerNew ↔ d = M.crossing := fun d =>
    Finset.mem_singleton
  have hk : D'.edge (M.crossing, M.s) = (M.crossing, M.s + 1) := M.isKink
  have hS : (ReidemeisterMove.one M).IsNewSide (M.crossing, M.s) := by
    simp [ReidemeisterMove.IsNewSide, ReidemeisterMove.newSides]
  obtain ⟨b₀, hb₀, hb₁⟩ : ∃ b₀, D'.visitOfSlot (M.crossing, M.s) = (M.crossing, b₀) ∧
      D'.visitOfSlot (D'.edge (M.crossing, M.s)) = (M.crossing, !b₀) := by
    have hpar : ∀ s : Fin 4,
        decide (((s + 1 : Fin 4) : ℕ) % 2 = 1) = !decide ((s : ℕ) % 2 = 1) := by decide
    refine ⟨_, visitOfSlot_eq _ _, ?_⟩
    rw [hk, visitOfSlot_eq]
    exact congrArg _ (hpar M.s)
  obtain ⟨κ, u, hu⟩ := h.right.exists_passedAt hr hL' (x := (M.crossing, b₀))
    (hs'.mem _ ((hI _).2 rfl))
  obtain ⟨v, hv, huv, -⟩ := hs'.exists_end h.right hr hL' (hb₀ ▸ hu) hS
    (by rw [hk]; exact (hI _).2 rfl)
  rw [hb₁] at hv
  have hvis : ∀ {b μ w}, PassedAt V' A (M.crossing, b) μ w →
      μ = κ ∧ w = if b = b₀ then u else v := by
    intro b μ w hw
    by_cases hb : b = b₀
    · subst hb
      simpa using hw.eq_place h.right hu
    · obtain rfl : b = !b₀ := by cases b <;> cases b₀ <;> simp_all
      simpa using hw.eq_place h.right hv
  have hall : ∀ μ, μ = κ := fun μ => by
    obtain ⟨w, hw, hc⟩ := hno μ
    obtain ⟨d, b, -, -, h₁, -⟩ := hs'.exists_passedAt h.right hr hL' hw hc
    obtain rfl := (hI _).1 (hs'.mem_of_passedAt h.right hr hL' h₁)
    exact (hvis h₁).1
  refine ⟨(A κ).1, (A κ).2.1, (A κ).2.2, min u v, max u v, h.changedInDisc
    (fun j w => ⟨fun ⟨μ, hμ⟩ => hall μ ▸ hμ, fun hκ => ⟨κ, hκ⟩⟩)
    (fun j w => ⟨fun ⟨μ, hμ⟩ => hall μ ▸ hμ, fun hκ => ⟨κ, hκ⟩⟩),
    arcSelfMeet_eq_empty hs h.left hr hL κ, ?_⟩
  ext ⟨p, q⟩
  rw [hs'.mem_arcSelfMeet_iff h.right hr hL', mem_singleton_iff, Prod.mk_inj]
  constructor
  · rintro ⟨hlt, d, b, h₁, h₂⟩
    obtain rfl := (hI _).1 (hs'.mem_of_passedAt h.right hr hL' h₁)
    obtain ⟨-, rfl⟩ := hvis h₁
    obtain ⟨-, rfl⟩ := hvis h₂
    by_cases hb : b = b₀
    · simp only [hb, if_true, Bool.not_ne_self, if_false] at hlt ⊢
      simp [hlt.le]
    · have hb' : (!b) = b₀ := by cases b <;> cases b₀ <;> simp_all
      simp only [hb, hb', if_true, if_false] at hlt ⊢
      simp [hlt.le]
  · rintro ⟨rfl, rfl⟩
    refine ⟨min_lt_max.2 huv, M.crossing, ?_⟩
    rcases lt_or_gt_of_ne huv with hlt | hlt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le]
      exact ⟨b₀, hu, hv⟩
    · rw [min_eq_right hlt.le, max_eq_left hlt.le]
      exact ⟨!b₀, hv, by rwa [Bool.not_not]⟩

/-- A drawn move of the second type pushes one arc over another. -/
theorem exists_addsBigon {M : ReidemeisterTwoData D D'}
    (hm : (ReidemeisterMove.two M).IsDrawnOver V V' (openRoundDisc (coordPairL c) r)) :
    ∃ i j a b a' b' p q, E.AddsBigon E' c r i j a b a' b' p q := by
  have hs := hasSides_old hm
  have hs' := hasSides_new hm
  let cr : Bool → Fin D'.numCrossings := fun k => bif k then M.crossingB else M.crossingA
  have hI : ∀ d, d ∈ (ReidemeisterMove.two M).innerNew ↔ ∃ k, d = cr k := fun d => by
    simp [ReidemeisterMove.innerNew, cr, Bool.exists_bool]
  have hcr : Function.Injective cr := Bool.injective_iff.2 M.isBigon.1
  have hpar : ∀ s t : Fin 4, (s : ℕ) % 2 = 0 → (s : ℕ) % 2 = (t : ℕ) % 2 →
      ¬ (s : ℕ) % 2 = 1 ∧ ((s + 3 : Fin 4) : ℕ) % 2 = 1 ∧ ¬ (t : ℕ) % 2 = 1 ∧
        ((t + 1 : Fin 4) : ℕ) % 2 = 1 := by decide
  obtain ⟨p₁, p₂, p₃, p₄⟩ := hpar _ _ M.s_even M.isBigon.2.2.2
  have key : ∀ b : Bool, ∃ x, (ReidemeisterMove.two M).IsNewSide x ∧
      D'.visitOfSlot x = (cr false, b) ∧ D'.visitOfSlot (D'.edge x) = (cr true, b) := by
    rintro (_ | _)
    · refine ⟨_, (M.isNewSide_iff _).2 (.inl rfl), ?_, ?_⟩
      · simp [visitOfSlot_eq, p₁, cr]
      · simp [M.edge_s, visitOfSlot_eq, p₃, cr]
    · refine ⟨_, (M.isNewSide_iff _).2 (.inr (.inl rfl)), ?_, ?_⟩
      · simp [visitOfSlot_eq, p₂, cr]
      · simp [M.edge_s_add_three, visitOfSlot_eq, p₄, cr]
  have key' : ∀ b : Bool, ∃ (κ : ι) (w : Bool → ℝ),
      (∀ k, PassedAt V' A (cr k, b) κ (w k)) ∧ w false ≠ w true := by
    intro b
    obtain ⟨x, hx, h₁, h₂⟩ := key b
    obtain ⟨κ, u, hu⟩ := h.right.exists_passedAt hr hL' (x := (cr false, b))
      (hs'.mem _ ((hI _).2 ⟨false, rfl⟩))
    obtain ⟨v, hv, huv, -⟩ := hs'.exists_end h.right hr hL' (h₁ ▸ hu) hx
      ((hI _).2 ⟨true, congrArg Prod.fst h₂⟩)
    exact ⟨κ, fun k => bif k then v else u, fun k => by cases k; exacts [hu, h₂ ▸ hv], huv⟩
  choose κ w hw hne using key'
  have hvis : ∀ {d b μ z}, PassedAt V' A (d, b) μ z → ∃ k, d = cr k ∧ μ = κ b ∧ z = w b k := by
    intro d b μ z hz
    obtain ⟨k, rfl⟩ := (hI _).1 (hs'.mem_of_passedAt h.right hr hL' hz)
    exact ⟨k, rfl, hz.eq_place h.right (hw b k)⟩
  have hκ : κ true ≠ κ false := fun e => by
    have := hs'.eq_or_eq h.right hr hL' (hw true false) (hw true true) (e ▸ hw false false)
      (by simp [hcr.eq_iff])
    simp at this
  have hself : ∀ b, E'.arcSelfMeet (A (κ b)).1 (A (κ b)).2.1 (A (κ b)).2.2 = ∅ := by
    refine fun b => eq_empty_of_forall_notMem fun p hp => ?_
    obtain ⟨-, d, b', h₁, h₂⟩ := (hs'.mem_arcSelfMeet_iff h.right hr hL').1 hp
    obtain ⟨-, -, e₁, -⟩ := hvis h₁
    obtain ⟨-, -, e₂, -⟩ := hvis h₂
    have e := e₁.symm.trans e₂
    cases b'
    exacts [hκ e.symm, hκ e]
  have hall : ∀ μ, μ = κ true ∨ μ = κ false := fun μ => by
    obtain ⟨u, hu, hc⟩ := hno μ
    obtain ⟨d, b, -, -, h₁, -⟩ := hs'.exists_passedAt h.right hr hL' hu hc
    obtain ⟨-, -, rfl, -⟩ := hvis h₁
    cases b
    exacts [.inr rfl, .inl rfl]
  obtain ⟨k, hk⟩ : ∃ k, w true k < w true (!k) := by
    rcases lt_or_gt_of_ne (hne true) with e | e
    exacts [⟨false, e⟩, ⟨true, e⟩]
  refine ⟨(A (κ true)).1, (A (κ false)).1, (A (κ true)).2.1, (A (κ true)).2.2, (A (κ false)).2.1,
    (A (κ false)).2.2, (w true k, w false k), (w true !k, w false !k), h.changedInDisc
      (fun j u => ⟨?_, ?_⟩) (fun j u => ⟨?_, ?_⟩), arcSelfMeet_eq_empty hs h.left hr hL _,
    arcSelfMeet_eq_empty hs h.left hr hL _, arcMeet_eq_empty hs h.left hr hL hκ, hself true,
    hself false, ?_, hk, ((hw true k).isOver_iff hL').2 rfl, ((hw true !k).isOver_iff hL').2 rfl⟩
  · rintro ⟨μ, hμ⟩
    rcases hall μ with rfl | rfl
    exacts [.inl hμ, .inr hμ]
  · exact fun hj => hj.elim (fun hj => ⟨_, hj⟩) fun hj => ⟨_, hj⟩
  · rintro ⟨μ, hμ⟩
    rcases hall μ with rfl | rfl
    exacts [.inl hμ, .inr hμ]
  · exact fun hj => hj.elim (fun hj => ⟨_, hj⟩) fun hj => ⟨_, hj⟩
  · ext ⟨p, q⟩
    rw [hs'.mem_arcMeet_iff h.right hr hL' hκ]
    constructor
    · rintro ⟨d, b, h₁, h₂⟩
      obtain ⟨l, rfl, e, rfl⟩ := hvis h₁
      cases b
      · exact absurd e hκ
      obtain ⟨l', e', -, rfl⟩ := hvis h₂
      obtain rfl := hcr e'
      by_cases hl : l = k
      · exact .inl (hl ▸ rfl)
      · obtain rfl : l = !k := by cases l <;> cases k <;> simp_all
        exact .inr rfl
    · rintro (e | e)
      · obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 e
        exact ⟨cr k, true, hw true k, hw false k⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 e
        exact ⟨cr !k, true, hw true _, hw false _⟩

end Published3.Links.DiscMove
