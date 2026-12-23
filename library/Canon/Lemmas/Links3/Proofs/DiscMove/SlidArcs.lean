import Canon.Bridge.Proofs.Knot.Movie.MoveRelations
import Canon.Lemmas.Links3.Proofs.DiscMove.TriangleLayers
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.MoveWindows

/-!
# Drawn moves of the third type

If two plane diagrams differ only on arcs in a round disc, each of which passes a crossing of the
second diagram, and no two arcs change places, then a drawn Reidemeister move of the third type over
the disc moves a strand across a crossing.

## Main results

* `Published3.Links.DiscMove.exists_slidesTriangle`.
-/

noncomputable section

open Set Real Function
open scoped Manifold
open Canon (openRoundDisc)
open Canon.LinkHomology (ReidemeisterMove)
open Diagram (PlaneDiagram coordPairL)

namespace Published3.Links.DiscMove

variable {n : ℕ} {ι : Type*} {E E' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
  {A : ι → Fin n × ℝ × ℝ} {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {D D' : Canon.LinkDiagram} {V : D.Drawing L.toPeriodOne} {V' : D'.Drawing L'.toPeriodOne}
  {κ κ' : Fin 3 → ι} {P P' : Fin 3 → Fin 3 → ℝ}

/-- An upper layer passes over the later ones. -/
theorem HasLayers.passesOver (hκ : HasLayers V A κ P) (hL : E.IsProjectionOf L) {i j : Fin 3}
    (hij : i < j) : PassesOver E A (κ i) (κ j) := by
  obtain ⟨d, h₁, h₂⟩ := hκ.passed i j hij
  exact ⟨_, Ioo_subset_Icc_self h₁.1, _, Ioo_subset_Icc_self h₂.1,
    Diagram.coordPairL_injective ((h₁.apply_eq hL).trans (h₂.apply_eq hL).symm),
    (h₁.isOver_iff hL).2 rfl⟩

/-- If no two arcs change places, the layers before and after a move are the same arcs. -/
theorem HasLayers.eq_of_passesOver (hκ : HasLayers V A κ P) (hκ' : HasLayers V' A κ' P')
    (hL : E.IsProjectionOf L) (hL' : E'.IsProjectionOf L') (hsurj : Surjective κ)
    (hkeep : ∀ μ ν, μ ≠ ν → PassesOver E A μ ν → ¬ PassesOver E' A ν μ) : κ' = κ := by
  choose τ hτ using fun i => hsurj (κ' i)
  have hinj : Injective τ := fun i j e => hκ'.injective (by rw [← hτ, ← hτ, e])
  have hmono : ∀ i j, i < j → τ i < τ j := fun i j hij => by
    refine lt_of_not_ge fun hle => ?_
    have hlt := lt_of_le_of_ne hle (hinj.ne hij.ne').symm.symm
    refine hkeep _ _ (hκ.injective.ne hlt.ne) (hκ.passesOver hL hlt) ?_
    rw [hτ, hτ]
    exact hκ'.passesOver hL' hij
  have h3 : ∀ f : Fin 3 → Fin 3, (∀ i j, i < j → f i < f j) → ∀ i, f i = i := by decide
  exact funext fun i => by rw [← hτ, h3 τ hmono]

/-- Three sides that do not all begin above, or all below, have an order of heights. -/
theorem exists_order : ∀ up : Fin 3 → Bool, (∃ k, up k ≠ up (k + 1)) → ∃ σ : Fin 3 → Fin 3,
    ∀ i j, i < j → σ i ≠ σ j ∧ sideOver up (σ i) (σ j) = true := by
  decide

/-- The sides of the triangle of a third move do not all begin above or all below. -/
theorem exists_beginsAbove_ne {m : ReidemeisterMove D D'} (S : m.Slide) :
    ∃ k, beginsAbove S.triangle k ≠ beginsAbove S.triangle (k + 1) := by
  obtain ⟨lev, hlt, hlev⟩ := m.exists_visitLevels_oldSides
  let T := S.triangle
  have hpar : ∀ s e : Fin 4, (e = 1 ∨ e = 3) →
      decide (((s - e : Fin 4) : ℕ) % 2 = 1) = !decide ((s : ℕ) % 2 = 1) := by decide
  have he : ∀ k, lev ((T.leave (k + 1)).1, !beginsAbove T (k + 1)) =
      lev ((T.leave k).1, beginsAbove T k) := fun k => by
    have h₁ : D.visitOfSlot (D.edge (T.leave k)) =
        ((T.leave (k + 1)).1, !beginsAbove T (k + 1)) := by
      rw [T.edge_leave, visitOfSlot_eq]
      exact congrArg _ (hpar _ _ T.step_odd)
    have h₂ : D.visitOfSlot (T.leave k) = ((T.leave k).1, beginsAbove T k) := visitOfSlot_eq _ _
    rw [← h₁, ← h₂]
    rcases (S.isOldSide_iff _).2 (T.isSide_leave k) with hk | hk
    · exact hlev _ hk
    · have := hlev _ hk
      rw [D.edge_edge] at this
      exact this.symm
  by_contra! hc
  have hall : ∀ k, beginsAbove T k = beginsAbove T 0 := fun k => by
    fin_cases k
    exacts [rfl, (hc 0).symm, (hc 2)]
  simp only [hall] at he
  cases hb : beginsAbove T 0 <;> simp only [hb, Bool.not_false, Bool.not_true] at he
  · have h₁ := fun k => (hlt (T.leave (k + 1)).1).trans_eq (he k)
    exact ((h₁ 2).trans ((h₁ 1).trans (h₁ 0))).false
  · have h₁ := fun k => (he k).symm.trans_lt (hlt (T.leave (k + 1)).1)
    exact ((h₁ 0).trans ((h₁ 1).trans (h₁ 2))).false

/-- A visit of a corner is on the arc of one of the sides. -/
theorem HasStrands.exists_eq {F : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4}
    {T : D.SlidTriangle F} {w : Fin 3 → Bool → ℝ} (hκ : HasStrands V A T κ w)
    (h : MeetsInArcs E c r A) {d : Fin D.numCrossings} (hd : T.IsCorner d) {b : Bool} {μ : ι}
    {u : ℝ} (hu : PassedAt V A (d, b) μ u) : ∃ k, κ k = μ := by
  obtain ⟨k, rfl⟩ := hd
  by_cases hb : b = beginsAbove T k
  · exact ⟨k, ((hκ.start k).eq_place h (hb ▸ hu)).1⟩
  · have h₁ := hκ.stop (k + 2)
    rw [(Canon.LinkDiagram.SlidTriangle.fin_three k).2.2.2.1,
      show (!beginsAbove T k) = b by cases b <;> cases h : beginsAbove T k <;> simp_all] at h₁
    exact ⟨_, (h₁.eq_place h hu).1⟩

variable (h : ChangedInArcs E E' c r A) (hr : 0 < r) (hL : E.IsProjectionOf L)
  (hL' : E'.IsProjectionOf L')
  (hno : ∀ κ, ∃ u ∈ Icc (A κ).2.1 (A κ).2.2, E' (A κ).1 u ∈ E'.crossings)
  (hkeep : ∀ μ ν, μ ≠ ν → PassesOver E A μ ν → ¬ PassesOver E' A ν μ)
include h hr hL hL' hno hkeep

/-- A drawn move of the third type slides a triangle. -/
theorem exists_slidesTriangle {m : ReidemeisterMove D D'} (S : m.Slide)
    (hm : m.IsDrawnOver V V' (openRoundDisc (coordPairL c) r)) :
    ∃ i j k a b a' b' a'' b'' x y z x' y' z',
      E.SlidesTriangle E' c r i j k a b a' b' a'' b'' x y z x' y' z' := by
  have hs := hasSides_old hm
  have hs' := hasSides_new hm
  let T := S.triangle
  let e := S.crossing
  let T' : D'.SlidTriangle fun y => Prod.map e id (D.edge (Prod.map e.symm id y)) :=
    T.reverse e (fun x => (Canon.LinkDiagram.map_edgeAlong e x).symm) fun x =>
      congrArg (fun y => Prod.map e id (D.edge y)) (Prod.ext (e.symm_apply_apply _) rfl)
  have hcor : ∀ d, T'.IsCorner (e d) ↔ T.IsCorner d := T.isCorner_reverse e _ _
  have hside : ∀ x, T'.IsSide (Prod.map e id x) ↔ T.IsSide (D.opposite x) := T.isSide_reverse e _ _
  have hmem : ∀ d, d ∈ m.innerNew ↔ T'.IsCorner d := fun d => by
    obtain ⟨d, rfl⟩ := e.surjective d
    exact (S.mem_innerNew d).trans (hcor d).symm
  obtain ⟨κ, w, hκ⟩ := exists_hasStrands T hs (fun d => (S.mem_innerOld d).2)
    (fun x => (S.isOldSide_iff x).2) h.left hr hL
  obtain ⟨κ', w', hκ'⟩ := exists_hasStrands T' hs' (fun d => (hmem d).2) (fun x hx => by
    obtain ⟨x, rfl⟩ := (e.surjective.prodMap surjective_id) x
    exact (S.isNewSide_iff x).2 ((hside x).1 hx)) h.right hr hL'
  have hup : beginsAbove T' = beginsAbove T := funext fun k => by
    have hpar : ∀ s : Fin 4, decide (((s + 2 : Fin 4) : ℕ) % 2 = 1) = decide ((s : ℕ) % 2 = 1) := by
      decide
    exact hpar _
  have hflip : ∀ k, D'.isOutgoing (T'.leave k) = !D.isOutgoing (T.leave k) := fun k => by
    rw [← D.isOutgoing_opposite]
    have hp := (hm.crossing_facts ((S.stepRel_crossing (T.leave k).1 _).2 rfl)).1
    show ![false, D'.isPositive (e (T.leave k).1), true, !D'.isPositive (e (T.leave k).1)] _ = _
    rw [hp]
    rfl
  have hsurj' : Surjective κ' := fun μ => by
    obtain ⟨u, hu, hc⟩ := hno μ
    obtain ⟨d, b, -, -, h₁, -⟩ := hs'.exists_passedAt h.right hr hL' hu hc
    exact hκ'.exists_eq h.right ((hmem d).1 (hs'.mem_of_passedAt h.right hr hL' h₁)) h₁
  have hsurj : Surjective κ := (Finite.injective_iff_surjective_of_equiv
    (Equiv.ofBijective κ' ⟨hκ'.injective, hsurj'⟩)).1 hκ.injective
  obtain ⟨σ, hσ⟩ := exists_order (beginsAbove T) (exists_beginsAbove_ne S)
  have hσi : Injective σ := fun i j hij => by
    rcases lt_trichotomy i j with hlt | rfl | hlt
    exacts [absurd hij (hσ i j hlt).1, rfl, absurd hij.symm (hσ j i hlt).1]
  have hl := hκ.hasLayers hσi fun i j hij => (hσ i j hij).2
  have hl' := hκ'.hasLayers hσi fun i j hij => hup ▸ (hσ i j hij).2
  have hσs : Surjective σ := Finite.injective_iff_surjective.1 hσi
  have heq := hl.eq_of_passesOver hl' hL hL' (hsurj.comp hσs) hkeep
  rw [heq] at hl'
  have ht := hl.isTriangle hs h.left hr hL (hsurj.comp hσs)
  have ht' := hl'.isTriangle hs' h.right hr hL' (hsurj.comp hσs)
  have hswap : ∀ k, w k false < w k true ∧ w' k true < w' k false ∨
      w k true < w k false ∧ w' k false < w' k true := fun k => by
    have ho := hflip k
    rw [hκ.isOutgoing, hκ'.isOutgoing] at ho
    rcases lt_or_gt_of_ne (hκ.ne k) with e | e <;> rcases lt_or_gt_of_ne (hκ'.ne k) with e' | e'
    exacts [by simp [e, e'] at ho, .inl ⟨e, e'⟩, .inr ⟨e, e'⟩, by simp [e.not_gt, e'.not_gt] at ho]
  have hord : ∀ i j l, i ≠ j → i ≠ l → j ≠ l →
      w (σ i) (decide (σ j = σ i + 1)) < w (σ i) (decide (σ l = σ i + 1)) ∧
        w' (σ i) (decide (σ l = σ i + 1)) < w' (σ i) (decide (σ j = σ i + 1)) ∨
      w (σ i) (decide (σ l = σ i + 1)) < w (σ i) (decide (σ j = σ i + 1)) ∧
        w' (σ i) (decide (σ j = σ i + 1)) < w' (σ i) (decide (σ l = σ i + 1)) := by
    intro i j l hij hil hjl
    have h3 : ∀ i j l : Fin 3, i ≠ j → i ≠ l → j ≠ l →
        decide (j = i + 1) = !decide (l = i + 1) := by decide
    rw [h3 _ _ _ (hσi.ne hij) (hσi.ne hil) (hσi.ne hjl)]
    cases decide (σ l = σ i + 1)
    exacts [(hswap _).symm, hswap _]
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, fun l u h₀ h₁ h₂ => h.same l u ?_, ht, ht',
    hord 0 1 2 (by decide) (by decide) (by decide), hord 1 0 2 (by decide) (by decide) (by decide),
    hord 2 0 1 (by decide) (by decide) (by decide)⟩
  rintro ⟨μ, hμ⟩
  obtain ⟨i, rfl⟩ := hsurj.comp hσs μ
  fin_cases i
  exacts [h₀ hμ, h₁ hμ, h₂ hμ]

end Published3.Links.DiscMove
