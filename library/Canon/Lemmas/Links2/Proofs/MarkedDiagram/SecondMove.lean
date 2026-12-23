import Canon.Lemmas.Links2.Proofs.MarkedDiagram.FirstMove

/-!
# The second move of marked diagrams

## Main results

* `Published2.Links.MarkedDiagram.addsBigon_of_official`,
  `Published2.Links.MarkedDiagram.exists_addsBigon`
-/

open Set Function Filter
open scoped Real Manifold ContDiff Topology

namespace Published2.Links.MarkedDiagram

open Diagram.MarkedDiagram (IsDiscChart disc eq_of_arcSelfMeet_eq_empty)
open Diagram.PlaneDiagram (OnArc InArc onArc_of_mem)
open Published2.Links.PlaneDiagram hiding toPeriodOne arcMeet_eq_image arcSelfMeet_eq_image

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold J ∞ F] [T2Space F] {n n' m : ℕ}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {D X : Diagram.MarkedDiagram J F n}
  {G : Diagram.MarkedDiagram J F n'} {σ : Fin n ≃ Fin n'}

/-- The marked pairs of corners at a vertex. -/
theorem isMarked_iff_of_mem {i j : Fin n} {st : ℝ × ℝ}
    (h : X i (scalePair st).1 = X j (scalePair st).2)
    (hne : ¬ Diagram.SameParam i j (scalePair st).1 (scalePair st).2) :
    (toPeriodOne X).IsMarked (i, st.1) (j, st.2) ↔
      (X.IsAhead i (scalePair st).1 ↔ X.IsAhead j (scalePair st).2) :=
  and_iff_right ⟨h, fun h' => hne (sameParam_iff.1 h')⟩

/-- **Pushing one strand over another** officially, to a diagram with its components renumbered, is
the second move of the proofs in the direction that adds crossings. -/
theorem addsBigon_of_official {i j : Fin n} {a b a' b' : ℝ} {p q : ℝ × ℝ}
    (h : D.AddsBigon (G.reindex σ) e i j a b a' b' p q) :
    (toPeriodOne D).AddsBigon (toPeriodOne G) σ := by
  have hd := isDiscChange_of_isLayeredMove h.isLayeredMove
  obtain ⟨-, -, -, -, s₁, s₂, m₀, s₁', s₂', m₂, hpq, ho₁, ho₂⟩ := h
  have hs : ∀ κ : Fin 2, D.arcSelfMeet (![i, j] κ) (![a, a'] κ) (![b, b'] κ) = ∅ :=
    Fin.forall_fin_two.2 ⟨s₁, s₂⟩
  have hs' : ∀ κ : Fin 2,
      (G.reindex σ).arcSelfMeet (![i, j] κ) (![a, a'] κ) (![b, b'] κ) = ∅ :=
    Fin.forall_fin_two.2 ⟨s₁', s₂'⟩
  have hIcc : ∀ (κ : Fin 2), ∀ u ∈ ({![a, a'] κ, ![b, b'] κ} : Set ℝ),
      u ∈ Icc (![a, a'] κ) (![b, b'] κ) := fun κ u hu => by
    rcases hu with rfl | rfl
    exacts [left_mem_Icc.2 (hd.lo_lt_hi κ).le, right_mem_Icc.2 (hd.lo_lt_hi κ).le]
  have hm : ∀ u ∈ ({a, b} : Set ℝ), ∀ v ∈ ({a', b'} : Set ℝ), D i u ≠ D j v :=
    fun u hu v hv huv => by
      have : (u, v) ∈ D.arcMeet i a b j a' b' := ⟨hIcc 0 u hu, hIcc 1 v hv, huv⟩
      rw [m₀] at this
      exact this
  obtain ⟨e', lo', hi', h', hN, hN', htar, harc⟩ := hd.exists_neat_arcs
    (hd.injective_ends hs fun κ μ hκμ u hu v hv => by
      fin_cases κ <;> fin_cases μ
      exacts [absurd rfl hκμ, hm u hu v hv, (hm v hv u hu).symm, absurd rfl hκμ])
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have c₀ := ((harc D (.inl rfl)).2 0 1 h01).1.trans m₀
  have c₂ := ((harc _ (.inr rfl)).2 0 1 h01).1.trans m₂
  have c₁ := fun κ => ((harc D (.inl rfl)).1 κ).trans (hs κ)
  have c₁' := fun κ => ((harc _ (.inr rfl)).1 κ).trans (hs' κ)
  -- the marked corners at the two vertices
  have hne : ∀ r ∈ ({p, q} : Set (ℝ × ℝ)), G.reindex σ i r.1 = G.reindex σ j r.2 ∧
      ¬ Diagram.SameParam i j r.1 r.2 := fun r hr => by
    rw [← m₂] at hr
    exact ⟨hr.2.2, hd.not_sameParam h01 hr.1 hr.2.1⟩
  have hover : ∀ r ∈ ({p, q} : Set (ℝ × ℝ)), (G.reindex σ).OverIn e i r.1 j r.2 →
      (((G.reindex σ).IsAhead i r.1 ↔ (G.reindex σ).IsAhead j r.2) ↔
        0 < Diagram.planeDet (deriv (fun u => e' (G.reindex σ i u)) r.1)
          (deriv (fun u => e' (G.reindex σ j u)) r.2)) := fun r hr ho => by
    have hr' := ((harc _ (.inr rfl)).2 0 1 h01).2 r (m₂ ▸ hr)
    rw [← c₂] at hr
    exact (overIn_iff h'.isDiscChart hr.2.2 (h'.not_sameParam h01 hr.1 hr.2.1)
      ((mem_disc_iff_norm_le h'.isDiscChart).1
        ((h'.mem_disc_iff' _ _).2 ⟨0, onArc_of_mem hr.1⟩)).1).1 (hr'.2 ho)
  have hmark : ((G.reindex σ).IsAhead i p.1 ↔ (G.reindex σ).IsAhead j p.2) ↔
      ¬ ((G.reindex σ).IsAhead i q.1 ↔ (G.reindex σ).IsAhead j q.2) := by
    rw [hover p (by simp) ho₁, hover q (by simp) ho₂]
    exact planeDet_pos_iff_not h' hN hN' h01 (c₁ 1) (c₁' 1) c₀ hpq c₂
  have hM := (h'.arcMeet_eq hN' h01).symm.trans c₂
  have hM₀ := (h'.arcMeet_eq hN h01).symm.trans c₀
  refine ⟨chartWindow e', h'.arcs, isLocalChange_of_isDiscChange htar h' hN hN', fun κ =>
    ⟨h'.selfCrossings_eq_empty hN (c₁ κ), h'.selfCrossings_eq_empty hN' (c₁' κ)⟩,
    image_eq_empty.1 hM₀, ?_, fun st hst uv huv hne' => ?_⟩
  · have := congrArg Set.encard hM
    rwa [scalePair.injective.encard_image, Set.encard_pair hpq] at this
  · have h₁ := hM ▸ mem_image_of_mem scalePair hst
    have h₂ := hM ▸ mem_image_of_mem scalePair huv
    have hmk : ∀ r, scalePair r ∈ ({p, q} : Set (ℝ × ℝ)) →
        ((toPeriodOne G).IsMarked (σ i, r.1) (σ j, r.2) ↔
          ((G.reindex σ).IsAhead i (scalePair r).1 ↔ (G.reindex σ).IsAhead j (scalePair r).2)) :=
      fun r hr => isMarked_iff_of_mem (X := G) (hne _ hr).1 fun h =>
        (hne _ hr).2 ⟨σ.injective h.1, h.2⟩
    refine (hmk st h₁).trans (Iff.trans ?_ (not_congr (hmk uv h₂)).symm)
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · exact absurd (scalePair.injective (h₁.trans h₂.symm)) hne'
    · rw [h₁, h₂]
      exact hmark
    · rw [h₁, h₂]
      exact not_iff_comm.1 hmark.symm |>.symm
    · exact absurd (scalePair.injective (h₁.trans h₂.symm)) hne'

omit [IsManifold J ∞ F] [T2Space F] in
/-- The official second move on two arcs in a disc. -/
theorem IsDiscChange.addsBigon {comp : Fin 2 → Fin n} {lo hi : Fin 2 → ℝ}
    (h : IsDiscChange D X e comp lo hi) {κ μ : Fin 2} (hκμ : κ ≠ μ)
    (hs : ∀ κ, D.arcSelfMeet (comp κ) (lo κ) (hi κ) = ∅)
    (hs' : ∀ κ, X.arcSelfMeet (comp κ) (lo κ) (hi κ) = ∅)
    (h0 : D.arcMeet (comp κ) (lo κ) (hi κ) (comp μ) (lo μ) (hi μ) = ∅) {p q : ℝ × ℝ}
    (h2 : X.arcMeet (comp κ) (lo κ) (hi κ) (comp μ) (lo μ) (hi μ) = {p, q}) (hpq : p ≠ q)
    (hp : X.OverIn e (comp κ) p.1 (comp μ) p.2) (hq : X.OverIn e (comp κ) q.1 (comp μ) q.2) :
    D.AddsBigon X e (comp κ) (comp μ) (lo κ) (hi κ) (lo μ) (hi μ) p q := by
  have hν : ∀ ν, ν = κ ∨ ν = μ := fun ν => by
    fin_cases κ <;> fin_cases μ <;> fin_cases ν <;> simp_all
  have hex : ∀ {P : Fin 2 → Prop}, (∃ ν, P ν) ↔ P κ ∨ P μ := fun {P} => by
    refine ⟨fun ⟨ν, h⟩ => ?_, fun h => h.elim (⟨κ, ·⟩) (⟨μ, ·⟩)⟩
    rcases hν ν with rfl | rfl
    exacts [.inl h, .inr h]
  refine ⟨h.isDiscChart, fun k u h₁ h₂ => h.eq_off k u fun ν => ?_,
    fun k u => (h.mem_disc_iff k u).trans hex, fun k u => (h.mem_disc_iff' k u).trans hex,
    hs κ, hs μ, h0, hs' κ, hs' μ, h2, hpq, hp, hq⟩
  rcases hν ν with rfl | rfl
  exacts [h₁, h₂]

omit [IsManifold J ∞ F] [T2Space F] in
/-- The common points of two arcs with the arcs exchanged. -/
theorem arcMeet_swap_eq (X : Diagram.MarkedDiagram J F n) (i j : Fin n) (a b a' b' : ℝ) :
    X.arcMeet j a' b' i a b = Prod.swap '' X.arcMeet i a b j a' b' := by
  refine Set.ext fun p => ⟨fun h => ⟨p.swap, ⟨h.2.1, h.1, h.2.2.symm⟩, p.swap_swap⟩, ?_⟩
  rintro ⟨q, hq, rfl⟩
  exact ⟨hq.2.1, hq.1, hq.2.2.symm⟩

omit [IsManifold J ∞ F] [T2Space F] in
/-- Of the two branches at a vertex one passes over the other. -/
theorem overIn_of_not_overIn (he : IsDiscChart J e) {i j : Fin n} {s t : ℝ} (h : X i s = X j t)
    (hne : ¬ Diagram.SameParam i j s t) (hs : X i s ∈ e.source) (ho : ¬ X.OverIn e i s j t) :
    X.OverIn e j t i s := by
  have h0 := planeDet_deriv_ne_zero he h hne hs
  rw [overIn_iff he h hne hs] at ho
  rw [overIn_iff he h.symm (fun h' => hne h'.symm) (h ▸ hs), Diagram.planeDet_swap, neg_pos,
    iff_comm (a := X.IsAhead j t), ← not_le, (Ne.symm h0).le_iff_lt]
  tauto

/-- **The second move of the proofs**, in the direction that adds crossings, is pushing one strand
over another officially, up to opposite marked corners. -/
theorem exists_addsBigon (h : (toPeriodOne D).AddsBigon (toPeriodOne G) σ) :
    ∃ X, (G.reindex σ).FlipEquivalent X ∧
      ∃ e i j a b a' b' p q, D.AddsBigon X e i j a b a' b' p q := by
  obtain ⟨φ, arc, h, hself, h₀, h₂, hmark⟩ := h
  change Fin 2 → Canon.DiagramArc n at arc
  obtain ⟨e, he, htar, rfl⟩ := exists_chartWindow_eq D.finrank_eq_two' h.1.1
  obtain ⟨X, hX, hd, hN, hN'⟩ := exists_isDiscChange_of_isLocalChange he htar h
  obtain ⟨x, y, hxy, hS⟩ := encard_eq_two.1 h₂
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hs : ∀ κ, D.arcSelfMeet (arc κ).component (arcStart (arc κ)) (arcFinish (arc κ)) = ∅ :=
    fun κ => by
      refine (arcSelfMeet_eq_image (hN.sameParam κ)).trans ?_
      rw [image_eq_empty, union_empty_iff]
      exact ⟨(hself κ).1, image_eq_empty.2 (hself κ).1⟩
  have hs' : ∀ κ, X.arcSelfMeet (arc κ).component (arcStart (arc κ)) (arcFinish (arc κ)) = ∅ :=
    fun κ => by
      have := (selfCrossings_eq_of_flipEquivalent hX (arc κ)).trans (hself κ).2
      refine (arcSelfMeet_eq_image (hN'.sameParam κ)).trans ?_
      rw [image_eq_empty, union_empty_iff]
      exact ⟨this, image_eq_empty.2 this⟩
  have hdis : ∀ p, (arc 0).Contains p → ¬ (arc 1).Contains p := fun p hp hp' =>
    h01 (h.1.2.2.1 0 1 p hp hp')
  have hm₀ : D.arcMeet (arc 0).component (arcStart (arc 0)) (arcFinish (arc 0)) (arc 1).component
      (arcStart (arc 1)) (arcFinish (arc 1)) = ∅ :=
    (arcMeet_eq_image (hN.sameParam 0) (hN.sameParam 1) hdis).trans (image_eq_empty.2 h₀)
  have hm₂ : X.arcMeet (arc 0).component (arcStart (arc 0)) (arcFinish (arc 0)) (arc 1).component
      (arcStart (arc 1)) (arcFinish (arc 1)) = {scalePair x, scalePair y} := by
    refine (arcMeet_eq_image (hN'.sameParam 0) (hN'.sameParam 1) hdis).trans ?_
    refine (congrArg (scalePair '' ·)
      ((mutualCrossings_eq_of_flipEquivalent hX (arc 0) (arc 1)).trans hS)).trans (image_pair ..)
  have hpq : scalePair x ≠ scalePair y := scalePair.injective.ne hxy
  have hsign := planeDet_pos_iff_not hd hN hN' h01 (hs 1) (hs' 1) hm₀ hpq hm₂
  -- the marked corners at the two vertices
  have hv : ∀ r ∈ ({scalePair x, scalePair y} : Set (ℝ × ℝ)),
      X (arc 0).component r.1 = X (arc 1).component r.2 ∧
        ¬ Diagram.SameParam (arc 0).component (arc 1).component r.1 r.2 ∧
          X (arc 0).component r.1 ∈ e.source := fun r hr => by
    rw [← hm₂] at hr
    exact ⟨hr.2.2, hd.not_sameParam h01 hr.1 hr.2.1, ((mem_disc_iff_norm_le he).1
      ((hd.mem_disc_iff' _ _).2 ⟨0, onArc_of_mem hr.1⟩)).1⟩
  have hA : ∀ r ∈ ({x, y} : Set (ℝ × ℝ)),
      ((toPeriodOne G).IsMarked (σ (arc 0).component, r.1) (σ (arc 1).component, r.2) ↔
        (X.IsAhead (arc 0).component (scalePair r).1 ↔
          X.IsAhead (arc 1).component (scalePair r).2)) := fun r hr => by
    obtain ⟨h₁, h₂, -⟩ := hv (scalePair r) (image_pair scalePair x y ▸ mem_image_of_mem _ hr)
    rw [hX.1, hX.1] at h₁
    exact (isMarked_iff_of_mem (X := G) h₁ fun h => h₂ ⟨σ.injective h.1, h.2⟩).trans
      ((flipEquivalent_iff.1 hX).2 _ _ _ _ h₁ h₂).symm
  have hxy' := hmark x (hS ▸ mem_insert x {y}) y (hS ▸ mem_insert_of_mem x rfl) hxy
  replace hxy' := (hA x (by simp)).symm.trans (hxy'.trans (not_congr (hA y (by simp))))
  obtain ⟨x₁, x₂, x₃⟩ := hv _ (mem_insert _ _)
  obtain ⟨y₁, y₂, y₃⟩ := hv _ (mem_insert_of_mem _ rfl)
  have hxo := overIn_iff he x₁ x₂ x₃
  have hyo := overIn_iff he y₁ y₂ y₃
  have hboth : X.OverIn e (arc 0).component (scalePair x).1 (arc 1).component (scalePair x).2 ↔
      X.OverIn e (arc 0).component (scalePair y).1 (arc 1).component (scalePair y).2 := by
    rw [hxo, hyo, hxy', hsign, not_iff_not]
  by_cases ho : X.OverIn e (arc 0).component (scalePair x).1 (arc 1).component (scalePair x).2
  · exact ⟨X, hX, e, _, _, _, _, _, _, _, _, hd.addsBigon h01 hs hs' hm₀ hm₂ hpq ho (hboth.1 ho)⟩
  · refine ⟨X, hX, e, _, _, _, _, _, _, (scalePair x).swap, (scalePair y).swap,
      hd.addsBigon h01.symm hs hs' ?_ ?_ (Prod.swap_injective.ne hpq)
      (overIn_of_not_overIn he x₁ x₂ x₃ ho)
      (overIn_of_not_overIn he y₁ y₂ y₃ fun h => ho (hboth.2 h))⟩
    · rw [arcMeet_swap_eq, hm₀, image_empty]
    · rw [arcMeet_swap_eq, hm₂, image_pair]

end Published2.Links.MarkedDiagram
