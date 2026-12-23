import Canon.Lemmas.Links2.Proofs.MarkedDiagram.SecondMove

/-!
# The third move of marked diagrams

## Main results

* `Published2.Links.MarkedDiagram.isMoveThree_of_isMove3`,
  `Published2.Links.MarkedDiagram.exists_isMove3_of_isMoveThree`
-/

open Set Function Filter
open scoped Real Manifold ContDiff Topology

namespace Published2.Links.MarkedDiagram

open Diagram.MarkedDiagram (IsDiscChart disc OppositeOrder lt_add_two_pi_of_arcSelfMeet_eq_empty)
open Diagram.PlaneDiagram (OnArc InArc onArc_of_mem)
open Published2.Links.PlaneDiagram hiding toPeriodOne arcMeet_eq_image arcSelfMeet_eq_image

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {n n' m : ℕ} {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {D X : Diagram.MarkedDiagram J F n} {comp : Fin 3 → Fin n} {lo hi : Fin 3 → ℝ}
  {M M' : Fin 3 → Fin 3 → ℝ × ℝ}

/-- The official third move on the arcs `lo`, `hi` in the disc of the chart `e`: the arcs `κ` and
`μ` meet in one point, with the pair of parameters `M κ μ` in the first diagram and `M' κ μ` in the
second, the arc with the smaller index passes over, and on each arc the order of the two vertices is
changed. -/
structure IsTriangleChange (D X : Diagram.MarkedDiagram J F n)
    (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (comp : Fin 3 → Fin n)
    (lo hi : Fin 3 → ℝ) (M M' : Fin 3 → Fin 3 → ℝ × ℝ) : Prop
    extends IsDiscChange D X e comp lo hi where
  self : ∀ κ, D.arcSelfMeet (comp κ) (lo κ) (hi κ) = ∅
  self' : ∀ κ, X.arcSelfMeet (comp κ) (lo κ) (hi κ) = ∅
  meet : ∀ κ μ, κ ≠ μ → D.arcMeet (comp κ) (lo κ) (hi κ) (comp μ) (lo μ) (hi μ) = {M κ μ}
  meet' : ∀ κ μ, κ ≠ μ → X.arcMeet (comp κ) (lo κ) (hi κ) (comp μ) (lo μ) (hi μ) = {M' κ μ}
  over : ∀ κ μ, κ < μ → D.OverIn e (comp κ) (M κ μ).1 (comp μ) (M κ μ).2
  over' : ∀ κ μ, κ < μ → X.OverIn e (comp κ) (M' κ μ).1 (comp μ) (M' κ μ).2
  order : ∀ κ μ ν, κ ≠ μ → κ ≠ ν → μ ≠ ν →
    OppositeOrder (M κ μ).1 (M κ ν).1 (M' κ μ).1 (M' κ ν).1

/-- A single common point of two arcs is a single common point of the arcs exchanged. -/
theorem arcMeet_swap_singleton {i j : Fin n} {a b a' b' : ℝ} {p : ℝ × ℝ}
    (h : X.arcMeet i a b j a' b' = {p}) : X.arcMeet j a' b' i a b = {p.swap} := by
  rw [arcMeet_swap_eq, h, image_singleton]

/-- The official third move, with indices for the three arcs. -/
theorem isMove3_iff :
    D.IsMove3 X ↔ ∃ e comp lo hi M M', IsTriangleChange D X e comp lo hi M M' := by
  constructor
  · rintro ⟨e, i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', he, hoff, hT, hT', o₁, o₂, o₃⟩
    have hdis := hT.not_onArc
    obtain ⟨hD, s₁, s₂, s₃, m₁, m₂, m₃, v₁, v₂, v₃⟩ := hT
    obtain ⟨hX, s₁', s₂', s₃', m₁', m₂', m₃', v₁', v₂', v₃'⟩ := hT'
    have hx := m₁.symm ▸ mem_singleton x
    have hy := m₂.symm ▸ mem_singleton y
    have hz := m₃.symm ▸ mem_singleton z
    have hlt : ∀ {c d u v u' v' : ℝ}, u ∈ Icc c d → v ∈ Icc c d → OppositeOrder u v u' v' → c < d :=
      fun hu hv h => h.elim (fun h => hu.1.trans_lt (h.1.trans_le hv.2))
        fun h => hv.1.trans_lt (h.1.trans_le hu.2)
    have hC : ∀ l u, (∃ κ : Fin 3, OnArc (![i, j, k] κ) (![a, a', a''] κ) (![b, b', b''] κ) l u) ↔
        (OnArc i a b l u ∨ OnArc j a' b' l u ∨ OnArc k a'' b'' l u) := fun l u => by
      rw [Fin.exists_fin_succ, Fin.exists_fin_two]
      rfl
    let M : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → Fin 3 → Fin 3 → ℝ × ℝ := fun x y z =>
      ![![0, x, y], ![x.swap, 0, z], ![y.swap, z.swap, 0]]
    have hall : ∀ {P : Fin 3 → Prop}, P 0 → P 1 → P 2 → ∀ κ, P κ := fun {P} h₀ h₁ h₂ κ => by
      fin_cases κ
      exacts [h₀, h₁, h₂]
    have hpair : ∀ {P : Fin 3 → Fin 3 → Prop}, P 0 1 → P 0 2 → P 1 2 → P 1 0 → P 2 0 → P 2 1 →
        ∀ κ μ, κ ≠ μ → P κ μ := fun {P} h₁ h₂ h₃ h₄ h₅ h₆ κ μ h => by
      fin_cases κ <;> fin_cases μ
      exacts [absurd rfl h, h₁, h₂, h₄, absurd rfl h, h₃, h₅, h₆, absurd rfl h]
    have hlt' : ∀ {P : Fin 3 → Fin 3 → Prop}, P 0 1 → P 0 2 → P 1 2 → ∀ κ μ, κ < μ → P κ μ :=
      fun {P} h₁ h₂ h₃ κ μ h => by
        fin_cases κ <;> fin_cases μ
        exacts [absurd h (by decide), h₁, h₂, absurd h (by decide), absurd h (by decide), h₃,
          absurd h (by decide), absurd h (by decide), absurd h (by decide)]
    refine ⟨e, ![i, j, k], ![a, a', a''], ![b, b', b''], M x y z, M x' y' z', ⟨he,
      hall (hlt hx.1 hy.1 o₁) (hlt hx.2.1 hz.1 o₂) (hlt hy.2.1 hz.2.1 o₃),
      hall (lt_add_two_pi_of_arcSelfMeet_eq_empty s₁) (lt_add_two_pi_of_arcSelfMeet_eq_empty s₂)
        (lt_add_two_pi_of_arcSelfMeet_eq_empty s₃),
      hpair (fun l u => (hdis l u).1) (fun l u => (hdis l u).2.1) (fun l u => (hdis l u).2.2)
        (fun l u h h' => (hdis l u).1 h' h) (fun l u h h' => (hdis l u).2.1 h' h)
        (fun l u h h' => (hdis l u).2.2 h' h),
      fun l u hu => hoff l u (hu 0) (hu 1) (hu 2), fun l u => (hD l u).trans (hC l u).symm,
      fun l u => (hX l u).trans (hC l u).symm⟩, hall s₁ s₂ s₃, hall s₁' s₂' s₃',
      hpair m₁ m₂ m₃ (arcMeet_swap_singleton m₁) (arcMeet_swap_singleton m₂)
        (arcMeet_swap_singleton m₃),
      hpair m₁' m₂' m₃' (arcMeet_swap_singleton m₁') (arcMeet_swap_singleton m₂')
        (arcMeet_swap_singleton m₃'), hlt' v₁ v₂ v₃, hlt' v₁' v₂' v₃', fun κ μ ν h₁ h₂ h₃ => ?_⟩
    fin_cases κ <;> fin_cases μ <;> fin_cases ν
    all_goals first | exact absurd rfl h₁ | exact absurd rfl h₂ | exact absurd rfl h₃ | skip
    exacts [o₁, o₁.symm, o₂, o₂.symm, o₃, o₃.symm]
  · rintro ⟨e, comp, lo, hi, M, M', h⟩
    have hex : ∀ {P : Fin 3 → Prop}, (∃ κ, P κ) ↔ P 0 ∨ P 1 ∨ P 2 := fun {P} => by
      simp [Fin.exists_fin_succ]
    have hs : ∀ κ μ, κ ≠ μ → M μ κ = (M κ μ).swap := fun κ μ hκμ => singleton_injective
      ((h.meet μ κ hκμ.symm).symm.trans (arcMeet_swap_singleton (h.meet κ μ hκμ)))
    have hs' : ∀ κ μ, κ ≠ μ → M' μ κ = (M' κ μ).swap := fun κ μ hκμ => singleton_injective
      ((h.meet' μ κ hκμ.symm).symm.trans (arcMeet_swap_singleton (h.meet' κ μ hκμ)))
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    have o₂ := h.order 1 0 2 h01.symm h12 h02
    have o₃ := h.order 2 0 1 h02.symm h12.symm h01
    rw [hs 0 1 h01, hs' 0 1 h01] at o₂
    rw [hs 0 2 h02, hs' 0 2 h02, hs 1 2 h12, hs' 1 2 h12] at o₃
    exact ⟨e, comp 0, comp 1, comp 2, lo 0, hi 0, lo 1, hi 1, lo 2, hi 2, M 0 1, M 0 2, M 1 2,
      M' 0 1, M' 0 2, M' 1 2, h.isDiscChart, fun l u h₀ h₁ h₂ => h.eq_off l u fun κ => by
        fin_cases κ
        exacts [h₀, h₁, h₂],
      ⟨fun l u => (h.mem_disc_iff l u).trans hex, h.self 0, h.self 1, h.self 2, h.meet 0 1 h01,
        h.meet 0 2 h02, h.meet 1 2 h12, h.over 0 1 (by decide), h.over 0 2 (by decide),
        h.over 1 2 (by decide)⟩,
      ⟨fun l u => (h.mem_disc_iff' l u).trans hex, h.self' 0, h.self' 1, h.self' 2, h.meet' 0 1 h01,
        h.meet' 0 2 h02, h.meet' 1 2 h12, h.over' 0 1 (by decide), h.over' 0 2 (by decide),
        h.over' 1 2 (by decide)⟩, h.order 0 1 2 h01 h02 h12, o₂, o₃⟩

/-- The ends of the arcs of the third move are different points of the surface. -/
theorem IsTriangleChange.injective_ends (h : IsTriangleChange D X e comp lo hi M M') :
    Injective fun x => D (comp x.1) (arcEnd lo hi x) := by
  have hIcc : ∀ κ, ∀ u ∈ ({lo κ, hi κ} : Set ℝ), u ∈ Icc (lo κ) (hi κ) := fun κ u hu => by
    rcases hu with rfl | rfl
    exacts [left_mem_Icc.2 (h.lo_lt_hi κ).le, right_mem_Icc.2 (h.lo_lt_hi κ).le]
  refine h.toIsDiscChange.injective_ends h.self fun κ μ hκμ u hu v hv huv => ?_
  obtain ⟨ν, hκν, hμν⟩ : ∃ ν, κ ≠ ν ∧ μ ≠ ν :=
    (by decide : ∀ κ μ : Fin 3, ∃ ν, κ ≠ ν ∧ μ ≠ ν) κ μ
  have h₁ : (u, v) = M κ μ := (h.meet κ μ hκμ).subset ⟨hIcc κ u hu, hIcc μ v hv, huv⟩
  have h₂ : (u, v) = M' κ μ := (h.meet' κ μ hκμ).subset ⟨hIcc κ u hu, hIcc μ v hv,
    (h.apply_end_eq hu).trans (huv.trans (h.apply_end_eq hv).symm)⟩
  have h₃ := (h.meet κ ν hκν).symm ▸ mem_singleton (M κ ν)
  have h₄ := (h.meet' κ ν hκν).symm ▸ mem_singleton (M' κ ν)
  have ho := h.order κ μ ν hκμ hκν hμν
  rw [← h₁, ← h₂] at ho
  rcases hu with rfl | rfl <;> rcases ho with ho | ho
  exacts [h₄.1.1.not_gt ho.2, h₃.1.1.not_gt ho.1, h₃.1.2.not_gt ho.1, h₄.1.2.not_gt ho.2]

variable [IsManifold J ∞ F] [T2Space F] {G : Diagram.MarkedDiagram J F n'} {σ : Fin n ≃ Fin n'}

/-- The upper branch at a vertex of two arcs of a change in a disc which the arcs enter and leave
once, read with period one. -/
theorem IsDiscChange.isAboveIn_iff {comp : Fin m → Fin n} {lo hi : Fin m → ℝ}
    (h : IsDiscChange D X e comp lo hi) (htar : e.target = univ) {Y : Diagram.MarkedDiagram J F n}
    (hY : Y = D ∨ Y = X) (hN : IsNeat Y e comp lo hi) {κ μ : Fin m} (hκμ : κ ≠ μ) {st : ℝ × ℝ}
    (hst : st ∈ (toPeriodOne Y).mutualCrossings (h.arcs κ) (h.arcs μ)) :
    (toPeriodOne Y).IsAboveIn (chartWindow e) (comp κ, st.1) (comp μ, st.2) ↔
      Y.OverIn e (comp κ) (scalePair st).1 (comp μ) (scalePair st).2 := by
  have hp := h.arcMeet_eq hN hκμ ▸ mem_image_of_mem scalePair hst
  refine MarkedDiagram.isAboveIn_iff h.isDiscChart htar hp.2.2 (h.not_sameParam hκμ hp.1 hp.2.1)
    ((mem_disc_iff_norm_le h.isDiscChart).1 ?_).1
  rcases hY with rfl | rfl
  exacts [(h.mem_disc_iff _ _).2 ⟨κ, onArc_of_mem hp.1⟩,
    (h.mem_disc_iff' _ _).2 ⟨κ, onArc_of_mem hp.1⟩]

/-- The marked corners of the proofs depend neither on the numbering of the components nor on the
choice of opposite marked corners. -/
theorem isMarked_of_flipEquivalent (hX : (G.reindex σ).FlipEquivalent X) (p q : Fin n × ℝ) :
    (toPeriodOne X).IsMarked p q ↔ (toPeriodOne G).IsMarked (σ p.1, p.2) (σ q.1, q.2) := by
  obtain ⟨h₁, h₂⟩ := flipEquivalent_iff.1 hX
  have hs : Canon.SameParam p q ↔ Canon.SameParam (σ p.1, p.2) (σ q.1, q.2) :=
    and_congr_left fun _ => σ.injective.eq_iff.symm
  have hd : (X p.1 (2 * π * p.2) = X q.1 (2 * π * q.2) ∧ ¬ Canon.SameParam p q) ↔
      G (σ p.1) (2 * π * p.2) = G (σ q.1) (2 * π * q.2) ∧
        ¬ Canon.SameParam (σ p.1, p.2) (σ q.1, q.2) := by
    rw [h₁, h₁, hs]
    rfl
  refine (and_congr_right fun h => ?_).trans (and_congr_left' hd)
  exact h₂ _ _ _ _ (hd.1 h).1 fun h' => h.2 (sameParam_iff.2 h')

/-- The upper branch in a window depends neither on the numbering of the components nor on the
choice of opposite marked corners. -/
theorem isAboveIn_of_flipEquivalent (hX : (G.reindex σ).FlipEquivalent X) {φ : ℝ × ℝ → F}
    (p q : Fin n × ℝ) : (toPeriodOne X).IsAboveIn φ p q ↔
      (toPeriodOne G).IsAboveIn φ (σ p.1, p.2) (σ q.1, q.2) := by
  have hc : ∀ i : Fin n, (toPeriodOne X).curve i = (toPeriodOne G).curve (σ i) := fun i =>
    funext fun t => hX.1 i _
  refine iff_congr (isMarked_of_flipEquivalent hX p q) ?_
  rw [hc, hc]

/-- The order of the parameters of two pairs of vertices does not depend on the period. -/
theorem oppositeOrder_scalePair_iff {p q p' q' : ℝ × ℝ} :
    OppositeOrder (scalePair p).1 (scalePair q).1 (scalePair p').1 (scalePair q').1 ↔
      OppositeOrder p.1 q.1 p'.1 q'.1 := by
  have h : ∀ s t : ℝ, 2 * π * s < 2 * π * t ↔ s < t := fun s t =>
    mul_lt_mul_iff_of_pos_left (by positivity)
  exact or_congr (and_congr (h _ _) (h _ _)) (and_congr (h _ _) (h _ _))

/-- **The official third move**, to a diagram with its components renumbered, is the third move of
the proofs. -/
theorem isMoveThree_of_isMove3 (h : D.IsMove3 (G.reindex σ)) :
    (toPeriodOne D).IsMoveThree (toPeriodOne G) σ := by
  obtain ⟨e, comp, lo, hi, M, M', h⟩ := isMove3_iff.1 h
  obtain ⟨e', lo', hi', h', hN, hN', htar, harc⟩ :=
    h.toIsDiscChange.exists_neat_arcs h.injective_ends
  have hm : ∀ κ μ, κ ≠ μ →
      scalePair '' (toPeriodOne D).mutualCrossings (h'.arcs κ) (h'.arcs μ) = {M κ μ} :=
    fun κ μ hκμ => (h'.arcMeet_eq hN hκμ).symm.trans
      (((harc D (.inl rfl)).2 κ μ hκμ).1.trans (h.meet κ μ hκμ))
  have hm' : ∀ κ μ, κ ≠ μ → scalePair ''
      (toPeriodOne (G.reindex σ)).mutualCrossings (h'.arcs κ) (h'.arcs μ) = {M' κ μ} :=
    fun κ μ hκμ => (h'.arcMeet_eq hN' hκμ).symm.trans
      (((harc _ (.inr rfl)).2 κ μ hκμ).1.trans (h.meet' κ μ hκμ))
  have hM : ∀ κ μ, κ ≠ μ → ∀ st ∈ (toPeriodOne D).mutualCrossings (h'.arcs κ) (h'.arcs μ),
      scalePair st = M κ μ := fun κ μ hκμ st hst => (hm κ μ hκμ).subset (mem_image_of_mem _ hst)
  have hM' : ∀ κ μ, κ ≠ μ → ∀ st ∈
      (toPeriodOne (G.reindex σ)).mutualCrossings (h'.arcs κ) (h'.arcs μ), scalePair st = M' κ μ :=
    fun κ μ hκμ st hst => (hm' κ μ hκμ).subset (mem_image_of_mem _ hst)
  refine ⟨chartWindow e', h'.arcs, isLocalChange_of_isDiscChange htar h' hN hN', fun κ =>
    ⟨h'.selfCrossings_eq_empty hN (((harc D (.inl rfl)).1 κ).trans (h.self κ)),
      h'.selfCrossings_eq_empty hN' (((harc _ (.inr rfl)).1 κ).trans (h.self' κ))⟩,
    fun κ μ hκμ => ⟨?_, ?_⟩, fun κ μ hκμ => ⟨fun st hst => ?_, fun st hst => ?_⟩,
    fun κ μ ν h₁ h₂ h₃ st hst uv huv st' hst' uv' huv' => ?_⟩
  · rw [← scalePair.injective.encard_image, hm κ μ hκμ, encard_singleton]
  · have := congrArg encard (hm' κ μ hκμ)
    rwa [scalePair.injective.encard_image, encard_singleton] at this
  · refine (h'.isAboveIn_iff htar (.inl rfl) hN hκμ.ne hst).2 ?_
    rw [hM κ μ hκμ.ne st hst, ((harc D (.inl rfl)).2 κ μ hκμ.ne).2 _
      ((h.meet κ μ hκμ.ne).symm ▸ mem_singleton _)]
    exact h.over κ μ hκμ
  · have := (h'.isAboveIn_iff htar (.inr rfl) hN' hκμ.ne hst).2 (by
      rw [hM' κ μ hκμ.ne st hst, ((harc _ (.inr rfl)).2 κ μ hκμ.ne).2 _
        ((h.meet' κ μ hκμ.ne).symm ▸ mem_singleton _)]
      exact h.over' κ μ hκμ)
    exact (isAboveIn_of_flipEquivalent (toPeriodOne_eq_iff.1 rfl) _ _).1 this
  · have ho := h.order κ μ ν h₁ h₂ h₃
    rw [← hM κ μ h₁ st hst, ← hM κ ν h₂ uv huv, ← hM' κ μ h₁ st' hst', ← hM' κ ν h₂ uv' huv',
      oppositeOrder_scalePair_iff] at ho
    rcases ho with ho | ho
    exacts [iff_of_true ho.1 ho.2, iff_of_false ho.1.not_gt ho.2.not_gt]

omit [IsManifold J ∞ F] [T2Space F] in
/-- A change in a disc on arcs of period one, read with period `2π`, has these arcs. -/
theorem IsDiscChange.arcs_eq {arc : Fin m → Canon.DiagramArc n}
    (h : IsDiscChange D X e (fun κ => (arc κ).component) (fun κ => arcStart (arc κ))
      fun κ => arcFinish (arc κ)) : h.arcs = arc := by
  have hq : ∀ t : ℝ, (2 * π)⁻¹ * (2 * π * t) = t := inv_mul_cancel_left₀ (by positivity)
  have key : ∀ (α : Canon.DiagramArc n) (h : arcStart α < arcFinish α)
      (h' : arcFinish α < arcStart α + 2 * π),
      arcOf α.component (arcStart α) (arcFinish α) h h' = α := fun ⟨i, a, b, _, _⟩ _ _ => by
    simp only [arcOf, arcStart, arcFinish, hq]
  exact funext fun κ => key (arc κ) _ _

/-- **The third move of the proofs** is the official third move, up to opposite marked corners. -/
theorem exists_isMove3_of_isMoveThree (h : (toPeriodOne D).IsMoveThree (toPeriodOne G) σ) :
    ∃ X, (G.reindex σ).FlipEquivalent X ∧ D.IsMove3 X := by
  obtain ⟨φ, arc, h, hself, hone, hover, hord⟩ := h
  change Fin 3 → Canon.DiagramArc n at arc
  obtain ⟨e, he, htar, rfl⟩ := exists_chartWindow_eq D.finrank_eq_two' h.1.1
  obtain ⟨X, hX, hd, hN, hN'⟩ := exists_isDiscChange_of_isLocalChange he htar h
  have harc : hd.arcs = arc := hd.arcs_eq
  have hmut := mutualCrossings_eq_of_flipEquivalent hX
  have hsing : ∀ {Y : Diagram.MarkedDiagram J F n}, (∀ κ μ, κ ≠ μ →
      ((toPeriodOne Y).mutualCrossings (arc κ) (arc μ)).encard = 1) → ∃ M : Fin 3 → Fin 3 → ℝ × ℝ,
        ∀ κ μ, κ ≠ μ → (toPeriodOne Y).mutualCrossings (arc κ) (arc μ) = {M κ μ} := fun h => by
    have : ∀ κ μ, ∃ p, κ ≠ μ → (toPeriodOne _).mutualCrossings (arc κ) (arc μ) = {p} :=
      fun κ μ => by
        by_cases hκμ : κ = μ
        · exact ⟨0, fun h => absurd hκμ h⟩
        · exact (encard_eq_one.1 (h κ μ hκμ)).imp fun p hp _ => hp
    choose M hM using this
    exact ⟨M, hM⟩
  obtain ⟨M, hM⟩ := hsing fun κ μ h => (hone κ μ h).1
  obtain ⟨M', hM'⟩ := hsing fun κ μ h => (congrArg encard (hmut _ _)).trans (hone κ μ h).2
  have hmem := fun κ μ h => (hM κ μ h).symm ▸ mem_singleton (M κ μ)
  have hmem' := fun κ μ h => (hM' κ μ h).symm ▸ mem_singleton (M' κ μ)
  refine ⟨X, hX, isMove3_iff.2 ⟨e, _, _, _, fun κ μ => scalePair (M κ μ),
    fun κ μ => scalePair (M' κ μ), hd, fun κ => ?_, fun κ => ?_, fun κ μ h => ?_, fun κ μ h => ?_,
    fun κ μ h => ?_, fun κ μ h => ?_, fun κ μ ν h₁ h₂ h₃ => oppositeOrder_scalePair_iff.2 ?_⟩⟩
  · refine (hd.arcSelfMeet_eq hN κ).trans ?_
    rw [harc, (hself κ).1, image_empty, union_empty, image_empty]
  · refine (hd.arcSelfMeet_eq hN' κ).trans ?_
    rw [harc, (selfCrossings_eq_of_flipEquivalent hX _).trans (hself κ).2, image_empty, union_empty,
      image_empty]
  · refine (hd.arcMeet_eq hN h).trans ?_
    rw [harc, hM κ μ h, image_singleton]
  · refine (hd.arcMeet_eq hN' h).trans ?_
    rw [harc, hM' κ μ h, image_singleton]
  · exact (hd.isAboveIn_iff htar (.inl rfl) hN h.ne (harc.symm ▸ hmem κ μ h.ne)).1
      ((hover κ μ h).1 _ (hmem κ μ h.ne))
  · exact (hd.isAboveIn_iff htar (.inr rfl) hN' h.ne (harc.symm ▸ hmem' κ μ h.ne)).1
      ((isAboveIn_of_flipEquivalent hX _ _).2 ((hover κ μ h).2 _ (hmut _ _ ▸ hmem' κ μ h.ne)))
  · have hp : ∀ μ, κ ≠ μ → scalePair (M κ μ) ∈ D.arcMeet (arc κ).component (arcStart (arc κ))
        (arcFinish (arc κ)) (arc μ).component (arcStart (arc μ)) (arcFinish (arc μ)) := fun μ h =>
      (hd.arcMeet_eq hN h).symm ▸ mem_image_of_mem _ (harc.symm ▸ hmem κ μ h)
    have hne : (M κ μ).1 ≠ (M κ ν).1 := fun he => by
      have h₄ := hp μ h₁
      have h₅ := hp ν h₂
      rcases D.no_triple h₄.2.2.symm ((congrArg (fun s => D (arc κ).component (2 * π * s)) he).trans
        h₅.2.2) with h | h | h
      exacts [hd.not_sameParam h₁.symm h₄.2.1 h₄.1 h, hd.not_sameParam h₂ h₄.1 h₅.2.1 h,
        hd.not_sameParam h₃ h₄.2.1 h₅.2.1 h]
    have ho := fun μ ν h₁ h₂ h₃ => hord κ μ ν h₁ h₂ h₃ _ (hmem κ μ h₁) _ (hmem κ ν h₂)
      _ (hmut _ _ ▸ hmem' κ μ h₁) _ (hmut _ _ ▸ hmem' κ ν h₂)
    exact (lt_or_gt_of_ne hne).imp (fun h => ⟨h, (ho μ ν h₁ h₂ h₃).1 h⟩)
      fun h => ⟨h, (ho ν μ h₂ h₁ h₃.symm).1 h⟩

end Published2.Links.MarkedDiagram
