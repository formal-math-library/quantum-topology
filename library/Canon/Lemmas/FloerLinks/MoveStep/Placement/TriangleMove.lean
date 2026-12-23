/-
Third moves placed over the model.
-/
import Canon.Lemmas.FloerLinks.MoveStep.Placement.MatchingOrder
import Canon.Lemmas.FloerLinks.MoveStep.Placement.MatchingTriangle
import Canon.Lemmas.FloerLinks.MoveStep.Placement.Numbering
import Canon.Lemmas.FloerLinks.MoveStep.Placement.Placed

/-!
# Placed third moves

The arcs of the two sides of a positive third move are numbered by their layers, so that sides
with the top arc meeting the others in one order match.

## Main definitions and results

* `FloerLinks.MovePlacement.IsTriangleAt`: arcs numbered by their layers, with three crossings.
* `FloerLinks.MovePlacement.hasMatching_triangle`: triangles of one order match.
* `FloerLinks.MovePlacement.exists_triangleSides`: both sides numbered by layers.
-/

noncomputable section

open Set GlFoam FoamCat

namespace FloerLinks.MovePlacement

variable {D D' : DrawnDiagram} {c : ℝ × ℝ} {r R : ℝ} {m : ℕ} {L L' : Fin 3 → ℕ}
  {g : Fin 3 → ℕ → Fin D.numEdges} {g' : Fin 3 → ℕ → Fin D'.numEdges}

/-- The picture of the arcs, numbered from the top: the first meets the second at `s 0` and the
third at `s 1`, the second meets the third at `s 2`; these crossings have the signs of `x`, `y`
and `z`, and the top meets the middle first exactly if `x` precedes `y` on it. -/
structure IsTriangleAt (h : IsArcIndex D (roundDisc c R) L g) (x y z : Fin D.numCrossings)
    (s t : Fin 3 → ℝ) : Prop where
  arcs : IsArcs c R (fun i => (h.chain i).path)
    {((0, s 0), 1, t 0), ((0, s 1), 2, t 1), ((1, s 2), 2, t 2)}
  times : IsChainSystem.crossingTimes h.chain =
    {((0, s 0), 1, t 0), ((0, s 1), 2, t 1), ((1, s 2), 2, t 2)}
  ne : s 0 ≠ s 1
  order : Precedes D (roundDisc c R) (D.overEdge x) (D.overEdge y) ↔ s 0 < s 1
  turn₀ : IsLeftTurn (fun i => (h.chain i).path) ((0, s 0), 1, t 0) ↔ D.IsPositive x
  turn₁ : IsLeftTurn (fun i => (h.chain i).path) ((0, s 1), 2, t 1) ↔ D.IsPositive y
  turn₂ : IsLeftTurn (fun i => (h.chain i).path) ((1, s 2), 2, t 2) ↔ D.IsPositive z
  point₀ : Placement.IsCrossPoint D x ((h.chain 0).path (s 0))
  point₁ : Placement.IsCrossPoint D y ((h.chain 0).path (s 1))
  point₂ : Placement.IsCrossPoint D z ((h.chain 1).path (s 2))

/-- A point of a segment of a numbered arc is on the path of the arc. -/
theorem IsArcIndex.exists_path_eq {U : Set (ℝ × ℝ)} (h : IsArcIndex D U L g) {i : Fin 3}
    {e : Fin D.numEdges} (he : ∃ k < L i, g i k = e) {P : ℝ × ℝ}
    (hP : P ∈ segment ℝ (D.tail e) (D.head e)) :
    ∃ u ∈ Icc (0 : ℝ) 1, (h.chain i).path u = P := by
  obtain ⟨k, hk, rfl⟩ := he
  rw [segment_eq_image_lineMap] at hP
  obtain ⟨s, hs, rfl⟩ := hP
  have hr := (h.runs_iff (i := i)).2 ⟨hk, hs⟩
  exact ⟨_, (h.chain i).time_mem hr.1 hr.2, IsChainSystem.path_runs hr⟩

/-- Numbered from the top, the arcs of a layered side picture a triangle. -/
theorem exists_isTriangleAt (hR : 0 < R) (hDf : FitsDisc D (roundDisc c R) m)
    (ht : TouchesRimAtEnds D (roundDisc c R)) (hk : IsMoveShape D (roundDisc c R) m 3 3)
    {x y z : Fin D.numCrossings} (hl : IsLayered D (roundDisc c R) m x y z)
    (h : IsArcIndex D (roundDisc c R) L g)
    (h₀ : SameArc D (roundDisc c R) (g 0 0) (D.overEdge x))
    (h₁ : SameArc D (roundDisc c R) (g 1 0) (D.underEdge x))
    (h₂ : SameArc D (roundDisc c R) (g 2 0) (D.underEdge y)) :
    ∃ s t, IsTriangleAt h x y z s t := by
  obtain ⟨⟨hx, hy, hz⟩, hxy, hxz, hyz, hox, hux, huy⟩ := hl
  obtain ⟨p, hp, himage⟩ := h.exists_picture (by norm_num) hR hDf ht
  have hset : {w : Fin D.numCrossings | m ≤ (w : ℕ)} = {x, y, z} := by
    rw [setOf_crossings_eq hk.1 (F := ![x, y, z])
      (by intro i j e; fin_cases i <;> fin_cases j <;> simp_all [eq_comm])
      (by intro i; fin_cases i <;> assumption)]
    ext w
    simp [eq_comm, or_comm, or_left_comm]
  have px : p x = ((0, (p x).1.2), 1, (p x).2.2) :=
    Prod.ext (Prod.ext (hp.fst_eq hx (b := true) h₀) rfl)
      (Prod.ext (hp.fst_eq hx (b := false) h₁) rfl)
  have py : p y = ((0, (p y).1.2), 2, (p y).2.2) :=
    Prod.ext (Prod.ext (hp.fst_eq hy (b := true) (h₀.trans hox)) rfl)
      (Prod.ext (hp.fst_eq hy (b := false) h₂) rfl)
  have pz : p z = ((1, (p z).1.2), 2, (p z).2.2) :=
    Prod.ext (Prod.ext (hp.fst_eq hz (b := true) (h₁.trans hux)) rfl)
      (Prod.ext (hp.fst_eq hz (b := false) (h₂.trans huy)) rfl)
  have hP : p '' {w | m ≤ (w : ℕ)} = {((0, (p x).1.2), 1, (p x).2.2),
      ((0, (p y).1.2), 2, (p y).2.2), ((1, (p z).1.2), 2, (p z).2.2)} := by
    rw [hset, image_insert_eq, image_insert_eq, image_singleton, ← px, ← py, ← pz]
  have hpoint : ∀ {w : Fin D.numCrossings}, m ≤ (w : ℕ) → ∀ {i j : Fin 3} {u v : ℝ},
      p w = ((i, u), j, v) → i < j → Placement.IsCrossPoint D w ((h.chain i).path u) := by
    intro w hw i j u v hpw hij
    obtain ⟨q, hq, -⟩ := Placement.exists_crossPoint w
    have ho := hp.arc w hw true
    have hu := hp.arc w hw false
    rw [hpw] at ho hu
    obtain ⟨u', hu', eu⟩ := h.exists_path_eq ho hq.1
    obtain ⟨v', hv', ev⟩ := h.exists_path_eq hu hq.2
    have hmem := hp.arcs.meet i j u' hu' v' hv' (eu.trans ev.symm) fun e =>
      hij.ne (congrArg Prod.fst e)
    have hpwmem : ((i, u), j, v) ∈ p '' {w | m ≤ (w : ℕ)} := ⟨w, hw, hpw⟩
    rw [hP] at hmem hpwmem
    obtain rfl : u' = u := by
      simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at hmem hpwmem
      grind
    exact eu ▸ hq
  have harc : (p x).1.1 = (p y).1.1 := (hp.sameArc_iff hx hy true true).1 hox
  have hne : (p x).1.2 ≠ (p y).1.2 :=
    hp.time_ne hx hy (b := true) (b' := true) (fun e => hxy (Prod.mk.inj e).1) harc
  refine ⟨![(p x).1.2, (p y).1.2, (p z).1.2], ![(p x).2.2, (p y).2.2, (p z).2.2],
    hP ▸ hp.arcs, himage.symm.trans hP, hne, ?_, ?_, ?_, ?_,
    hpoint hx px (by decide), hpoint hy py (by decide), hpoint hz pz (by decide)⟩
  · refine (hp.precedes_iff hx hy true true).trans ⟨fun q => lt_of_le_of_ne q.2 hne,
      fun q => ⟨harc, le_of_lt q⟩⟩
  · exact (congrArg (IsLeftTurn _) px.symm).to_iff.trans (hp.turn x hx)
  · exact (congrArg (IsLeftTurn _) py.symm).to_iff.trans (hp.turn y hy)
  · exact (congrArg (IsLeftTurn _) pz.symm).to_iff.trans (hp.turn z hz)

/-- Triangles with the top arc meeting the others in one order match. -/
theorem hasMatching_triangle {m' : ℕ} (hr : 0 < r) (hR : 0 < R) {S : DrawnDiagram} {LS : Fin 3 → ℕ}
    {gS : Fin 3 → ℕ → Fin S.numEdges} {hS : IsArcIndex S (roundDisc c r) LS gS}
    {h : IsArcIndex D (roundDisc c R) L g} (hSf : FitsDisc S (roundDisc c r) 0)
    (hSt : TouchesRimAtEnds S (roundDisc c r)) (hDf : FitsDisc D (roundDisc c R) m')
    (hDt : TouchesRimAtEnds D (roundDisc c R)) {x y z : Fin D.numCrossings}
    {x' y' z' : Fin S.numCrossings} {s t s' t' : Fin 3 → ℝ}
    (hT : IsTriangleAt h x y z s t) (hT' : IsTriangleAt hS x' y' z' s' t')
    (hord : s' 0 < s' 1 ↔ s 0 < s 1) : HasMatching hS h := by
  refine hasMatching_of_carries hr hR hSf hSt hDf hDt (first := true) ?_ ?_ fun T hdisc _ hends =>
    exists_homeomorph_triangle hT'.arcs hT.arcs hT'.ne hT.ne hord hdisc hends
  all_goals intro q hq
  · rw [hT'.times] at hq
    rcases hq with rfl | rfl | rfl <;> exact .inl (by simp)
  · rw [hT.times] at hq
    rcases hq with rfl | rfl | rfl <;> exact .inl (by simp)

/-- Both sides numbered by layers. -/
theorem exists_triangleSides (hR : 0 < R) (hag : AgreeOutside D D' (roundDisc c R) m)
    (ht : TouchesRimAtEnds D (roundDisc c R)) (ht' : TouchesRimAtEnds D' (roundDisc c R))
    (hk : IsMoveShape D (roundDisc c R) m 3 3) (hk' : IsMoveShape D' (roundDisc c R) m 3 3)
    (hj : ∀ p q, Joins D (roundDisc c R) p q ↔ Joins D' (roundDisc c R) p q)
    {x y z : Fin D.numCrossings} {x' y' z' : Fin D'.numCrossings}
    (hl : IsLayered D (roundDisc c R) m x y z) (hl' : IsLayered D' (roundDisc c R) m x' y' z')
    (s₁ : StartsTogether D D' (roundDisc c R) (D.overEdge x) (D'.overEdge x'))
    (s₂ : StartsTogether D D' (roundDisc c R) (D.underEdge x) (D'.underEdge x'))
    (s₃ : StartsTogether D D' (roundDisc c R) (D.underEdge y) (D'.underEdge y'))
    (hrev : Precedes D (roundDisc c R) (D.overEdge x) (D.overEdge y) ↔
      Precedes D' (roundDisc c R) (D'.overEdge y') (D'.overEdge x')) :
    ∃ L g, ∃ h : IsArcIndex D (roundDisc c R) L g, ∃ L' g',
      ∃ h' : IsArcIndex D' (roundDisc c R) L' g', ∃ s t s' t', IsTriangleAt h x y z s t ∧
        IsTriangleAt h' x' y' z' s' t' ∧ (∀ w, h.rimPoint w = h'.rimPoint w) ∧
        (s 0 < s 1 ↔ ¬s' 0 < s' 1) := by
  have hDf : FitsDisc D (roundDisc c R) m := hag.2.2.2.2.2.1
  have hD'f : FitsDisc D' (roundDisc c R) m := hag.2.2.2.2.2.2.1
  obtain ⟨⟨hx, hy, hz⟩, -, -, -, hox, hux, huy⟩ := id hl
  obtain ⟨⟨hx', hy', hz'⟩, hxy', -, -, hox', -, -⟩ := id hl'
  have hno := hk.2.2.2.1 (by norm_num)
  obtain ⟨L, g, h, hnum⟩ := exists_numbering hk ![D.overEdge x, D.underEdge x, D.underEdge y]
    (by intro i; fin_cases i
        exacts [(hDf.2.2.2 x hx).1, (hDf.2.2.2 x hx).2, (hDf.2.2.2 y hy).2])
    (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | intro q
      · exact hno x hx q
      · exact hno y hy ((sameArc_symm hox).trans q)
      · exact hno x hx (sameArc_symm q)
      · exact hno z hz ((sameArc_symm hux).trans (q.trans huy))
      · exact hno y hy ((sameArc_symm hox).trans (sameArc_symm q))
      · exact hno z hz ((sameArc_symm hux).trans ((sameArc_symm q).trans huy)))
  obtain ⟨L', g', h', hrim⟩ := exists_aligned h hk' hj
  obtain ⟨p, hp, -⟩ := h.exists_picture (by norm_num) hR hDf ht
  obtain ⟨p', hp', -⟩ := h'.exists_picture (by norm_num) hR hD'f ht'
  have hside : ∀ {b : Bool} {u : Fin D.numCrossings} {u' : Fin D'.numCrossings} {i : Fin 3},
      m ≤ (u : ℕ) → m ≤ (u' : ℕ) → SameArc D (roundDisc c R) (g i 0) (branch D u b) →
      StartsTogether D D' (roundDisc c R) (branch D u b) (branch D' u' b) →
      SameArc D' (roundDisc c R) (g' i 0) (branch D' u' b) := by
    intro b u u' i hu hu' hs hst
    obtain ⟨k, hk₀, e⟩ := hp'.arc u' hu' b
    rw [← e, h'.sameArc_iff (h'.length_pos i) hk₀,
      ← (hp.startsTogether_iff hp' hrim hu hu' b b).1 hst]
    exact (hp.fst_eq hu hs).symm
  obtain ⟨s, t, hT⟩ := exists_isTriangleAt hR hDf ht hk hl h (hnum 0) (hnum 1) (hnum 2)
  obtain ⟨s', t', hT'⟩ := exists_isTriangleAt hR hD'f ht' hk' hl' h'
    (hside (b := true) hx hx' (hnum 0) s₁) (hside (b := false) hx hx' (hnum 1) s₂)
    (hside (b := false) hy hy' (hnum 2) s₃)
  refine ⟨L, g, h, L', g', h', s, t, s', t', hT, hT', hrim, ?_⟩
  have harc : (p' x').1.1 = (p' y').1.1 := (hp'.sameArc_iff hx' hy' true true).1 hox'
  have hne := hp'.time_ne hy' hx' (b := true) (b' := true)
    (fun e => hxy' (Prod.mk.inj e).1.symm) harc.symm
  rw [← hT.order, hrev, ← hT'.order]
  show Precedes D' (roundDisc c R) (branch D' y' true) (branch D' x' true) ↔
    ¬Precedes D' (roundDisc c R) (branch D' x' true) (branch D' y' true)
  rw [hp'.precedes_iff hy' hx' true true, hp'.precedes_iff hx' hy' true true]
  constructor
  · rintro ⟨-, hle⟩ ⟨-, hle'⟩
    exact hne (le_antisymm hle hle')
  · intro hn
    exact ⟨harc.symm, (not_le.1 fun hle => hn ⟨harc, hle⟩).le⟩

end FloerLinks.MovePlacement

end
