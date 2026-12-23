/-
First moves placed over the models.
-/
import Canon.Lemmas.FloerLinks.MoveStep.Placement.MatchingOrder
import Canon.Lemmas.FloerLinks.MoveStep.Placement.MatchingKink
import Canon.Lemmas.FloerLinks.MoveStep.Placement.Numbering
import Canon.Lemmas.FloerLinks.MoveStep.Placement.Placed
import Canon.Lemmas.FloerLinks.MoveStep.Placement.ScaledModels

/-!
# Placed first moves

An arc with one crossing is told, up to a map of the disc, by the sign of the crossing and by
whether it passes it first on the over branch, and an arc without crossings by its ends.  So the
two sides of a first move can be redrawn over a model, one way round or the other.

## Main definitions and results

* `FloerLinks.MovePlacement.IsKinkAt`: the picture of one crossing on one arc.
* `FloerLinks.MovePlacement.hasMatching_kink`, `…hasMatching_plain`: arcs match.
* `FloerLinks.MovePlacement.exists_moveMaps_kink`: the redrawn move.
-/

noncomputable section

open Set GlFoam FoamCat

namespace FloerLinks.MovePlacement

variable {D D' S : DrawnDiagram} {c : ℝ × ℝ} {r R : ℝ} {m m' : ℕ} {L LS : Fin 1 → ℕ}
  {g : Fin 1 → ℕ → Fin D.numEdges} {gS : Fin 1 → ℕ → Fin S.numEdges} {a : ℕ}
  {γ : Fin a → ℝ → ℝ × ℝ}

/-- The velocities at a straight pair are determined. -/
theorem IsStraightAt.unique {p : (Fin a × ℝ) × Fin a × ℝ} {v w v' w' : ℝ × ℝ}
    (h : IsStraightAt γ p v w) (h' : IsStraightAt γ p v' w') : v = v' ∧ w = w' := by
  obtain ⟨δ, hδ, hvw⟩ := h
  obtain ⟨δ', hδ', hvw'⟩ := h'
  have hε : 0 < min δ δ' := lt_min hδ hδ'
  obtain ⟨e₁, e₂⟩ := hvw _ (by rw [abs_of_pos hε]; exact min_le_left _ _)
  obtain ⟨f₁, f₂⟩ := hvw' _ (by rw [abs_of_pos hε]; exact min_le_right _ _)
  exact ⟨smul_right_injective (ℝ × ℝ) hε.ne' (add_left_cancel (e₁.symm.trans f₁)),
    smul_right_injective (ℝ × ℝ) hε.ne' (add_left_cancel (e₂.symm.trans f₂))⟩

/-- A crossing read backwards crosses the other way. -/
theorem IsArcs.isLeftTurn_swap {P : Set ((Fin a × ℝ) × Fin a × ℝ)} (h : IsArcs c r γ P)
    {p : (Fin a × ℝ) × Fin a × ℝ} (hp : p ∈ P) :
    IsLeftTurn γ p.swap ↔ ¬IsLeftTurn γ p := by
  obtain ⟨v, w, hvw, hd⟩ := h.cross p hp
  have hswap : det2 w v = -det2 v w := by simp only [det2]; ring
  have hsw : IsStraightAt γ p.swap w v := by
    obtain ⟨δ, hδ, e⟩ := hvw
    exact ⟨δ, hδ, fun u hu => ⟨(e u hu).2, (e u hu).1⟩⟩
  constructor
  · rintro ⟨w₂, v₂, h₂, hpos⟩ ⟨v₁, w₁, h₁, hpos'⟩
    obtain ⟨rfl, rfl⟩ := h₂.unique hsw
    obtain ⟨rfl, rfl⟩ := h₁.unique hvw
    linarith
  · intro hn
    refine ⟨w, v, hsw, ?_⟩
    have := hd.lt_or_gt.resolve_right fun hpos => hn ⟨v, w, hvw, hpos⟩
    linarith

/-- A system of one crossing with the crossing read backwards. -/
theorem IsArcs.swap_pair {p : (Fin a × ℝ) × Fin a × ℝ} (h : IsArcs c r γ {p}) :
    IsArcs c r γ {p.swap} := by
  refine ⟨h.pos, h.continuousOn, h.norm_ends, h.norm_lt, fun i j s hs t ht he hne => ?_,
    fun q hq => ?_, fun q hq => ?_⟩
  · rcases h.meet i j s hs t ht he hne with hm | hm <;> rw [mem_singleton_iff] at hm <;>
      subst hm
    exacts [Or.inr rfl, Or.inl rfl]
  · rw [mem_singleton_iff.1 hq]
    obtain ⟨h₁, h₂, hne, he⟩ := h.mem p rfl
    exact ⟨h₂, h₁, hne.symm, he.symm⟩
  · rw [mem_singleton_iff.1 hq]
    obtain ⟨v, w, ⟨δ, hδ, e⟩, hd⟩ := h.cross p rfl
    refine ⟨w, v, ⟨δ, hδ, fun u hu => ⟨(e u hu).2, (e u hu).1⟩⟩, fun h0 => hd ?_⟩
    simp only [det2] at h0 ⊢
    linarith

/-- The picture of one arc with one crossing: the over branch passes it at `s`, the under branch
at `t`, its sign is that of `x` and `s` comes first exactly if the over branch of `x` does. -/
structure IsKinkAt (h : IsArcIndex D (roundDisc c R) L g) (x : Fin D.numCrossings) (s t : ℝ) :
    Prop where
  arcs : IsArcs c R (fun i => (h.chain i).path) {((0, s), 0, t)}
  times : IsChainSystem.crossingTimes h.chain = {((0, s), 0, t)}
  ne : s ≠ t
  order : Precedes D (roundDisc c R) (D.overEdge x) (D.underEdge x) ↔ s < t
  turn : IsLeftTurn (fun i => (h.chain i).path) ((0, s), 0, t) ↔ D.IsPositive x

/-- An arc with one crossing pictures a kink. -/
theorem exists_isKinkAt (hR : 0 < R) (hDf : FitsDisc D (roundDisc c R) m)
    (ht : TouchesRimAtEnds D (roundDisc c R)) (hk : IsMoveShape D (roundDisc c R) m 1 1)
    {x : Fin D.numCrossings} (hx : m ≤ (x : ℕ)) (h : IsArcIndex D (roundDisc c R) L g) :
    ∃ s t, IsKinkAt h x s t := by
  obtain ⟨p, hp, himage⟩ := h.exists_picture one_pos hR hDf ht
  have hset : {w : Fin D.numCrossings | m ≤ (w : ℕ)} = {x} := by
    rw [setOf_crossings_eq hk.1 (F := fun _ : Fin 1 => x) (Function.injective_of_subsingleton _)
      fun _ => hx, range_const]
  have px : p x = ((0, (p x).1.2), 0, (p x).2.2) :=
    Prod.ext (Prod.ext (Subsingleton.elim _ _) rfl) (Prod.ext (Subsingleton.elim _ _) rfl)
  have hP : p '' {w | m ≤ (w : ℕ)} = {((0, (p x).1.2), 0, (p x).2.2)} := by
    rw [hset, image_singleton, ← px]
  have harc : (p x).1.1 = (p x).2.1 := Subsingleton.elim _ _
  have hne : (p x).1.2 ≠ (p x).2.2 :=
    hp.time_ne hx hx (b := true) (b' := false) (fun e => Bool.noConfusion (Prod.mk.inj e).2) harc
  refine ⟨_, _, hP ▸ hp.arcs, himage.symm.trans hP, hne,
    (hp.precedes_iff hx hx true false).trans
      ⟨fun q => lt_of_le_of_ne q.2 hne, fun q => ⟨harc, le_of_lt q⟩⟩, ?_⟩
  exact (congrArg (IsLeftTurn _) px.symm).to_iff.trans (hp.turn x hx)

/-- An arc without crossings pictures no crossing. -/
theorem exists_plainPicture (hR : 0 < R) (hDf : FitsDisc D (roundDisc c R) m)
    (ht : TouchesRimAtEnds D (roundDisc c R)) (hk : IsMoveShape D (roundDisc c R) m 1 0)
    (h : IsArcIndex D (roundDisc c R) L g) :
    IsArcs c R (fun i => (h.chain i).path) ∅ ∧ IsChainSystem.crossingTimes h.chain = ∅ := by
  obtain ⟨p, hp, himage⟩ := h.exists_picture one_pos hR hDf ht
  have hset : {w : Fin D.numCrossings | m ≤ (w : ℕ)} = ∅ := by
    refine eq_empty_of_forall_notMem fun w (hw : m ≤ (w : ℕ)) => ?_
    have := w.isLt
    have := hk.1
    omega
  rw [hset, image_empty] at himage
  have := hp.arcs
  rw [hset, image_empty] at this
  exact ⟨this, himage.symm⟩

/-- Kinks of one sign that pass their crossing first on the same branch match. -/
theorem hasMatching_kink (hr : 0 < r) (hR : 0 < R) {hS : IsArcIndex S (roundDisc c r) LS gS}
    {h : IsArcIndex D (roundDisc c R) L g} (hSf : FitsDisc S (roundDisc c r) 0)
    (hSt : TouchesRimAtEnds S (roundDisc c r)) (hDf : FitsDisc D (roundDisc c R) m)
    (hDt : TouchesRimAtEnds D (roundDisc c R)) {x : Fin D.numCrossings}
    {x' : Fin S.numCrossings} {s t s' t' : ℝ} (hK : IsKinkAt h x s t)
    (hK' : IsKinkAt hS x' s' t') (hpos : S.IsPositive x' ↔ D.IsPositive x)
    (hord : s' < t' ↔ s < t) : HasMatching hS h := by
  have hturn := hK'.turn.trans (hpos.trans hK.turn.symm)
  by_cases hst : s < t
  · refine hasMatching_of_carries hr hR hSf hSt hDf hDt (first := true) ?_ ?_
      fun T hdisc hfix hends =>
        exists_homeomorph_kink (hord.2 hst) hst hK'.arcs hK.arcs hfix hdisc hends hturn
    all_goals intro q hq
    · rw [hK'.times, mem_singleton_iff] at hq
      subst hq
      exact .inr ⟨rfl, hord.2 hst⟩
    · rw [hK.times, mem_singleton_iff] at hq
      subst hq
      exact .inr ⟨rfl, hst⟩
  · have hts : t < s := lt_of_le_of_ne (not_lt.1 hst) hK.ne.symm
    have hts' : t' < s' := lt_of_le_of_ne (not_lt.1 fun q => hst (hord.1 q)) hK'.ne.symm
    refine hasMatching_of_carries hr hR hSf hSt hDf hDt (first := false) ?_ ?_
      fun T hdisc hfix hends => exists_homeomorph_kink hts' hts hK'.arcs.swap_pair
        hK.arcs.swap_pair hfix hdisc hends ?_
    · intro q hq
      rw [hK'.times, mem_singleton_iff] at hq
      subst hq
      exact .inr ⟨rfl, hts'⟩
    · intro q hq
      rw [hK.times, mem_singleton_iff] at hq
      subst hq
      exact .inr ⟨rfl, hts⟩
    · exact (hK'.arcs.isLeftTurn_swap rfl).trans
        ((not_congr hturn).trans (hK.arcs.isLeftTurn_swap rfl).symm)

/-- Arcs without crossings match. -/
theorem hasMatching_plain (hr : 0 < r) (hR : 0 < R) {hS : IsArcIndex S (roundDisc c r) LS gS}
    {h : IsArcIndex D (roundDisc c R) L g} (hSf : FitsDisc S (roundDisc c r) 0)
    (hSt : TouchesRimAtEnds S (roundDisc c r)) (hDf : FitsDisc D (roundDisc c R) m)
    (hDt : TouchesRimAtEnds D (roundDisc c R)) (hk : IsMoveShape D (roundDisc c R) m 1 0)
    (hkS : IsMoveShape S (roundDisc c r) 0 1 0) : HasMatching hS h := by
  obtain ⟨ha, he⟩ := exists_plainPicture hR hDf hDt hk h
  obtain ⟨haS, heS⟩ := exists_plainPicture hr hSf hSt hkS hS
  refine hasMatching_of_carries hr hR hSf hSt hDf hDt (first := true) ?_ ?_
    fun T hdisc _ hends => exists_homeomorph_simple haS ha hdisc hends
  all_goals intro q hq
  · exact absurd (heS ▸ hq) (notMem_empty q)
  · exact absurd (he ▸ hq) (notMem_empty q)

/-- The two ends of one arc are in the same order as those of another. -/
theorem haveSameOrder_rimPoint (hr : 0 < r) (hR : 0 < R)
    {hS : IsArcIndex S (roundDisc c r) LS gS} {h : IsArcIndex D (roundDisc c R) L g}
    (hSf : FitsDisc S (roundDisc c r) m') (hSt : TouchesRimAtEnds S (roundDisc c r))
    (hDf : FitsDisc D (roundDisc c R) m) (hDt : TouchesRimAtEnds D (roundDisc c R)) :
    HaveSameOrder c c R r h.rimPoint hS.rimPoint := by
  obtain ⟨p, hp, -⟩ := h.exists_picture one_pos hR hDf hDt
  obtain ⟨p', hp', -⟩ := hS.exists_picture one_pos hr hSf hSt
  refine haveSameOrder_of_chordSide hR hr (fun x => ?_) (fun x => ?_) h.rimPoint_injective
    hS.rimPoint_injective (0, false) fun x y hx hy hxy => absurd ?_ hxy
  · rw [← h.arcEnd_chain]
    exact hp.arcs.norm_arcEnd x
  · rw [← hS.arcEnd_chain]
    exact hp'.arcs.norm_arcEnd x
  · obtain ⟨i, b⟩ := x
    obtain ⟨j, b'⟩ := y
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    cases b <;> cases b' <;> first | rfl | exact absurd rfl hx | exact absurd rfl hy

/-- A model of a first move of the type of the crossing `x`, with the arcs of both tangles. -/
theorem exists_kinkSides {N : ℕ} (hN : HasMoveModels N) (hr : 0 < r) (x : Fin D.numCrossings)
    (U : Set (ℝ × ℝ)) :
    ∃ S S' : DrawnDiagram, IsMoveModel N S S' c r ∧ IsMoveShape S (roundDisc c r) 0 1 0 ∧
      IsMoveShape S' (roundDisc c r) 0 1 1 ∧ ∃ x' : Fin S'.numCrossings,
        (S'.IsPositive x' ↔ D.IsPositive x) ∧
        (Precedes S' (roundDisc c r) (S'.overEdge x') (S'.underEdge x') ↔
          Precedes D U (D.overEdge x) (D.underEdge x)) ∧
        ∃ LS gS, ∃ hS : IsArcIndex (a := 1) S (roundDisc c r) LS gS,
        ∃ LS' gS', ∃ hS' : IsArcIndex (a := 1) S' (roundDisc c r) LS' gS',
          ∀ w, hS.rimPoint w = hS'.rimPoint w := by
  classical
  obtain ⟨S, S', hM, hsh, hty⟩ := exists_kinkModel hN (decide (D.IsPositive x))
    (decide (Precedes D U (D.overEdge x) (D.underEdge x))) c hr
  obtain ⟨a, k, k', hkind, h₁, h₂, hjS, -, -⟩ := hM.shape
  obtain rfl : a = 1 := h₂.2.1.symm.trans hsh.2.1
  obtain rfl : k' = 1 := by
    have := h₂.1
    have := hsh.1
    omega
  obtain rfl : k = 0 := by
    rcases hkind with h | h | h | h | h <;> obtain ⟨e₁, e₂, e₃⟩ := h <;> omega
  obtain ⟨LS, gS, hS⟩ := exists_isArcIndex h₁
  obtain ⟨LS', gS', hS', hrim⟩ := exists_aligned hS h₂ hjS
  refine ⟨S, S', hM, h₁, h₂, ⟨0, by have := h₂.1; omega⟩, ?_, ?_, LS, gS, hS, LS', gS', hS', hrim⟩
  · exact (hty _ (Nat.zero_le _)).1.trans decide_eq_true_iff
  · exact (hty _ (Nat.zero_le _)).2.trans decide_eq_true_iff

/-- **A placed first move.** -/
theorem exists_moveMaps_kink {N : ℕ} (hN : HasMoveModels N) (hR : 0 < R)
    (hag : AgreeOutside D D' (roundDisc c R) m) (hap : CrossingsApart D)
    (hap' : CrossingsApart D') (hclean : IsCleanRim D (roundDisc c R))
    (ht : TouchesRimAtEnds D (roundDisc c R)) (ht' : TouchesRimAtEnds D' (roundDisc c R))
    {k k' : ℕ} (hkind : k = 1 ∧ k' = 0 ∨ k = 0 ∧ k' = 1)
    (hk : IsMoveShape D (roundDisc c R) m 1 k) (hk' : IsMoveShape D' (roundDisc c R) m 1 k')
    (hj : ∀ p q, Joins D (roundDisc c R) p q ↔ Joins D' (roundDisc c R) p q) :
    HasRedrawnMap N D D' c R := by
  have hr : 0 < R / 2 := half_pos hR
  have hDf : FitsDisc D (roundDisc c R) m := hag.2.2.2.2.2.1
  have hD'f : FitsDisc D' (roundDisc c R) m := hag.2.2.2.2.2.2.1
  obtain ⟨L, g, h⟩ := exists_isArcIndex hk
  obtain ⟨L', g', h', hrim⟩ := exists_aligned h hk' hj
  rcases hkind with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨x, hx⟩ : ∃ x : Fin D.numCrossings, m ≤ (x : ℕ) :=
      ⟨⟨m, by have := hk.1; omega⟩, le_rfl⟩
    obtain ⟨S, S', hM, h₁, h₂, x', hpos, hfirst, LS, gS, hS, LS', gS', hS', hrimS⟩ :=
      exists_kinkSides (c := c) hN hr x (roundDisc c R)
    have hSf : FitsDisc S (roundDisc c (R / 2)) 0 := hM.agree.2.2.2.2.2.1
    have hS'f : FitsDisc S' (roundDisc c (R / 2)) 0 := hM.agree.2.2.2.2.2.2.1
    obtain ⟨s, t, hK⟩ := exists_isKinkAt hR hDf ht hk hx h
    obtain ⟨s', t', hK'⟩ := exists_isKinkAt hr hS'f hM.touches' h₂ (Nat.zero_le (x' : ℕ)) hS'
    exact exists_moveMaps_of_matching one_pos hr (half_lt_self hR) hag hap hap' hclean h h' hrim
      hM.agree.symm hM.apart' hM.apart hM.touches' hM.touches hM.maps.symm hS' hS
      (fun i => (hrimS i).symm) (haveSameOrder_rimPoint hr hR hS'f hM.touches' hDf ht)
      (hasMatching_kink hr hR hS'f hM.touches' hDf ht hK hK' hpos
        (hK'.order.symm.trans (hfirst.trans hK.order)))
      (hasMatching_plain hr hR hSf hM.touches hD'f ht' hk' h₁)
  · obtain ⟨x, hx⟩ : ∃ x : Fin D'.numCrossings, m ≤ (x : ℕ) :=
      ⟨⟨m, by have := hk'.1; omega⟩, le_rfl⟩
    obtain ⟨S, S', hM, h₁, h₂, x', hpos, hfirst, LS, gS, hS, LS', gS', hS', hrimS⟩ :=
      exists_kinkSides (c := c) hN hr x (roundDisc c R)
    have hSf : FitsDisc S (roundDisc c (R / 2)) 0 := hM.agree.2.2.2.2.2.1
    have hS'f : FitsDisc S' (roundDisc c (R / 2)) 0 := hM.agree.2.2.2.2.2.2.1
    obtain ⟨s, t, hK⟩ := exists_isKinkAt hR hD'f ht' hk' hx h'
    obtain ⟨s', t', hK'⟩ := exists_isKinkAt hr hS'f hM.touches' h₂ (Nat.zero_le (x' : ℕ)) hS'
    exact exists_moveMaps_of_matching one_pos hr (half_lt_self hR) hag hap hap' hclean h h' hrim
      hM.agree hM.apart hM.apart' hM.touches hM.touches' hM.maps hS hS' hrimS
      (haveSameOrder_rimPoint hr hR hSf hM.touches hDf ht)
      (hasMatching_plain hr hR hSf hM.touches hDf ht hk h₁)
      (hasMatching_kink hr hR hS'f hM.touches' hD'f ht' hK hK' hpos
        (hK'.order.symm.trans (hfirst.trans hK.order)))

end FloerLinks.MovePlacement

end
