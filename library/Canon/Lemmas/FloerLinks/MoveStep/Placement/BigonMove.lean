/-
Second moves placed over the models.
-/
import Canon.Lemmas.FloerLinks.MoveStep.Placement.MatchingArcs
import Canon.Lemmas.FloerLinks.MoveStep.Placement.MatchingBigon
import Canon.Lemmas.FloerLinks.MoveStep.Placement.MatchingOrder
import Canon.Lemmas.FloerLinks.MoveStep.Placement.Numbering
import Canon.Lemmas.FloerLinks.MoveStep.Placement.Placed
import Canon.Lemmas.FloerLinks.MoveStep.Placement.ScaledModels

/-!
# Placed second moves

The two sides of a second move can be redrawn over the model of its type, one way round or the
other.

## Main definitions and results

* `FloerLinks.MovePlacement.IsBigonAt`: arcs numbered from the top, with two crossings.
* `FloerLinks.MovePlacement.exists_bigonSides`: both sides numbered alike.
* `FloerLinks.MovePlacement.exists_moveMaps_bigon`: the redrawn move.
-/

noncomputable section

open Set GlFoam FoamCat

namespace FloerLinks.MovePlacement

variable {D D' S : DrawnDiagram} {c : ℝ × ℝ} {r R : ℝ} {m : ℕ} {L : Fin 2 → ℕ}
  {g : Fin 2 → ℕ → Fin D.numEdges}

/-- The picture of the arcs, the over arc first: they meet at `s 0` and then at `s 1` on it, in
the crossings `x` and `y`. -/
structure IsBigonAt (h : IsArcIndex D (roundDisc c R) L g) (m : ℕ) (x y : Fin D.numCrossings)
    (s t : Fin 2 → ℝ) : Prop where
  le : m ≤ (x : ℕ) ∧ m ≤ (y : ℕ) ∧ x ≠ y
  arcs : IsArcs c R (fun i => (h.chain i).path) {((0, s 0), 1, t 0), ((0, s 1), 1, t 1)}
  times : IsChainSystem.crossingTimes h.chain = {((0, s 0), 1, t 0), ((0, s 1), 1, t 1)}
  lt : s 0 < s 1
  first : Precedes D (roundDisc c R) (D.overEdge x) (D.overEdge y)
  order : Precedes D (roundDisc c R) (D.underEdge x) (D.underEdge y) ↔ t 0 < t 1
  turn : IsLeftTurn (fun i => (h.chain i).path) ((0, s 0), 1, t 0) ↔ D.IsPositive x

/-- Without crossings in the disc the arcs do not meet. -/
theorem crossingTimes_eq_empty {a : ℕ} {L : Fin a → ℕ} {g : Fin a → ℕ → Fin D.numEdges}
    (h : IsArcIndex D (roundDisc c R) L g) (ha : 0 < a) (hR : 0 < R)
    (hDf : FitsDisc D (roundDisc c R) m) (ht : TouchesRimAtEnds D (roundDisc c R))
    (hn : D.numCrossings = m + 0) :
    IsArcs c R (fun i => (h.chain i).path) ∅ ∧ IsChainSystem.crossingTimes h.chain = ∅ := by
  obtain ⟨p, hp, himage⟩ := h.exists_picture ha hR hDf ht
  have hempty : p '' {x | m ≤ (x : ℕ)} = ∅ := by
    rw [setOf_crossings_eq hn (F := Fin.elim0) (fun i => i.elim0) (fun i => i.elim0)]
    simp
  exact ⟨hempty ▸ hp.arcs, himage.symm.trans hempty⟩

/-- Both sides numbered alike, the over arc first. -/
theorem exists_bigonSides (hR : 0 < R) (hag : AgreeOutside D D' (roundDisc c R) m)
    (ht : TouchesRimAtEnds D (roundDisc c R)) (ht' : TouchesRimAtEnds D' (roundDisc c R))
    (hk : IsMoveShape D (roundDisc c R) m 2 2) (hk' : IsMoveShape D' (roundDisc c R) m 2 0)
    (hj : ∀ p q, Joins D (roundDisc c R) p q ↔ Joins D' (roundDisc c R) p q)
    (hover : ∀ u v : Fin D.numCrossings, m ≤ (u : ℕ) → m ≤ (v : ℕ) →
      SameArc D (roundDisc c R) (D.overEdge u) (D.overEdge v)) :
    ∃ L g, ∃ h : IsArcIndex D (roundDisc c R) L g, ∃ L' g',
      ∃ h' : IsArcIndex D' (roundDisc c R) L' g', ∃ x y s t, IsBigonAt h m x y s t ∧
        (IsArcs c R (fun i => (h'.chain i).path) ∅ ∧ IsChainSystem.crossingTimes h'.chain = ∅) ∧
        ∀ w, h.rimPoint w = h'.rimPoint w := by
  have hDf : FitsDisc D (roundDisc c R) m := hag.2.2.2.2.2.1
  have hD'f : FitsDisc D' (roundDisc c R) m := hag.2.2.2.2.2.2.1
  have hn := hk.1
  have hno := hk.2.2.2.1 le_rfl
  set u : Fin D.numCrossings := ⟨m, by omega⟩ with hudef
  set v : Fin D.numCrossings := ⟨m + 1, by omega⟩ with hvdef
  have hu : m ≤ (u : ℕ) := le_rfl
  have hv : m ≤ (v : ℕ) := Nat.le_succ m
  have huv : u ≠ v := by simp [hudef, hvdef]
  obtain ⟨L, g, h, hnum⟩ := exists_numbering hk ![D.overEdge u, D.underEdge u]
    (by intro i; fin_cases i
        exacts [(hDf.2.2.2 u hu).1, (hDf.2.2.2 u hu).2])
    (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | intro q
      · exact hno u hu q
      · exact hno u hu (sameArc_symm q))
  obtain ⟨L', g', h', hrim⟩ := exists_aligned h hk' hj
  obtain ⟨p, hp, himage⟩ := h.exists_picture (by norm_num) hR hDf ht
  have harc : ∀ w : Fin D.numCrossings, m ≤ (w : ℕ) → (p w).1.1 = 0 ∧ (p w).2.1 = 1 := by
    intro w hw
    have h0 := hp.fst_eq hw (b := true) ((hnum 0).trans (hover u w hu hw))
    have hne : (p w).1.1 ≠ (p w).2.1 := fun q =>
      hno w hw ((hp.sameArc_iff hw hw true false).2 q)
    rw [show (p w).1.1 = 0 from h0] at hne
    exact ⟨h0, by omega⟩
  have hval : ∀ w : Fin D.numCrossings, m ≤ (w : ℕ) → p w = ((0, (p w).1.2), 1, (p w).2.2) :=
    fun w hw => Prod.ext (Prod.ext (harc w hw).1 rfl) (Prod.ext (harc w hw).2 rfl)
  obtain ⟨x, y, hx, hy, hxy, hset, hlt⟩ : ∃ x y : Fin D.numCrossings, m ≤ (x : ℕ) ∧ m ≤ (y : ℕ) ∧
      x ≠ y ∧ {w : Fin D.numCrossings | m ≤ (w : ℕ)} = {x, y} ∧ (p x).1.2 < (p y).1.2 := by
    have hset : {w : Fin D.numCrossings | m ≤ (w : ℕ)} = {u, v} := by
      rw [setOf_crossings_eq hn (F := ![u, v])
        (by intro i j e; fin_cases i <;> fin_cases j <;>
              first | rfl | exact absurd e huv | exact absurd e huv.symm)
        (by intro i; fin_cases i <;> assumption)]
      ext w
      simp [or_comm]
    have hne : (p u).1.2 ≠ (p v).1.2 := hp.time_ne hu hv (b := true) (b' := true)
      (fun e => huv (Prod.mk.inj e).1) ((harc u hu).1.trans (harc v hv).1.symm)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    exacts [⟨u, v, hu, hv, huv, hset, hlt⟩,
      ⟨v, u, hv, hu, huv.symm, hset.trans (pair_comm _ _), hlt⟩]
  have hP : p '' {w | m ≤ (w : ℕ)} =
      {((0, (p x).1.2), 1, (p x).2.2), ((0, (p y).1.2), 1, (p y).2.2)} := by
    rw [hset, image_pair, ← hval x hx, ← hval y hy]
  have hunder : (p x).2.2 ≠ (p y).2.2 := hp.time_ne hx hy (b := false) (b' := false)
    (fun e => hxy (Prod.mk.inj e).1) ((harc x hx).2.trans (harc y hy).2.symm)
  refine ⟨L, g, h, L', g', h', x, y, ![(p x).1.2, (p y).1.2], ![(p x).2.2, (p y).2.2],
    ⟨⟨hx, hy, hxy⟩, hP ▸ hp.arcs, himage.symm.trans hP, hlt, ?_, ?_, ?_⟩,
    crossingTimes_eq_empty h' (by norm_num) hR hD'f ht' hk'.1, hrim⟩
  · exact (hp.precedes_iff hx hy true true).2
      ⟨(harc x hx).1.trans (harc y hy).1.symm, le_of_lt hlt⟩
  · exact (hp.precedes_iff hx hy false false).trans ⟨fun q => lt_of_le_of_ne q.2 hunder,
      fun q => ⟨(harc x hx).2.trans (harc y hy).2.symm, le_of_lt q⟩⟩
  · exact (congrArg (IsLeftTurn _) (hval x hx).symm).to_iff.trans (hp.turn x hx)

/-- **A placed second move.** -/
theorem exists_moveMaps_bigon {N : ℕ} (hN : HasMoveModels N) (hR : 0 < R)
    (hag : AgreeOutside D D' (roundDisc c R) m) (hap : CrossingsApart D)
    (hap' : CrossingsApart D') (hclean : IsCleanRim D (roundDisc c R))
    (ht : TouchesRimAtEnds D (roundDisc c R)) (ht' : TouchesRimAtEnds D' (roundDisc c R))
    {k k' : ℕ} (hkind : k = 2 ∧ k' = 0 ∨ k = 0 ∧ k' = 2)
    (hk : IsMoveShape D (roundDisc c R) m 2 k) (hk' : IsMoveShape D' (roundDisc c R) m 2 k')
    (hj : ∀ p q, Joins D (roundDisc c R) p q ↔ Joins D' (roundDisc c R) p q)
    (hover : ∀ u v : Fin D.numCrossings, m ≤ (u : ℕ) → m ≤ (v : ℕ) →
      SameArc D (roundDisc c R) (D.overEdge u) (D.overEdge v))
    (hover' : ∀ u v : Fin D'.numCrossings, m ≤ (u : ℕ) → m ≤ (v : ℕ) →
      SameArc D' (roundDisc c R) (D'.overEdge u) (D'.overEdge v)) :
    HasRedrawnMap N D D' c R := by
  classical
  have hr : 0 < R / 2 := half_pos hR
  -- the model for a side with the crossings, numbered alike
  have key : ∀ (X Y : DrawnDiagram) {LX LY : Fin 2 → ℕ} {gX : Fin 2 → ℕ → Fin X.numEdges}
      {gY : Fin 2 → ℕ → Fin Y.numEdges} (hX : IsArcIndex X (roundDisc c R) LX gX)
      (hY : IsArcIndex Y (roundDisc c R) LY gY) {x y : Fin X.numCrossings} {s t : Fin 2 → ℝ},
      FitsDisc X (roundDisc c R) m → FitsDisc Y (roundDisc c R) m →
      TouchesRimAtEnds X (roundDisc c R) → TouchesRimAtEnds Y (roundDisc c R) →
      IsBigonAt hX m x y s t →
      IsArcs c R (fun i => (hY.chain i).path) ∅ ∧ IsChainSystem.crossingTimes hY.chain = ∅ →
      ∃ (S S' : DrawnDiagram) (LS : Fin 2 → ℕ) (gS : Fin 2 → ℕ → Fin S.numEdges)
        (LS' : Fin 2 → ℕ) (gS' : Fin 2 → ℕ → Fin S'.numEdges),
        ∃ hS : IsArcIndex S (roundDisc c (R / 2)) LS gS,
        ∃ hS' : IsArcIndex S' (roundDisc c (R / 2)) LS' gS',
          IsMoveModel N S S' c (R / 2) ∧ (∀ w, hS.rimPoint w = hS'.rimPoint w) ∧
          HaveSameOrder c c R (R / 2) hX.rimPoint hS.rimPoint ∧
          HasMatching hS' hX ∧ HasMatching hS hY := by
    intro X Y LX LY gX gY hX hY x y s t hXf hYf hXt hYt hB hE
    obtain ⟨S, S', hM, hshape, hty⟩ := exists_bigonModel hN (decide (t 0 < t 1))
      (decide (X.IsPositive x)) c hr
    obtain ⟨a, kS, kS', hkd, hS₁, hS₂, hjS, h₂, -⟩ := hM.shape
    obtain rfl : a = 2 := hS₂.2.1.symm.trans hshape.2.1
    obtain rfl : kS' = 2 := by have := hS₂.1; have := hshape.1; omega
    obtain rfl : kS = 0 := by
      rcases hkd with h | h | h | h | h <;> omega
    obtain ⟨LS', gS', hS', LS, gS, hS, u, v, sS, tS, hBS, hES, hrimS⟩ :=
      exists_bigonSides hr hM.agree.symm hM.touches' hM.touches hS₂ hS₁
        (fun p q => (hjS p q).symm) ((h₂ rfl).2)
    obtain ⟨hpos, hpar⟩ := hty u v hBS.le.1 hBS.le.2.1 hBS.le.2.2 hBS.first
    have hord : t 0 < t 1 ↔ tS 0 < tS 1 := by
      rw [← hBS.order, hpar, decide_eq_true_iff]
    have hturn : IsLeftTurn (fun i => (hX.chain i).path) ((0, s 0), 1, t 0) ↔
        IsLeftTurn (fun i => (hS'.chain i).path) ((0, sS 0), 1, tS 0) := by
      rw [hB.turn, hBS.turn, hpos, decide_eq_true_iff]
    refine ⟨S, S', LS, gS, LS', gS', hS, hS', hM, fun w => (hrimS w).symm, ?_, ?_, ?_⟩
    · obtain ⟨n, f, θ, θ', hf, hθ, hθ', hfθ⟩ :=
        haveSameOrder_bigon (c := c) (c' := c) hB.lt hBS.lt hB.arcs hBS.arcs hturn hord
      refine ⟨n, f, θ, θ', hf, hθ, hθ', fun i => ?_⟩
      rw [← hX.arcEnd_chain, ← hrimS, ← hS'.arcEnd_chain]
      exact hfθ i
    · refine hasMatching_of_carries hr hR hM.agree.2.2.2.2.2.2.1 hM.touches' hXf hXt (first := true)
        ?_ ?_ fun T hdisc _ hends =>
          exists_homeomorph_bigon hBS.lt hB.lt hBS.arcs hB.arcs hdisc hends
      all_goals intro q hq
      · rw [hBS.times] at hq
        rcases hq with rfl | rfl <;> exact .inl (by simp)
      · rw [hB.times] at hq
        rcases hq with rfl | rfl <;> exact .inl (by simp)
    · refine hasMatching_of_carries hr hR hM.agree.2.2.2.2.2.1 hM.touches hYf hYt (first := true)
        ?_ ?_ fun T hdisc _ hends => exists_homeomorph_simple hES.1 hE.1 hdisc hends
      all_goals intro q hq
      · rw [hES.2] at hq; exact hq.elim
      · rw [hE.2] at hq; exact hq.elim
  have hDf : FitsDisc D (roundDisc c R) m := hag.2.2.2.2.2.1
  have hD'f : FitsDisc D' (roundDisc c R) m := hag.2.2.2.2.2.2.1
  rcases hkind with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨L, g, h, L', g', h', x, y, s, t, hB, hE, hrim⟩ :=
      exists_bigonSides hR hag ht ht' hk hk' hj hover
    obtain ⟨S, S', LS, gS, LS', gS', hS, hS', hM, hrimS, hord, hm', hm⟩ :=
      key D D' h h' hDf hD'f ht ht' hB hE
    exact exists_moveMaps_of_matching two_pos hr (half_lt_self hR) hag hap hap' hclean h h' hrim
      hM.agree.symm hM.apart' hM.apart hM.touches' hM.touches hM.maps.symm hS' hS
      (fun w => (hrimS w).symm)
      (by rwa [show hS'.rimPoint = hS.rimPoint from funext fun w => (hrimS w).symm]) hm' hm
  · obtain ⟨L', g', h', L, g, h, x, y, s, t, hB, hE, hrim⟩ :=
      exists_bigonSides hR hag.symm ht' ht hk' hk (fun p q => (hj p q).symm) hover'
    obtain ⟨S, S', LS, gS, LS', gS', hS, hS', hM, hrimS, hord, hm', hm⟩ :=
      key D' D h' h hD'f hDf ht' ht hB hE
    exact exists_moveMaps_of_matching two_pos hr (half_lt_self hR) hag hap hap' hclean h h'
      (fun w => (hrim w).symm) hM.agree hM.apart hM.apart' hM.touches hM.touches' hM.maps hS hS'
      hrimS (by rwa [show h.rimPoint = h'.rimPoint from funext fun w => (hrim w).symm]) hm hm'

end FloerLinks.MovePlacement

end
