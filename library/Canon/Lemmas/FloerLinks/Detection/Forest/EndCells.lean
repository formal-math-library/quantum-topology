/-
Lemmas only: the cells at the ends of the sides of squares in a paired forest.
-/
import Canon.Lemmas.FloerLinks.Detection.Forest.ArrowPieces
import Canon.Lemmas.FloerLinks.Detection.Forest.BorderCells

/-!
# Cells at the ends of sides

When the forest of a paired chain is pushed, no door lies at the first two or last two segments of
a side, so these are on the curve where a pushed square has them.  Hence a pushed cell at a corner
is on no cycle of dual arrows
(`FloerLinks.Detection.DoorCharts.not_isOnCycle_cornerSegment`), nor is any cell next to a
corner (`FloerLinks.Detection.DoorCharts.not_isOnCycle_endCell`).
-/

open Grid.Cubical

namespace FloerLinks.Detection

/-- A cell at a corner is at the border on its side turned round the corner too. -/
theorem exists_borderCell_turn {k x : ℕ} (e : CellSide) (hk : 2 ≤ k) (hx : x = 0 ∨ x + 1 = k) :
    ∃ s x', ((x = 0 ∧ s = e.before) ∨ (x + 1 = k ∧ s = e.after)) ∧ (x' = 0 ∨ x' + 1 = k) ∧
      borderCell k e x = borderCell k s x' := by
  rcases hx with rfl | hx
  · cases e
    exacts [⟨.left, 0, by simp [CellSide.before], by simp, rfl⟩,
      ⟨.left, k - 1, by simp [CellSide.before], by omega, rfl⟩,
      ⟨.bottom, 0, by simp [CellSide.before], by simp, rfl⟩,
      ⟨.bottom, k - 1, by simp [CellSide.before], by omega, rfl⟩]
  · obtain rfl : x = k - 1 := by omega
    cases e
    exacts [⟨.right, 0, .inr ⟨hx, rfl⟩, by simp, rfl⟩,
      ⟨.right, k - 1, .inr ⟨hx, rfl⟩, by omega, rfl⟩,
      ⟨.top, 0, .inr ⟨hx, rfl⟩, by simp, rfl⟩,
      ⟨.top, k - 1, .inr ⟨hx, rfl⟩, by omega, rfl⟩]

namespace PushForest.IsReached

variable {ι : Type*} [DecidableEq ι] {sq : ι → Square} {a b : TongueState ι} {F : PushForest sq a}
  {z : ι} {u v : Vertex}

/-- A side of a pushed square that is no door is on the curve. -/
theorem curveChain_ne_zero_of_side (hb : F.IsReached F.pushed b) (hz : z ∈ F.pushed)
    (hzuv : (sq z).boundary u v ≠ 0)
    (hno : ∀ y ∈ F.pushed, ¬((F.start y = u ∧ F.stop y = v) ∨ (F.start y = v ∧ F.stop y = u))) :
    curveChain b.S b.next u v ≠ 0 := by
  rcases F.side_cases hz ((edgeSign_ne_zero_iff a.τ z u v).2 hzuv) with h | h | h
  · exact absurd (h.imp (fun e => ⟨e.1.symm, e.2.symm⟩) fun e => ⟨e.1.symm, e.2.symm⟩) (hno z hz)
  · rw [hb.curveChain_eq_one (.inr ⟨z, hz, h⟩) fun y hy e => hno y hy (.inl e)]
    decide
  · rw [curveChain_swap, hb.curveChain_eq_one (.inr ⟨z, hz, h⟩) fun y hy e => hno y hy (.inr e)]
    decide

end PushForest.IsReached

variable {ι : Type*} [Fintype ι] {lo hi : Vertex} {k : ℕ} {sq : ι → Square} {a : TongueState ι}
  {hS : IsCurve a.S a.next} {P : TonguePlan a.S a.next sq a.τ}

namespace DoorCharts

variable {C : DoorCharts k sq a hS P} {M : VertexPairing a.S sq a.τ} {hk : 13 ≤ k}
  {hodd : k % 2 = 1} {h : IsSampledChain lo hi a.S a.next sq a.τ a.lev}
  {b : TongueState (ι × Fin k × Fin k)} {t : ι} {e : CellSide} {x : ℕ}

omit [Fintype ι] in
/-- No inner point of a square is on a side of one. -/
theorem point_ne_borderPoint {r : ι} {p : ℕ × ℕ} (hp : IsInnerPoint k p) {m : ℕ} (hm : m ≤ k) :
    (C.patch r).point p ≠ (C.patch t).point (borderPoint k e m) := by
  intro he
  obtain ⟨y, hy, i, hi⟩ : ∃ y < k, ∃ i, borderPoint k e m = cellRound (borderCell k e y) e i := by
    rcases hm.lt_or_eq with hlt | rfl
    · rcases cellRound_borderCell e hlt with ⟨e₀, -⟩ | ⟨-, e₁⟩
      exacts [⟨m, hlt, 0, e₀.symm⟩, ⟨m, hlt, 1, e₁.symm⟩]
    · have h0 : 0 < m := lt_of_lt_of_le hp.1 hp.2.1.le
      have hy : m - 1 + 1 = m := by omega
      rcases cellRound_borderCell (k := m) e (show m - 1 < m by omega) with ⟨-, e₁⟩ | ⟨e₀, -⟩
      exacts [⟨m - 1, by omega, 1, by rw [e₁, hy]⟩, ⟨m - 1, by omega, 0, by rw [e₀, hy]⟩]
  have hmem := (C.patch t).mem_squareVertices_round (borderCell_newPoints (e := e) hy).1 e i
  rw [← hi, ← he] at hmem
  obtain ⟨c, -, -, hc, -⟩ := (C.patch r).squares _ p hp hmem
  have h₁ := congrArg Prod.fst hc
  rw [(C.chart t).fst_cell, (C.chart r).fst_cell] at h₁
  subst h₁
  rw [(C.patch t).point_inj _ _ hp.2.1.le hp.2.2.2.le (borderPoint_le hm).1 (borderPoint_le hm).2
    he] at hp
  exact not_isInnerPoint_borderPoint hp

open Classical in
/-- **No door is at the first two or last two segments of a side.** -/
theorem not_door_borderPoint (hx : x < k) (hend : x < 4 ∨ k < x + 5) {y : ι × Fin k × Fin k}
    (hy : y ∈ (C.pairedForest M hk hodd h).pushed) :
    ¬(((C.pairedForest M hk hodd h).start y = (C.patch t).point (borderPoint k e x) ∧
        (C.pairedForest M hk hodd h).stop y = (C.patch t).point (borderPoint k e (x + 1))) ∨
      ((C.pairedForest M hk hodd h).start y = (C.patch t).point (borderPoint k e (x + 1)) ∧
        (C.pairedForest M hk hodd h).stop y = (C.patch t).point (borderPoint k e x))) := by
  obtain ⟨r, c, d, n, hd, rfl, -, -, -, hend'⟩ := exists_data hk hodd hy
  intro hdoor
  change (C.pushEnd M 0 _ = _ ∧ C.pushEnd M 1 _ = _) ∨
    (C.pushEnd M 0 _ = _ ∧ C.pushEnd M 1 _ = _) at hdoor
  simp only [hend'] at hdoor
  rcases hd.door_cases C M hk hodd with ⟨rfl, rfl⟩ | ⟨hin, -⟩
  · obtain ⟨e₀, e₁⟩ := pushVertex_first (C := C) (M := M) hk r
    rw [e₀, e₁, (C.chart t).point e x hx.le, (C.chart t).point e (x + 1) hx] at hdoor
    obtain ⟨hj₀, hj⟩ := M.doorOffset_bounds P hk r
    have hadj : Adjacent (C.lower t e) (C.upper t e) :=
      adjacent_of_boundary_ne_zero (right_ne_zero_of_mul ((C.chart t).side e))
    have hadj' : Adjacent (P.doorStart r) (P.doorStop r) :=
      adjacent_of_boundary_ne_zero (right_ne_zero_of_mul
        (by rw [P.edgeSign_door]; decide :
          edgeSign sq a.τ r (P.doorStart r) (P.doorStop r) ≠ 0))
    rcases hdoor with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ <;>
      rcases eq_or_eq_of_edgePoint_eq hadj' hadj (m := M.doorOffset P k r) (by omega) (by omega)
        (by omega) h₀ with ⟨-, -, a₃⟩ | ⟨-, -, a₃⟩ <;>
      rcases eq_or_eq_of_edgePoint_eq hadj' hadj (m := M.doorOffset P k r + 1) (by omega)
        (by omega) (by omega) h₁ with ⟨-, -, b₃⟩ | ⟨-, -, b₃⟩ <;> omega
  · simp only [FlatPatch.pushVertex, FlatPatch.place, C.orient r, if_true, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hdoor
    rcases hin with hp | hp <;> rcases hdoor with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
    exacts [point_ne_borderPoint hp hx.le h₀, point_ne_borderPoint hp hx h₀,
      point_ne_borderPoint hp hx h₁, point_ne_borderPoint hp hx.le h₁]

open Classical in
/-- **The segments at the ends of a side are on the curve** where a pushed square has them. -/
theorem curveChain_endSegment_ne_zero
    (hb : (C.pairedForest M hk hodd h).IsReached (C.pairedForest M hk hodd h).pushed b)
    (hx : x < k) (hend : x < 4 ∨ k < x + 5) {z : ι × Fin k × Fin k}
    (hz : z ∈ (C.pairedForest M hk hodd h).pushed)
    (hzuv : (refinedSquare k sq z).boundary ((C.patch t).point (cellRound (borderCell k e x) e 0))
      ((C.patch t).point (cellRound (borderCell k e x) e 1)) ≠ 0) :
    curveChain b.S b.next ((C.patch t).point (cellRound (borderCell k e x) e 0))
      ((C.patch t).point (cellRound (borderCell k e x) e 1)) ≠ 0 := by
  refine hb.curveChain_ne_zero_of_side hz hzuv fun y hy => ?_
  rcases cellRound_borderCell e hx with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩ <;> rw [e₀, e₁]
  · exact not_door_borderPoint hx hend hy
  · exact fun hd => not_door_borderPoint hx hend hy hd.symm

/-- A cell at a corner is pushed only for mated ends. -/
theorem exists_cornerSegment (hk : 13 ≤ k) (hx : x = 0 ∨ x + 1 = k) {d : CellSide} {n : ℕ}
    (hd : C.IsPushData M t (borderCell k e x) d n) :
    ∃ e' x', C.IsSegment M t e' x' ∧ (x' = 0 ∨ x' + 1 = k) ∧
      borderCell k e x = borderCell k e' x' := by
  obtain ⟨h₁, h₂⟩ := M.doorOffset_bounds P hk t
  rcases hd with hd | ⟨e', x', hs, hc, -, -⟩
  · have := (hd.eq_door_of_borderCell (by omega) (by omega) (by omega)).2
    omega
  · refine ⟨e', x', hs, ?_, hc⟩
    rcases borderCell_inj (by omega) (by omega) (hs.bounds C M hk).1 hc with ⟨-, rfl⟩ | ⟨-, hx'⟩
    exacts [hx, hx']

open Classical in
/-- **A pushed cell at a corner is on no cycle.** -/
theorem not_isOnCycle_cornerSegment
    (hb : (C.pairedForest M hk hodd h).IsReached (C.pairedForest M hk hodd h).pushed b)
    (hs : C.IsSegment M t e x) (hx : x = 0 ∨ x + 1 = k) :
    ¬IsOnCycle (refinedSquare k sq) b ((C.patch t).cell (borderCell k e x)) := by
  have hd : C.IsPushData M t _ _ _ := .inr ⟨e, x, hs, rfl, rfl, rfl⟩
  obtain ⟨hmem, -, -⟩ := hd.spec_eq hk hodd
  obtain ⟨s, x', hside, hx', hcell⟩ := exists_borderCell_turn e (show 2 ≤ k by omega) hx
  have hlt : x' < k := by omega
  refine (C.patch t).not_isOnCycle (borderCell_newPoints (hs.bounds C M hk).1).1 (d := s) ?_ ?_
  · rw [hcell] at hmem ⊢
    exact isDeadSide_of_curve (curveChain_endSegment_ne_zero hb hlt (by omega) hmem
      ((C.patch t).boundary_side_ne_zero (borderCell_newPoints hlt).1 s))
  · refine isDeadSide_of_curve (curveChain_acrossSide_ne_zero hb hs ?_)
    have hb' := (radial_spec (k := k) (x := x) e).1
    have ha : e.after.opposite = e.before := by cases e <;> rfl
    rcases hside with ⟨rfl, rfl⟩ | ⟨hx, rfl⟩
    exacts [.inr ⟨hb', by omega⟩, .inl ⟨ha, by omega⟩]

open Classical in
/-- A cell next to a corner that is pushed is on no cycle. -/
theorem not_isOnCycle_endSegment
    (hb : (C.pairedForest M hk hodd h).IsReached (C.pairedForest M hk hodd h).pushed b)
    (hs : C.IsSegment M t e x) (hx : x = 1 ∨ x + 2 = k) :
    ¬IsOnCycle (refinedSquare k sq) b ((C.patch t).cell (borderCell k e x)) := by
  -- the side towards the corner
  obtain ⟨s, x₀, hx₀, hacross, hopp⟩ : ∃ s x₀, (x₀ = 0 ∨ x₀ + 1 = k) ∧
      cellAcross (borderCell k e x) s = borderCell k e x₀ ∧
      ((s = e.before ∧ x + 3 ≤ k) ∨ (s = e.after ∧ 2 ≤ x)) := by
    rcases hx with rfl | hx
    · exact ⟨_, 0, .inl rfl, (cellRound_after_borderCell k 0 e).2.1, .inl ⟨rfl, by omega⟩⟩
    · exact ⟨_, x + 1, by omega, (cellRound_after_borderCell k x e).1, .inr ⟨rfl, by omega⟩⟩
  have hb' := (radial_spec (k := k) (x := x) e).1
  have ha : e.after.opposite = e.before := by cases e <;> rfl
  refine (C.patch t).not_isOnCycle (borderCell_newPoints (hs.bounds C M hk).1).1 (d := s) ?_
    (isDeadSide_of_curve (curveChain_acrossSide_ne_zero hb hs ?_))
  swap
  · rcases hopp with ⟨rfl, hy⟩ | ⟨rfl, hy⟩
    exacts [.inr ⟨hb', hy⟩, .inl ⟨ha, hy⟩]
  have hin : IsInnerPoint k (cellRound (borderCell k e x) s 0) ∨
      IsInnerPoint k (cellRound (borderCell k e x) s 1) := by
    rcases hopp with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases e <;>
      simp [borderCell, CellSide.before, CellSide.after, cellRound, IsInnerPoint] <;> omega
  by_cases hq : ∃ n', C.IsPushData M t (cellAcross (borderCell k e x) s) s.opposite n'
  · obtain ⟨n', hq⟩ := hq
    rw [hacross] at hq
    obtain ⟨e', x', hs', hx', hcell⟩ := exists_cornerSegment hk hx₀ hq
    refine (C.patch t).isDeadSide_of_inner (borderCell_newPoints (hs.bounds C M hk).1).1 hin ?_
    rw [hacross, hcell]
    exact not_isOnCycle_cornerSegment hb hs' hx'
  · push Not at hq
    refine isDeadSide_of_curve (curveChain_side_ne_zero hb (.inr ⟨e, x, hs, rfl, rfl, rfl⟩) ?_ hin hq)
    rcases hopp with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases e <;> decide

open Classical in
/-- Next to a corner, the square of two mates is on no cycle. -/
theorem not_isOnCycle_matedEnd
    (hb : (C.pairedForest M hk hodd h).IsReached (C.pairedForest M hk hodd h).pushed b)
    (hm : M.IsMated (C.lower t e) (C.upper t e)) (hsq : M.square (C.lower t e) = t)
    (hx : x = 1 ∨ x + 2 = k) :
    ¬IsOnCycle (refinedSquare k sq) b ((C.patch t).cell (borderCell k e x)) := by
  have hlt : x < k := by omega
  have hseg : ∀ y, y = x + 1 ∨ y + 1 = x → C.IsSegment M t e y := fun y hy => by
    by_cases hy' : y = 0 ∨ y + 1 = k
    · exact .inr ⟨hy', hm, hsq⟩
    refine .inl ⟨.inl ⟨hm, by omega, by omega, by omega⟩, ?_⟩
    have hno : ¬M.IsDoorPlace k (C.lower t e) (C.upper t e) y := by
      rintro (⟨-, h'⟩ | ⟨h', -⟩)
      exacts [by omega, h' hm]
    simpa only [hsq] using M.gets_square_of_isMated (P := P) hm hno
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
  refine (C.patch t).not_isOnCycle (borderCell_newPoints hlt).1 (d := e.before) ?_ ?_
  · obtain ⟨-, -, e₀, e₁⟩ := cellRound_after_borderCell k y e
    have := curveChain_acrossSide_ne_zero hb (hseg y (.inr rfl)) (s := e.after)
      (.inr ⟨rfl, by omega⟩)
    rw [e₀, e₁] at this
    exact (isDeadSide_of_curve this).comm
  · rw [(radial_spec (k := k) (x := y + 1) e).1]
    obtain ⟨-, -, e₀, e₁⟩ := cellRound_after_borderCell k (y + 1) e
    have := curveChain_acrossSide_ne_zero hb (hseg _ (.inl rfl)) (s := e.before)
      (.inl ⟨rfl, by omega⟩)
    rw [← e₀, ← e₁] at this
    exact (isDeadSide_of_curve this).comm

open Classical in
/-- **A cell next to a corner is on no cycle.** -/
theorem not_isOnCycle_endCell
    (hb : (C.pairedForest M hk hodd h).IsReached (C.pairedForest M hk hodd h).pushed b)
    (hx : x = 1 ∨ x + 2 = k) :
    ¬IsOnCycle (refinedSquare k sq) b ((C.patch t).cell (borderCell k e x)) := by
  by_cases hs : C.IsSegment M t e x
  · exact not_isOnCycle_endSegment hb hs hx
  have hx₁ : 1 ≤ x := by omega
  have hx₂ : x + 2 ≤ k := by omega
  by_cases hm : M.IsMated (C.lower t e) (C.upper t e)
  swap
  · exact not_isOnCycle_pair hb (.inr ⟨hm, by omega, hx₂⟩) hs
  by_cases hT : M.square (C.lower t e) = t
  · exact not_isOnCycle_matedEnd hb hm hT hx
  have hlt : x < k := by omega
  obtain ⟨hj₀, hj⟩ := M.doorOffset_bounds P hk t
  refine (C.patch t).not_isOnCycle (borderCell_newPoints hlt).1 (d := e) ?_
    (isDeadSide_of_curve (curveChain_innerSide_ne_zero hb hx₁ hx₂ hs fun _ => by omega))
  -- the square of the mates is the other one at the segment
  set u := C.lower t e
  set v := C.upper t e
  suffices key : IsDeadSide (refinedSquare k sq) b ((C.patch t).cell (borderCell k e x))
      (edgePoint k u v x) (edgePoint k u v (x + 1)) by
    rcases C.point_cellRound_borderCell (t := t) (e := e) hlt with ⟨p₀, p₁⟩ | ⟨p₀, p₁⟩ <;>
      rw [p₀, p₁]
    exacts [key, key.comm]
  intro y hy _ hcyc
  have hadj : Adjacent u v :=
    adjacent_of_boundary_ne_zero (right_ne_zero_of_mul ((C.chart t).side e))
  have hfree : ∀ z, (refinedSquare k sq z).boundary (edgePoint k u v x)
      (edgePoint k u v (x + 1)) ≠ 0 → z ∉ (C.pairedForest M hk hodd h).pushed := fun z hz hmem => by
    refine hb.curveChain_ne_zero_of_side hmem hz (fun y hy => ?_) hy.1
    rw [← (C.chart t).point e x hlt.le, ← (C.chart t).point e (x + 1) hlt]
    exact not_door_borderPoint hlt (by omega) hy
  obtain ⟨hbT, hsame⟩ := M.boundary_square_ne_zero hm
  have halone : IsAloneAt sq a.τ (M.square u) u v :=
    M.isAloneAt_square h hm.2.1 ⟨_, mem_squareVertices_of_boundary_ne_zero hbT⟩ hbT
  have hp : IsPiece k u v (edgePoint k u v x) (edgePoint k u v (x + 1)) :=
    ⟨hadj, x, hlt, rfl, rfl⟩
  obtain ⟨g, hg₁, hg₂, hg₃⟩ := exists_pieceSection (sq := sq) (τ := a.τ) hp
  have hsign : edgeSign (refinedSquare k sq) (fun x => a.τ x.1) (g (M.square u))
      (edgePoint k u v x) (edgePoint k u v (x + 1)) ≠ 0 := by
    rw [hg₂]
    exact halone.1
  have halone' : IsAloneAt (refinedSquare k sq) (refinedState k a hS).τ (g (M.square u))
      (edgePoint k u v x) (edgePoint k u v (x + 1)) := by
    refine ⟨hsign, fun w hw => ?_⟩
    change edgeSign (refinedSquare k sq) (fun x => a.τ x.1) w _ _ =
      edgeSign (refinedSquare k sq) (fun x => a.τ x.1) (g (M.square u)) _ _ at hw
    have hgw := hg₃ w (hw.trans_ne hsign)
    rw [hgw, hg₂, hg₂] at hw
    rw [hgw, halone.2 _ hw]
  obtain ⟨hb₁, hb₂⟩ := hy.boundary_ne_zero
  rcases hb.eq_or_eq_of_isAloneAt hy (hfree _ hb₁) (hfree _ hb₂) halone' with he | he
  · exact hT ((hg₁ _).symm.trans ((congrArg Prod.fst he).trans ((C.chart t).fst_cell _)))
  subst he
  obtain ⟨-, e', x', hx', hcell, hpos⟩ :=
    C.exists_borderCell_of_piece hadj hlt hy.boundary_ne_zero.2
  rw [hcell] at hcyc
  rw [hg₁] at hcyc hpos
  obtain ⟨hm', hsq', hx''⟩ : M.IsMated (C.lower (M.square u) e') (C.upper (M.square u) e') ∧
      M.square (C.lower (M.square u) e') = M.square u ∧ (x' = 1 ∨ x' + 2 = k) := by
    rcases hpos with ⟨e₁, e₂, rfl⟩ | ⟨e₁, e₂, rfl⟩ <;> rw [e₁, e₂]
    exacts [⟨hm, rfl, hx⟩, ⟨M.isMated_comm.1 hm, hsame, by omega⟩]
  exact not_isOnCycle_matedEnd hb hm' hsq' hx'' hcyc

end DoorCharts

end FloerLinks.Detection
