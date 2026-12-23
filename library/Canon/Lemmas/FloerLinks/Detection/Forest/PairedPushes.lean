/-
Lemmas only: the pushes of all squares of a refined paired chain together.
-/
import Canon.Lemmas.FloerLinks.Detection.Forest.BorderPush
import Canon.Lemmas.FloerLinks.Detection.Forest.FreeSole
import Canon.Lemmas.FloerLinks.Detection.Forest.PairedPattern

/-!
# The pushes of a refined paired chain

In the odd refinement of a paired chain every push of a square can be made
(`FloerLinks.Detection.DoorCharts.IsPushData.canPush`).  No two have a new vertex or a door in
common (`FloerLinks.Detection.DoorCharts.IsPushData.eq_of_new_eq`,
`FloerLinks.Detection.DoorCharts.IsPushData.eq_of_door_eq`), the first of a square of positive
rank has its door on a new side of a push of its parent
(`FloerLinks.Detection.DoorCharts.exists_parentPush`), every vertex off the curve is new for one
(`FloerLinks.Detection.DoorCharts.exists_pushData_of_mem`), and the square pushed is sole free
there (`FloerLinks.Detection.DoorCharts.IsPushData.isSoleFreeAt`).
-/

open Grid.Cubical

namespace FloerLinks.Detection

variable {ι : Type*} [Fintype ι] {lo hi : Vertex} {k : ℕ} {sq : ι → Square} {a : TongueState ι}
  {hS : IsCurve a.S a.next} {P : TonguePlan a.S a.next sq a.τ}

omit [Fintype ι] in
/-- The points at the corners of a cell are vertices of its square. -/
theorem FlatPatch.mem_squareVertices_round {κ : Type*} {sq : κ → Square} {a : TongueState κ}
    (Q : FlatPatch sq a k) {c : ℕ × ℕ} (hc : c.1 < k ∧ c.2 < k) (d : CellSide) (i : Fin 4) :
    Q.point (cellRound c d i) ∈ squareVertices (sq (Q.cell c)) :=
  mem_squareVertices_of_boundary_ne_zero ((edgeSign_ne_zero_iff a.τ _ _ _).1
    (by rw [Q.edgeSign_round hc d i]; split <;> decide :
      edgeSign sq a.τ (Q.cell c) _ (Q.point (cellRound c d (i + 1))) ≠ 0))

omit [Fintype ι] in
/-- The corners of a cell of the array are points of it. -/
theorem cellRound_le {c : ℕ × ℕ} (hc : c.1 < k ∧ c.2 < k) (d : CellSide) (i : Fin 4) :
    (cellRound c d i).1 ≤ k ∧ (cellRound c d i).2 ≤ k := by
  have := FlatPatch.isCellCorner_cellRound c d i
  simp only [IsCellCorner] at this
  omega

omit [Fintype ι] in
/-- A point within an edge is no coarse vertex. -/
theorem edgePoint_ne_scaled {u v z : Vertex} {m : ℕ} (huv : Adjacent u v) (hm : 0 < m)
    (hmk : m < k) : edgePoint k u v m ≠ scaled k z := by
  intro h
  obtain ⟨Q, b, i, hi, hik, e, -⟩ := exists_axis_point huv hm hmk
  refine (edgePoint_axis_spec (a := b) Q hi hik).1 ?_
  rw [e, h]
  exact (scaled_spec (by omega) z).1 Q

namespace DoorCharts

variable {C : DoorCharts k sq a hS P} {M : VertexPairing a.S sq a.τ} {t r : ι} {c c' : ℕ × ℕ}
  {d d' : CellSide} {n n' : ℕ} {e : CellSide}

/-- The square of two mates is sole free at both and alone with its sign on their edge. -/
theorem mated_spec (h : IsSampledChain lo hi a.S a.next sq a.τ a.lev)
    (hm : M.IsMated (C.lower t e) (C.upper t e)) (hsq : M.square (C.lower t e) = t) :
    curveChain a.S a.next (C.lower t e) (C.upper t e) = 0 ∧
      IsAloneAt sq a.τ t (C.lower t e) (C.upper t e) ∧
      IsSoleFreeAt sq a.τ t (C.lower t e) ∧ IsSoleFreeAt sq a.τ t (C.upper t e) := by
  obtain ⟨s, hs₁, hs₂⟩ := hm.1
  obtain ⟨hb, hsame⟩ := M.boundary_square_ne_zero hm
  have halone := M.isAloneAt_square h hm.2.1 ⟨s, hs₁⟩ hb
  have hlo := (M.paired s _ hs₁ hm.2.1).2.2.2.2
  have hhi := (M.paired s _ hs₂ hm.2.2.1).2.2.2.2
  rw [hsame] at hhi
  rw [hsq] at halone hlo hhi
  exact ⟨VertexPairing.curveChain_eq_zero_of_notMem h.curve hm.2.1, halone, hlo, hhi⟩

/-- **Every push can be made.** -/
theorem IsPushData.canPush (hk : 13 ≤ k) (hodd : k % 2 = 1)
    (h : IsSampledChain lo hi a.S a.next sq a.τ a.lev) (hd : C.IsPushData M t c d n) :
    CanPush (refinedSquare k sq) (refinedState k a hS) ((C.patch t).cell c)
      ((C.patch t).pushVertex c d 0) ((C.patch t).pushVertex c d 1)
      ((C.patch t).pushVertex c d 2) ((C.patch t).pushVertex c d 3) := by
  obtain ⟨h₁, h₂⟩ := M.doorOffset_bounds P hk t
  rcases hd with hd | ⟨e, x, hs, rfl, rfl, -⟩
  · exact (C.patch t).canPush_of_isRingPush (by omega) (by omega) (by omega) hd
  obtain ⟨hxk, hcase⟩ := hs.bounds C M hk
  rcases hs with ⟨hpair, hg⟩ | ⟨hx, hm, hsq⟩
  · obtain ⟨hc, halone⟩ := VertexPairing.Gets.isAloneAt M P h hg
    have hmid : 1 ≤ x ∧ x + 2 ≤ k := by
      rcases hpair with ⟨_, _, _, _⟩ | ⟨_, _, _⟩ <;> omega
    exact (C.chart t).canPush_segment h hodd e hxk hc halone (fun e => by omega)
      fun e => by omega
  · obtain ⟨hc, halone, hlo, hhi⟩ := mated_spec h hm hsq
    exact (C.chart t).canPush_segment h hodd e hxk hc halone (fun _ => ⟨hm.2.1, hlo⟩)
      fun _ => ⟨hm.2.2.1, hhi⟩

/-- A vertex at a corner of a pushed cell that is inner for another square's patch belongs to
that square. -/
theorem IsPushData.eq_of_inner (hk : 13 ≤ k) (hd : C.IsPushData M t c d n) {i : Fin 4}
    {p : ℕ × ℕ} (hp : IsInnerPoint k p)
    (e : (C.patch t).point (cellRound c d i) = (C.patch r).point p) : r = t := by
  have hmem := (C.patch t).mem_squareVertices_round (hd.lt C M hk) d i
  rw [e] at hmem
  obtain ⟨c', -, -, hc', -⟩ := (C.patch r).squares _ p hp hmem
  have h₁ := congrArg Prod.fst hc'
  rwa [(C.chart t).fst_cell, (C.chart r).fst_cell, eq_comm] at h₁

/-- **No vertex is new for two pushes.** -/
theorem IsPushData.eq_of_new_eq (hk : 13 ≤ k) (hodd : k % 2 = 1)
    (h : IsSampledChain lo hi a.S a.next sq a.τ a.lev) (hd : C.IsPushData M t c d n)
    (hd' : C.IsPushData M r c' d' n') {w : Vertex}
    (hw : w = (C.patch t).pushVertex c d 2 ∨ w = (C.patch t).pushVertex c d 3)
    (hw' : w = (C.patch r).pushVertex c' d' 2 ∨ w = (C.patch r).pushVertex c' d' 3) :
    t = r ∧ c = c' := by
  obtain ⟨p, hp, rfl⟩ := (C.patch t).pushVertex_new_iff.1 hw
  obtain ⟨q, hq, hpq⟩ := (C.patch r).pushVertex_new_iff.1 hw'
  have hround : ∀ {c : ℕ × ℕ} {d : CellSide} {p : ℕ × ℕ}, IsNewPoint c d p →
      ∃ i, p = cellRound c d i := fun {c d p} h =>
    (isNewPoint_iff.1 h).elim (fun e => ⟨2, e⟩) fun e => ⟨3, e⟩
  obtain ⟨i, hi⟩ := hround hp
  obtain ⟨i', hi'⟩ := hround hq
  obtain rfl : t = r := by
    rcases hd.new_cases C M hk hp with hin | hbd
    · exact IsPushData.eq_of_inner hk hd' (i := i') hin (by rw [← hi', hpq])
    rcases hd'.new_cases C M hk hq with hin | hbd'
    · exact (IsPushData.eq_of_inner hk hd (i := i) hin (by rw [← hi, hpq])).symm
    rcases hbd with ⟨e, m, hm₀, hmk, rfl, hg⟩ | ⟨e, x, -, rfl, hm, hsq⟩
    · obtain ⟨hc, halone⟩ := VertexPairing.GetsPoint.isAloneAt M P h hg
      have hadj : Adjacent (C.lower t e) (C.upper t e) :=
        adjacent_of_boundary_ne_zero (right_ne_zero_of_mul halone.1)
      rw [(C.chart t).point e m hmk.le] at hpq
      rcases hbd' with ⟨e', m', hm₀', hmk', rfl, hg'⟩ | ⟨e', x', -, rfl, -, -⟩
      · rw [(C.chart r).point e' m' hmk'.le] at hpq
        obtain ⟨-, halone'⟩ := VertexPairing.GetsPoint.isAloneAt M P h hg'
        obtain ⟨o, -, huniq⟩ := M.existsUnique_getsPoint P (t := t) hodd (by omega) hm₀ hmk hc
          halone.1
        rcases eq_or_eq_of_edgePoint_eq hadj
          (adjacent_of_boundary_ne_zero (right_ne_zero_of_mul halone'.1)) hm₀ hmk hmk'.le hpq with
          ⟨e₁, e₂, rfl⟩ | ⟨e₁, e₂, hsum⟩
        · rw [← e₁, ← e₂] at hg'
          exact (huniq t hg).trans (huniq r hg').symm
        · rw [← e₁, ← e₂, show m' = k - m by omega, M.getsPoint_swap P hodd hmk.le] at hg'
          exact (huniq t hg).trans (huniq r hg').symm
      · rw [(C.point_end r e' x').1] at hpq
        exact absurd hpq (edgePoint_ne_scaled hadj hm₀ hmk)
    · rw [(C.point_end t e x).1] at hpq
      rcases hbd' with ⟨e', m', hm₀', hmk', rfl, hg'⟩ | ⟨e', x', -, rfl, hm', hsq'⟩
      · obtain ⟨-, halone'⟩ := VertexPairing.GetsPoint.isAloneAt M P h hg'
        rw [(C.chart r).point e' m' hmk'.le] at hpq
        exact absurd hpq.symm (edgePoint_ne_scaled
          (adjacent_of_boundary_ne_zero (right_ne_zero_of_mul halone'.1)) hm₀' hmk')
      · rw [(C.point_end r e' x').1] at hpq
        have hv := eq_of_scaled_eq (by omega) hpq
        exact ((C.mate_of_corner M hm hsq x).2.2.symm.trans (congrArg M.square hv)).trans
          (C.mate_of_corner M hm' hsq' x').2.2
  refine ⟨rfl, ?_⟩
  obtain rfl : p = q := (C.patch t).point_inj _ _ (hi ▸ cellRound_le (hd.lt C M hk) d i).1
    (hi ▸ cellRound_le (hd.lt C M hk) d i).2 (hi' ▸ cellRound_le (hd'.lt C M hk) d' i').1
    (hi' ▸ cellRound_le (hd'.lt C M hk) d' i').2 hpq
  obtain ⟨h₁, h₂⟩ := M.doorOffset_bounds P hk t
  rcases hd with hd | ⟨e, x, hs, rfl, rfl, -⟩
  · have hin := hd.inner (by omega) (by omega) (by omega) hp
    rcases hd' with hd' | ⟨e', x', hs', rfl, rfl, -⟩
    · exact (existsUnique_ringPush hodd (by omega) (by omega) (by omega) hin).unique
        ⟨d, n, hd, hp⟩ ⟨d', n', hd', hq⟩
    · exfalso
      obtain ⟨m, rfl⟩ : ∃ m, p = borderPoint k e' m := by
        rcases ((borderCell_newPoints (hs'.bounds C M hk).1).2 p).1 hq with e | e <;> exact ⟨_, e⟩
      exact not_isInnerPoint_borderPoint hin
  · obtain ⟨hxk, -⟩ := hs.bounds C M hk
    obtain ⟨m, hm, rfl⟩ : ∃ m, (m = x ∨ m = x + 1) ∧ p = borderPoint k e m := by
      rcases ((borderCell_newPoints hxk).2 p).1 hp with e | e
      exacts [⟨x, .inl rfl, e⟩, ⟨x + 1, .inr rfl, e⟩]
    rcases hd' with hd' | ⟨e', x', hs', rfl, rfl, -⟩
    · exact absurd (hd'.inner (by omega) (by omega) (by omega) hq) not_isInnerPoint_borderPoint
    obtain ⟨hxk', -⟩ := hs'.bounds C M hk
    obtain ⟨m', hm', hmm⟩ : ∃ m', (m' = x' ∨ m' = x' + 1) ∧
        borderPoint k e m = borderPoint k e' m' := by
      rcases ((borderCell_newPoints hxk').2 _).1 hq with e | e
      exacts [⟨x', .inl rfl, e⟩, ⟨x' + 1, .inr rfl, e⟩]
    by_cases hmid : 0 < m ∧ m < k
    · obtain ⟨rfl, rfl⟩ := borderPoint_inj hmid.1 hmid.2 (by omega) hmm
      rcases hs with ⟨hp₁, -⟩ | ⟨hx, hmated, -⟩ <;> rcases hs' with ⟨hp₂, -⟩ | ⟨hx', hmated', -⟩
      · rw [(M.existsUnique_isPairStart hodd (C.lower t e) (C.upper t e) hmid.1 hmid.2
          fun hmt => by
            rcases hp₁ with ⟨_, _, _, _⟩ | ⟨hn, _, _⟩
            · omega
            · exact absurd hmt hn).unique ⟨hp₁, hm⟩ ⟨hp₂, hm'⟩]
      · rcases hp₁ with ⟨_, _, _, _⟩ | ⟨hn, _, _⟩
        · omega
        · exact absurd hmated' hn
      · rcases hp₂ with ⟨_, _, _, _⟩ | ⟨hn, _, _⟩
        · omega
        · exact absurd hmated hn
      · rw [show x = x' by omega]
    · have hmid' : ¬(0 < m' ∧ m' < k) := fun h' => hmid (by
        obtain ⟨rfl, rfl⟩ := borderPoint_inj h'.1 h'.2 (by omega) hmm.symm
        exact h')
      rcases hs with ⟨hp₁, -⟩ | ⟨hx, hmated, hsq⟩
      · rcases hp₁ with ⟨_, _, _, _⟩ | ⟨_, _, _⟩ <;> omega
      rcases hs' with ⟨hp₂, -⟩ | ⟨hx', hmated', hsq'⟩
      · rcases hp₂ with ⟨_, _, _, _⟩ | ⟨_, _, _⟩ <;> omega
      rw [show m = sideEnd k x by unfold sideEnd; split_ifs <;> omega,
        show m' = sideEnd k x' by unfold sideEnd; split_ifs <;> omega] at hmm
      obtain ⟨rfl, rfl⟩ := C.corner_unique M (by omega) hmated hsq hmated' hsq' hx hx' hmm
      rfl

/-- The first push of a square has the place of its door for its door. -/
theorem pushVertex_first (hk : 13 ≤ k) (t : ι) :
    (C.patch t).pushVertex (M.doorOffset P k t, 0) .bottom 0 =
        edgePoint k (P.doorStart t) (P.doorStop t) (M.doorOffset P k t) ∧
      (C.patch t).pushVertex (M.doorOffset P k t, 0) .bottom 1 =
        edgePoint k (P.doorStart t) (P.doorStop t) (M.doorOffset P k t + 1) := by
  obtain ⟨-, hj⟩ := M.doorOffset_bounds P hk t
  obtain ⟨e₀, e₁⟩ := (C.patch t).pushVertex_root (j := M.doorOffset P k t)
  have hb := (C.chart t).point .bottom
  simp only [borderPoint, C.lower_bottom, C.upper_bottom] at hb
  rw [e₀, e₁, C.orient t, if_pos rfl, if_pos rfl, hb _ (by omega), hb _ (by omega)]
  exact ⟨rfl, rfl⟩

/-- **No door is used twice.** -/
theorem IsPushData.eq_of_door_eq (hk : 13 ≤ k) (hodd : k % 2 = 1)
    (h : IsSampledChain lo hi a.S a.next sq a.τ a.lev) (hd : C.IsPushData M t c d n)
    (hd' : C.IsPushData M r c' d' n')
    (h₀ : (C.patch t).pushVertex c d 0 = (C.patch r).pushVertex c' d' 0)
    (h₁ : (C.patch t).pushVertex c d 1 = (C.patch r).pushVertex c' d' 1) : t = r ∧ c = c' := by
  suffices hsame : t = r by
    subst hsame
    exact ⟨rfl, ((C.patch t).eq_of_door_eq (hd.lt C M hk) (hd'.lt C M hk) h₀ h₁).1⟩
  have hplace : ∀ (t : ι), (C.patch t).place 0 = 0 ∧ (C.patch t).place 1 = 1 := fun t => by
    simp [FlatPatch.place, C.orient t]
  rcases hd.door_cases C M hk hodd with ⟨rfl, rfl⟩ | ⟨hin, -⟩
  · rcases hd'.door_cases C M hk hodd with ⟨rfl, rfl⟩ | ⟨hin, -⟩
    · obtain ⟨-, hjt⟩ := M.doorOffset_bounds P hk t
      obtain ⟨hjt₀, -⟩ := M.doorOffset_bounds P hk t
      obtain ⟨-, hjr⟩ := M.doorOffset_bounds P hk r
      rw [(pushVertex_first hk t).1, (pushVertex_first hk r).1] at h₀
      rw [(pushVertex_first hk t).2, (pushVertex_first hk r).2] at h₁
      have hadj : ∀ t, Adjacent (P.doorStart t) (P.doorStop t) := fun t =>
        adjacent_of_boundary_ne_zero (right_ne_zero_of_mul
          (by rw [P.edgeSign_door t]; decide :
            edgeSign sq a.τ t (P.doorStart t) (P.doorStop t) ≠ 0))
      rcases eq_or_eq_of_edgePoint_eq (hadj t) (hadj r) (by omega) (by omega) (by omega) h₀ with
        ⟨e₁, e₂, e₃⟩ | ⟨e₁, e₂, e₃⟩ <;>
        rcases eq_or_eq_of_edgePoint_eq (hadj t) (hadj r) (by omega) (by omega) (by omega) h₁ with
          ⟨e₁', -, e₃'⟩ | ⟨e₁', -, e₃'⟩
      · exact M.eq_of_doorOffset_eq P hk h e₁ e₂ e₃
      all_goals omega
    · rcases hin with hin | hin
      exacts [(hd.eq_of_inner hk (i := (C.patch t).place 0) hin (by
          rw [show (C.patch r).point (cellRound c' d' 0) = (C.patch r).pushVertex c' d' 0 by
            simp [FlatPatch.pushVertex, (hplace r).1], ← h₀]; rfl)).symm,
        (hd.eq_of_inner hk (i := (C.patch t).place 1) hin (by
          rw [show (C.patch r).point (cellRound c' d' 1) = (C.patch r).pushVertex c' d' 1 by
            simp [FlatPatch.pushVertex, (hplace r).2], ← h₁]; rfl)).symm]
  · rcases hin with hin | hin
    exacts [hd'.eq_of_inner hk (i := (C.patch r).place 0) hin (by
        rw [show (C.patch t).point (cellRound c d 0) = (C.patch t).pushVertex c d 0 by
          simp [FlatPatch.pushVertex, (hplace t).1], h₀]; rfl),
      hd'.eq_of_inner hk (i := (C.patch r).place 1) hin (by
        rw [show (C.patch t).point (cellRound c d 1) = (C.patch t).pushVertex c d 1 by
          simp [FlatPatch.pushVertex, (hplace t).2], h₁]; rfl)]

/-- **The door of the first push of a square off the curve** runs from the first to the second new
vertex of a push of its parent. -/
theorem exists_parentPush (hk : 13 ≤ k) (hodd : k % 2 = 1) (ht : P.rank t ≠ 0) :
    ∃ r c d n, C.IsPushData M r c d n ∧ P.rank r < P.rank t ∧
      P.Owns r (P.doorStart t) (P.doorStop t) ∧
      edgePoint k (P.doorStart t) (P.doorStop t) (M.doorOffset P k t) =
        (C.patch r).pushVertex c d 2 ∧
      edgePoint k (P.doorStart t) (P.doorStop t) (M.doorOffset P k t + 1) =
        (C.patch r).pushVertex c d 3 := by
  classical
  obtain ⟨hj₀, hj⟩ := M.doorOffset_bounds P hk t
  set j := M.doorOffset P k t
  have hplace := M.isDoorPlace_doorOffset P hk t
  obtain ⟨r, ho, hlt, hsign⟩ := P.exists_parent_door ht
  obtain ⟨e, hside⟩ := (C.chart r).exists_side _ _
    (show edgeSign sq a.τ r (P.doorStart t) (P.doorStop t) ≠ 0 by rw [hsign]; decide)
  obtain ⟨x, hx, hplace', hset⟩ : ∃ x, x + 2 ≤ k ∧
      M.IsDoorPlace k (C.lower r e) (C.upper r e) x ∧
      ((edgePoint k (P.doorStart t) (P.doorStop t) j =
            (C.patch r).point (borderPoint k e x) ∧
          edgePoint k (P.doorStart t) (P.doorStop t) (j + 1) =
            (C.patch r).point (borderPoint k e (x + 1))) ∨
        (edgePoint k (P.doorStart t) (P.doorStop t) j =
            (C.patch r).point (borderPoint k e (x + 1)) ∧
          edgePoint k (P.doorStart t) (P.doorStop t) (j + 1) =
            (C.patch r).point (borderPoint k e x))) := by
    rcases hside with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · refine ⟨j, by omega, e₁ ▸ e₂ ▸ hplace, .inl ?_⟩
      rw [(C.chart r).point e _ (by omega), (C.chart r).point e _ (by omega), e₁, e₂]
      exact ⟨rfl, rfl⟩
    · refine ⟨k - 1 - j, by omega, ?_, .inr ?_⟩
      · rw [← e₁, ← e₂]
        exact (M.isDoorPlace_swap (by omega)).2 hplace
      · rw [(C.chart r).point e _ (by omega), (C.chart r).point e _ (by omega), e₁, e₂,
          edgePoint_swap (show j ≤ k by omega), edgePoint_swap (show j + 1 ≤ k by omega),
          show k - 1 - j + 1 = k - j by omega, show k - 1 - j = k - (j + 1) by omega]
        exact ⟨rfl, rfl⟩
  have howns : P.Owns r (C.lower r e) (C.upper r e) := by
    rcases hside with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [← e₁, ← e₂]
    exacts [ho, (P.owns_comm _ _ _).1 ho]
  have hseg : C.IsSegment M r e x := .inl ⟨M.isPairStart_of_isDoorPlace hodd hk hplace',
    (M.gets_iff_of_isDoorPlace hplace').2 howns⟩
  refine ⟨r, borderCell k e x, e.opposite, _, .inr ⟨e, x, hseg, rfl, rfl, rfl⟩, hlt, ho, ?_⟩
  obtain ⟨hlt', hnew⟩ := borderCell_newPoints (e := e) (show x < k by omega)
  set c := borderCell k e x
  set X := edgePoint k (P.doorStart t) (P.doorStop t) j
  set Y := edgePoint k (P.doorStart t) (P.doorStop t) (j + 1)
  have hvert : (X = (C.patch r).pushVertex c e.opposite 2 ∧
        Y = (C.patch r).pushVertex c e.opposite 3) ∨
      (X = (C.patch r).pushVertex c e.opposite 3 ∧
        Y = (C.patch r).pushVertex c e.opposite 2) := by
    have h₁ := isNewPoint_iff.1 ((hnew _).2 (.inl rfl))
    have h₂ := isNewPoint_iff.1 ((hnew _).2 (.inr rfl))
    have hne : borderPoint k e x ≠ borderPoint k e (x + 1) := fun he => by
      have := borderPoint_injective he
      omega
    simp only [FlatPatch.pushVertex, FlatPatch.place, C.orient r, if_true, Matrix.cons_val]
    rcases hset with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [e₁, e₂] <;> rcases h₁ with k₁ | k₁ <;>
      rcases h₂ with k₂ | k₂ <;> rw [k₁, k₂] at hne ⊢ <;>
      first | exact absurd rfl hne | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩
  rcases hvert with hv | ⟨hX, hY⟩
  · exact hv
  exfalso
  -- the other way round the square would run along the side
  have hpiece : IsPiece k (P.doorStart t) (P.doorStop t) X Y :=
    ⟨adjacent_of_boundary_ne_zero (right_ne_zero_of_mul
      (hsign.trans_ne (by decide) : edgeSign sq a.τ r (P.doorStart t) (P.doorStop t) ≠ 0)),
      j, by omega, rfl, rfl⟩
  have hround : edgeSign (refinedSquare k sq) (fun x => a.τ x.1) ((C.patch r).cell c) X Y = 1 := by
    have hr : edgeSign (refinedSquare k sq) (fun x => a.τ x.1) ((C.patch r).cell c)
        ((C.patch r).point (cellRound c e.opposite 2))
        ((C.patch r).point (cellRound c e.opposite 3)) = 1 :=
      ((C.patch r).edgeSign_round hlt' e.opposite 2).trans (by rw [C.orient r]; rfl)
    simp only [FlatPatch.pushVertex, FlatPatch.place, C.orient r, if_true, Matrix.cons_val]
      at hX hY
    rw [hX, hY]
    exact hr
  obtain ⟨g, -, hg₂, hg₃⟩ := exists_pieceSection (sq := sq) (τ := a.τ) hpiece
  have hcell : (C.patch r).cell c = g ((C.patch r).cell c).1 := hg₃ _ (by rw [hround]; decide)
  rw [hcell, (C.chart r).fst_cell, hg₂, hsign] at hround
  exact absurd hround (by decide)

/-- **The square pushed is sole free at its new vertices.** -/
theorem IsPushData.isSoleFreeAt (hk : 13 ≤ k) (hodd : k % 2 = 1)
    (h : IsSampledChain lo hi a.S a.next sq a.τ a.lev) (hd : C.IsPushData M t c d n) {w : Vertex}
    (hw : w = (C.patch t).pushVertex c d 2 ∨ w = (C.patch t).pushVertex c d 3) :
    IsSoleFreeAt (refinedSquare k sq) (refinedState k a hS).τ ((C.patch t).cell c) w := by
  have hnot : w ∉ refinedCurve k a.S a.next := by
    rcases hw with rfl | rfl
    exacts [(hd.canPush hk hodd h).notMem.1, (hd.canPush hk hodd h).notMem.2]
  obtain ⟨p, hp, rfl⟩ := (C.patch t).pushVertex_new_iff.1 hw
  obtain ⟨i, rfl⟩ : ∃ i, p = cellRound c d i :=
    (isNewPoint_iff.1 hp).elim (fun e => ⟨2, e⟩) fun e => ⟨3, e⟩
  have hmem := (C.patch t).mem_squareVertices_round (hd.lt C M hk) d i
  have hR := h.refined_of_odd hodd
  obtain ⟨y, hy⟩ := hR.free _ _ hmem hnot
  refine IsFreeAt.isSoleFreeAt (hR.acute _) ?_ hy
  rcases hd.new_cases C M hk hp with hin | ⟨e, m, hm₀, hmk, he, hg⟩ | ⟨e, x, -, he, hm, hsq⟩
  · exact (C.patch t).free c _ hin (FlatPatch.isCellCorner_cellRound c d i)
  · rw [he, (C.chart t).point e m hmk.le] at hmem ⊢
    exact isFreeAt_edgePoint h.injective h.acute
      (VertexPairing.GetsPoint.isAloneAt M P h hg).2 hm₀ hmk ((C.chart t).fst_cell c) hmem
  · rw [he, (C.point_end t e x).1] at hmem ⊢
    obtain ⟨-, -, hlo, hhi⟩ := mated_spec h hm hsq
    refine isFreeAt_scaled h.acute ?_ ((C.chart t).fst_cell c) hmem
    split_ifs
    exacts [hlo.isFreeAt, hhi.isFreeAt]

/-- **Every vertex off the refined curve is new for a push.** -/
theorem exists_pushData_of_mem (C : DoorCharts k sq a hS P) (M : VertexPairing a.S sq a.τ)
    (hk : 13 ≤ k) (hodd : k % 2 = 1) (h : IsSampledChain lo hi a.S a.next sq a.τ a.lev)
    {x : ι × Fin k × Fin k} {v : Vertex} (hv : v ∈ squareVertices (refinedSquare k sq x))
    (hvS : v ∉ refinedCurve k a.S a.next) :
    ∃ r c d n, C.IsPushData M r c d n ∧
      (v = (C.patch r).pushVertex c d 2 ∨ v = (C.patch r).pushVertex c d 3) := by
  obtain ⟨p, hp₁, hp₂, rfl⟩ := (C.chart x.1).exists_point_of_mem rfl hv
  have hsegment : ∀ {r : ι} {e : CellSide} {y m : ℕ}, C.IsSegment M r e y → (m = y ∨ m = y + 1) →
      (C.patch r).point (borderPoint k e m) = (C.patch x.1).point p →
      ∃ r c d n, C.IsPushData M r c d n ∧ ((C.patch x.1).point p = (C.patch r).pushVertex c d 2 ∨
        (C.patch x.1).point p = (C.patch r).pushVertex c d 3) := by
    intro r e y m hs hm he
    refine ⟨r, borderCell k e y, e.opposite, _, .inr ⟨e, y, hs, rfl, rfl, rfl⟩,
      (C.patch r).pushVertex_new_iff.2 ⟨borderPoint k e m, ?_, he.symm⟩⟩
    exact ((borderCell_newPoints (hs.bounds C M hk).1).2 _).2
      (hm.imp (congrArg _) (congrArg _))
  by_cases hin : IsInnerPoint k p
  · obtain ⟨h₁, h₂⟩ := M.doorOffset_bounds P hk x.1
    obtain ⟨c, d, n, hd, hnew⟩ := (C.patch x.1).exists_isRingPush_of_inner hodd (by omega)
      (j := M.doorOffset P k x.1) (by omega) (by omega) hin
    exact ⟨_, c, d, n, .inl hd, hnew⟩
  obtain ⟨e, m, hm, rfl⟩ : ∃ e m, m ≤ k ∧ p = borderPoint k e m := by
    simp only [IsInnerPoint, not_and_or, not_lt] at hin
    obtain ⟨i, j⟩ := p
    rcases hin with e | e | e | e
    exacts [⟨.left, j, hp₂, by simp [borderPoint] at e ⊢; omega⟩,
      ⟨.right, j, hp₂, by simp [borderPoint] at e hp₁ ⊢; omega⟩,
      ⟨.bottom, i, hp₁, by simp [borderPoint] at e ⊢; omega⟩,
      ⟨.top, i, hp₁, by simp [borderPoint] at e hp₂ ⊢; omega⟩]
  set u := C.lower x.1 e
  set w := C.upper x.1 e
  have hne : edgeSign sq a.τ x.1 u w ≠ 0 := (C.chart x.1).side e
  have hpt := (C.chart x.1).point e m hm
  rw [hpt] at hvS hsegment ⊢
  have hadj : Adjacent u w := adjacent_of_boundary_ne_zero (right_ne_zero_of_mul hne)
  by_cases hmid : 0 < m ∧ m < k
  · have hc : curveChain a.S a.next u w = 0 := by
      by_contra hne'
      refine hvS ?_
      by_cases hfwd : u ∈ a.S ∧ a.next u = w
      · have := edgePoint_mem h.curve hfwd.1 (show 0 < k by omega) hm
        rwa [hfwd.2] at this
      · have hback : w ∈ a.S ∧ a.next w = u := by
          by_contra hback
          exact hne' (by simp [curveChain, hfwd, hback])
        rw [edgePoint_swap hm w u]
        have := edgePoint_mem h.curve hback.1 (show 0 < k by omega) (Nat.sub_le k m)
        rwa [hback.2] at this
    obtain ⟨r, hr, -⟩ := M.existsUnique_getsPoint P hodd (by omega) hmid.1 hmid.2 hc hne
    obtain ⟨f, hf⟩ := (C.chart r).exists_side u w
      (VertexPairing.GetsPoint.isAloneAt M P h hr).2.1
    obtain ⟨m', hm', hr', hpt'⟩ : ∃ m', 0 < m' ∧
        M.GetsPoint P k r (C.lower r f) (C.upper r f) m' ∧
        (C.patch r).point (borderPoint k f m') = edgePoint k u w m := by
      rcases hf with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      · exact ⟨m, hmid.1, e₁ ▸ e₂ ▸ hr,
          ((C.chart r).point f m hm).trans (by rw [e₁, e₂])⟩
      · refine ⟨k - m, by omega, ?_, ((C.chart r).point f _ (Nat.sub_le k m)).trans ?_⟩
        · rw [← e₁, ← e₂]
          exact (M.getsPoint_swap P hodd hm).2 hr
        · rw [e₁, e₂, edgePoint_swap hm]
    rcases hr' with ⟨hmated, hend, hsq⟩ | ⟨y, hy, hmy, hg⟩
    · refine hsegment (y := if m' = 1 then 0 else k - 1) (.inr ⟨?_, hmated, hsq.symm⟩)
        (by split_ifs <;> omega) hpt'
      split_ifs <;> omega
    · exact hsegment (.inl ⟨hy, hg⟩) hmy hpt'
  · -- a coarse vertex
    obtain ⟨z, hz, hzu⟩ : ∃ z, edgePoint k u w m = scaled k z ∧ z ∈ squareVertices (sq x.1) := by
      rcases (show m = 0 ∨ m = k by omega) with rfl | rfl
      · exact ⟨u, edgePoint_zero _ _ _,
          mem_squareVertices_of_boundary_ne_zero (right_ne_zero_of_mul hne)⟩
      · exact ⟨w, edgePoint_self _ _ _, mem_squareVertices_of_boundary_ne_zero (u := w) (v := u)
          (by rw [boundary_swap]; exact neg_ne_zero.2 (right_ne_zero_of_mul hne))⟩
    have hzS : z ∉ a.S := fun hzS => hvS (by
      rw [hz, ← edgePoint_zero k z (a.next z)]
      exact edgePoint_mem h.curve hzS (by omega) (Nat.zero_le k))
    obtain ⟨hy, hinv, hsame, hb, -⟩ := M.paired x.1 z hzu hzS
    have hmated : M.IsMated z (M.mate z) := ⟨⟨M.square z, mem_squareVertices_of_boundary_ne_zero hb,
      mem_squareVertices_of_boundary_ne_zero (u := M.mate z) (v := z)
        (by rw [boundary_swap]; exact neg_ne_zero.2 hb)⟩, hzS, hy, rfl⟩
    obtain ⟨f, hf⟩ := (C.chart (M.square z)).exists_side z (M.mate z)
      (mul_ne_zero (Units.ne_zero _) hb)
    rcases hf with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · refine hsegment (y := 0) (m := 0) (.inr ⟨.inl rfl, by rw [← e₁, ← e₂]; exact hmated,
        by rw [← e₁]⟩)
        (.inl rfl) ?_
      rw [(C.chart _).point f 0 (Nat.zero_le k), edgePoint_zero, ← e₁, ← hz]
    · refine hsegment (y := k - 1) (m := k)
        (.inr ⟨.inr (by omega), by rw [← e₁, ← e₂]; exact M.isMated_comm.1 hmated,
          by rw [← e₂, hsame]⟩)
        (.inr (by omega)) ?_
      rw [(C.chart _).point f k le_rfl, edgePoint_self, ← e₁, ← hz]

end DoorCharts

end FloerLinks.Detection
