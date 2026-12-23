/-
Lemmas only: which sides of the cells at the border are on the final curve of a paired forest.
-/
import Canon.Lemmas.FloerLinks.Detection.Forest.PairedForest
import Canon.Lemmas.FloerLinks.Detection.Tongue.ForestPresentation

/-!
# The final curve at the borders of the coarse squares

When all squares of the forest of a paired chain are pushed, a side of a pushed cell is on the
curve unless it is the door of this cell or of the next one
(`FloerLinks.Detection.DoorCharts.curveChain_side_ne_zero`).  So along a side of a coarse square,
away from its ends, the inner sides of cells not pushed are on the curve but next to the door, the
sides across at received points are, and so are the segments of pairs but those of doors.

* `FloerLinks.Detection.DoorCharts.curveChain_innerSide_ne_zero`
* `FloerLinks.Detection.DoorCharts.curveChain_acrossSide_ne_zero`
* `FloerLinks.Detection.DoorCharts.curveChain_pair_ne_zero`
-/

open Grid.Cubical

namespace FloerLinks.Detection

/-- The sides before and after a segment along a side of an array. -/
def CellSide.before : CellSide → CellSide
  | .bottom | .top => .left
  | .left | .right => .bottom

/-- The side after a segment. -/
def CellSide.after : CellSide → CellSide
  | .bottom | .top => .right
  | .left | .right => .top

/-- One side of a cell is a side of that cell only and of the one across it. -/
theorem eq_or_eq_across {c c' : ℕ × ℕ} {s s' : CellSide}
    (h : (cellRound c s 0 = cellRound c' s' 0 ∧ cellRound c s 1 = cellRound c' s' 1) ∨
      (cellRound c s 0 = cellRound c' s' 1 ∧ cellRound c s 1 = cellRound c' s' 0)) :
    (c' = c ∧ s' = s) ∨ (c' = cellAcross c s ∧ s' = s.opposite) := by
  obtain ⟨x, y⟩ := c
  obtain ⟨x', y'⟩ := c'
  cases s <;> cases s' <;>
    simp [cellRound, cellAcross, CellSide.opposite, Prod.ext_iff] at h ⊢ <;> omega

variable {ι : Type*} [Fintype ι] {lo hi : Vertex} {k : ℕ} {sq : ι → Square} {a : TongueState ι}
  {hS : IsCurve a.S a.next} {P : TonguePlan a.S a.next sq a.τ}

/-- The first push of the square enters by the segment at `x` of the edge from `u` to `v`. -/
def VertexPairing.IsDoorAt {S : Finset Vertex} {next : Equiv.Perm Vertex} {τ : ι → ℤˣ}
    (M : VertexPairing S sq τ) (P : TonguePlan S next sq τ) (k : ℕ) (s : ι) (u v : Vertex)
    (x : ℕ) : Prop :=
  (P.doorStart s = u ∧ P.doorStop s = v ∧ M.doorOffset P k s = x) ∨
    (P.doorStart s = v ∧ P.doorStop s = u ∧ M.doorOffset P k s = k - 1 - x)

namespace DoorCharts

variable {C : DoorCharts k sq a hS P} {M : VertexPairing a.S sq a.τ} {hk : 13 ≤ k}
  {hodd : k % 2 = 1} {h : IsSampledChain lo hi a.S a.next sq a.τ a.lev}
  {b : TongueState (ι × Fin k × Fin k)} {t r : ι} {c : ℕ × ℕ} {d : CellSide} {n : ℕ}
  {e : CellSide} {x : ℕ}

open Classical in
/-- **A side of a pushed cell is on the final curve** when it has an inner end and is the door of
neither of its two cells. -/
theorem curveChain_side_ne_zero
    (hb : (C.pairedForest M hk hodd h).IsReached (C.pairedForest M hk hodd h).pushed b)
    (hd : C.IsPushData M t c d n) {s : CellSide} (hs : s ≠ d)
    (hin : IsInnerPoint k (cellRound c s 0) ∨ IsInnerPoint k (cellRound c s 1))
    (hacross : ∀ n', ¬C.IsPushData M t (cellAcross c s) s.opposite n') :
    curveChain b.S b.next ((C.patch t).point (cellRound c s 0))
      ((C.patch t).point (cellRound c s 1)) ≠ 0 := by
  obtain ⟨hmem, -, hend⟩ := hd.spec_eq hk hodd
  set X := (C.patch t).point (cellRound c s 0) with hX
  set Y := (C.patch t).point (cellRound c s 1) with hY
  have hnew : IsNewSide ((C.patch t).pushVertex c d 0) ((C.patch t).pushVertex c d 1)
      ((C.patch t).pushVertex c d 2) ((C.patch t).pushVertex c d 3) X Y ∨
    IsNewSide ((C.patch t).pushVertex c d 0) ((C.patch t).pushVertex c d 1)
      ((C.patch t).pushVertex c d 2) ((C.patch t).pushVertex c d 3) Y X := by
    cases d <;> cases s <;> first
      | exact absurd rfl hs
      | simp [hX, hY, IsNewSide, FlatPatch.pushVertex, FlatPatch.place, C.orient t, cellRound]
  have key : ∀ {u v}, ((u = X ∧ v = Y) ∨ (u = Y ∧ v = X)) →
      IsNewSide ((C.patch t).pushVertex c d 0) ((C.patch t).pushVertex c d 1)
        ((C.patch t).pushVertex c d 2) ((C.patch t).pushVertex c d 3) u v →
      curveChain b.S b.next u v = 1 := by
    intro u v huv hside
    refine hb.curveChain_eq_one (.inr ⟨_, hmem, ?_⟩) fun y hy hy' => ?_
    · change IsNewSide (C.pushEnd M 0 _) (C.pushEnd M 1 _) (C.pushEnd M 2 _) (C.pushEnd M 3 _) u v
      simpa only [hend] using hside
    obtain ⟨t', c', d', n', hd', rfl, -, -, -, hend'⟩ := exists_data hk hodd hy
    change C.pushEnd M 0 _ = u ∧ C.pushEnd M 1 _ = v at hy'
    simp only [hend'] at hy'
    simp only [FlatPatch.pushVertex, FlatPatch.place, C.orient t', if_true, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hy'
    obtain rfl : t' = t := by
      rcases hin with hp | hp <;> rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [(IsPushData.eq_of_inner hk hd' hp hy'.1).symm,
        (IsPushData.eq_of_inner hk hd' hp hy'.2).symm,
        (IsPushData.eq_of_inner hk hd' hp hy'.2).symm,
        (IsPushData.eq_of_inner hk hd' hp hy'.1).symm]
    have hlt := hd.lt C M hk
    have hlt' := hd'.lt C M hk
    have hinj : ∀ i j, (C.patch t').point (cellRound c' d' i) =
        (C.patch t').point (cellRound c s j) → cellRound c' d' i = cellRound c s j := fun i j =>
      (C.patch t').point_inj _ _ (cellRound_le hlt' _ _).1 (cellRound_le hlt' _ _).2
        (cellRound_le hlt _ _).1 (cellRound_le hlt _ _).2
    have hpair : (cellRound c s 0 = cellRound c' d' 0 ∧ cellRound c s 1 = cellRound c' d' 1) ∨
        (cellRound c s 0 = cellRound c' d' 1 ∧ cellRound c s 1 = cellRound c' d' 0) := by
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [.inl ⟨(hinj _ _ hy'.1).symm, (hinj _ _ hy'.2).symm⟩,
        .inr ⟨(hinj _ _ hy'.2).symm, (hinj _ _ hy'.1).symm⟩]
    rcases eq_or_eq_across hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hs (hd'.unique C M hk hodd hd).1
    · exact hacross n' hd'
  rcases hnew with hside | hside
  · rw [key (.inl ⟨rfl, rfl⟩) hside]
    decide
  · rw [curveChain_swap, key (.inr ⟨rfl, rfl⟩) hside]
    decide

/-- The cells at the border pushed sideways are those at corners. -/
theorem not_isPushData_borderCell (hk : 13 ≤ k) (hodd : k % 2 = 1) (hx : 1 ≤ x) (hx' : x + 2 ≤ k)
    (hd : C.IsPushData M t (borderCell k e x) d n) :
    (d = e.opposite ∧ C.IsSegment M t e x) ∨
      (e = .bottom ∧ x = M.doorOffset P k t ∧ d = .bottom) := by
  obtain ⟨h₁, h₂⟩ := M.doorOffset_bounds P hk t
  rcases hd with hd | ⟨f, y, hs, hc, rfl, -⟩
  · obtain ⟨rfl, rfl⟩ := hd.eq_door_of_borderCell (by omega) (by omega) (by omega)
    exact .inr ⟨rfl, rfl,
      (hd.unique (by omega) (by omega) (by omega) (isRingPush_entry k _)).1⟩
  · rcases borderCell_inj (by omega) (show x < k by omega) (hs.bounds C M hk).1 hc with
      ⟨rfl, rfl⟩ | ⟨hx₀, -⟩
    · exact .inl ⟨rfl, hs⟩
    · omega

open Classical in
/-- **The inner side of a cell at the border that is not pushed** is on the final curve, but for
the one next to the door. -/
theorem curveChain_innerSide_ne_zero
    (hb : (C.pairedForest M hk hodd h).IsReached (C.pairedForest M hk hodd h).pushed b)
    (hx : 1 ≤ x) (hx' : x + 2 ≤ k) (hnot : ¬C.IsSegment M t e x)
    (hdoor : e = .bottom → x < M.doorOffset P k t ∨ M.doorOffset P k t + 2 ≤ x) :
    curveChain b.S b.next ((C.patch t).point (cellRound (borderCell k e x) e.opposite 0))
      ((C.patch t).point (cellRound (borderCell k e x) e.opposite 1)) ≠ 0 := by
  obtain ⟨h₁, h₂⟩ := M.doorOffset_bounds P hk t
  obtain ⟨d', r', hring, hd'⟩ : ∃ d' r', IsRingPush k (M.doorOffset P k t)
      (cellAcross (borderCell k e x) e.opposite) d' r' ∧ d' ≠ e := by
    cases e
    · exact exists_ringPush_bottom (by omega) hx hx' (hdoor rfl)
    · simpa [borderCell, CellSide.opposite, cellAcross, show k - 1 - 1 = k - 2 by omega] using
        exists_ringPush_top (j := M.doorOffset P k t) (by omega) hx hx'
    · exact exists_ringPush_left (by omega) hx hx'
    · simpa [borderCell, CellSide.opposite, cellAcross, show k - 1 - 1 = k - 2 by omega] using
        exists_ringPush_right (j := M.doorOffset P k t) (by omega) hx hx'
  have hback : cellAcross (cellAcross (borderCell k e x) e.opposite) e = borderCell k e x := by
    cases e <;> simp [borderCell, CellSide.opposite, cellAcross, Prod.ext_iff] <;> omega
  have hends : cellRound (cellAcross (borderCell k e x) e.opposite) e 0 =
        cellRound (borderCell k e x) e.opposite 1 ∧
      cellRound (cellAcross (borderCell k e x) e.opposite) e 1 =
        cellRound (borderCell k e x) e.opposite 0 := by
    cases e <;> simp [borderCell, CellSide.opposite, cellAcross, cellRound, Prod.ext_iff] <;>
      omega
  have hin : IsInnerPoint k (cellRound (borderCell k e x) e.opposite 0) :=
    (borderCell_spec hx hx').2.2.1
  have := curveChain_side_ne_zero hb (s := e) (.inl hring) hd'.symm
    (.inr (by rw [hends.2]; exact hin)) fun n' hn' => by
      rw [hback] at hn'
      rcases not_isPushData_borderCell hk hodd hx hx' hn' with ⟨-, hs⟩ | ⟨rfl, -, hopp⟩
      · exact hnot hs
      · exact CellSide.noConfusion hopp
  rw [hends.1, hends.2, curveChain_swap, neg_ne_zero] at this
  exact this

open Classical in
/-- **The sides across a received segment** are on the final curve, away from the corners. -/
theorem curveChain_acrossSide_ne_zero
    (hb : (C.pairedForest M hk hodd h).IsReached (C.pairedForest M hk hodd h).pushed b)
    (hs : C.IsSegment M t e x) {s : CellSide}
    (hside : (s = e.before ∧ 2 ≤ x) ∨ (s = e.after ∧ x + 3 ≤ k)) :
    curveChain b.S b.next ((C.patch t).point (cellRound (borderCell k e x) s 0))
      ((C.patch t).point (cellRound (borderCell k e x) s 1)) ≠ 0 := by
  have hxk := (hs.bounds C M hk).1
  refine curveChain_side_ne_zero hb (.inr ⟨e, x, hs, rfl, rfl, rfl⟩) ?_ ?_ fun n' hn' => ?_
  · rcases hside with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases e <;> decide
  · rcases hside with ⟨rfl, hx⟩ | ⟨rfl, hx⟩ <;> cases e <;>
      simp [borderCell, CellSide.before, CellSide.after, cellRound,
        IsInnerPoint] <;> omega
  · obtain ⟨y, hy₁, hy₂, he⟩ : ∃ y, 1 ≤ y ∧ y + 2 ≤ k ∧
        cellAcross (borderCell k e x) s = borderCell k e y := by
      rcases hside with ⟨rfl, hx⟩ | ⟨rfl, hx⟩
      · exact ⟨x - 1, by omega, by omega, by
          cases e <;> simp [borderCell, CellSide.before, cellAcross]⟩
      · exact ⟨x + 1, by omega, by omega, by
          cases e <;> simp [borderCell, CellSide.after, cellAcross]⟩
    rw [he] at hn'
    rcases not_isPushData_borderCell hk hodd hy₁ hy₂ hn' with ⟨hopp, -⟩ | ⟨rfl, -, hopp⟩ <;>
      rcases hside with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      first
        | (revert hopp; cases e <;> decide)
        | (revert hopp; decide)

open Classical in
/-- **The segment of a pair** is on the final curve unless a square enters by it. -/
theorem curveChain_pair_ne_zero
    (hb : (C.pairedForest M hk hodd h).IsReached (C.pairedForest M hk hodd h).pushed b)
    (hpair : M.IsPairStart k (C.lower t e) (C.upper t e) x)
    (hg : M.Gets P k t (C.lower t e) (C.upper t e) x)
    (hno : ∀ s, ¬M.IsDoorAt P k s (C.lower t e) (C.upper t e) x) :
    curveChain b.S b.next (edgePoint k (C.lower t e) (C.upper t e) x)
      (edgePoint k (C.lower t e) (C.upper t e) (x + 1)) ≠ 0 := by
  have hmid : 1 ≤ x ∧ x + 2 ≤ k := by rcases hpair with ⟨_, _, _, _⟩ | ⟨_, _, _⟩ <;> omega
  have hd : C.IsPushData M t (borderCell k e x) e.opposite
      (if x = 0 ∨ x + 1 = k then 6 * k + 2 else 6 * k + 1) :=
    .inr ⟨e, x, .inl ⟨hpair, hg⟩, rfl, rfl, rfl⟩
  obtain ⟨hmem, -, hend⟩ := hd.spec_eq hk hodd
  have hpts : ((C.patch t).pushVertex (borderCell k e x) e.opposite 2 =
        edgePoint k (C.lower t e) (C.upper t e) x ∧
      (C.patch t).pushVertex (borderCell k e x) e.opposite 3 =
        edgePoint k (C.lower t e) (C.upper t e) (x + 1)) ∨
      ((C.patch t).pushVertex (borderCell k e x) e.opposite 2 =
        edgePoint k (C.lower t e) (C.upper t e) (x + 1) ∧
      (C.patch t).pushVertex (borderCell k e x) e.opposite 3 =
        edgePoint k (C.lower t e) (C.upper t e) x) := by
    rw [← (C.chart t).point e x (by omega), ← (C.chart t).point e (x + 1) (by omega)]
    have hcorner : (cellRound (borderCell k e x) e.opposite 2 = borderPoint k e x ∧
        cellRound (borderCell k e x) e.opposite 3 = borderPoint k e (x + 1)) ∨
        (cellRound (borderCell k e x) e.opposite 2 = borderPoint k e (x + 1) ∧
          cellRound (borderCell k e x) e.opposite 3 = borderPoint k e x) := by
      cases e <;> simp [borderCell, borderPoint, CellSide.opposite, cellRound, Prod.ext_iff] <;>
        omega
    simp only [FlatPatch.pushVertex, FlatPatch.place, C.orient t, if_true, Matrix.cons_val]
    rcases hcorner with ⟨e₂, e₃⟩ | ⟨e₂, e₃⟩ <;> rw [e₂, e₃]
    exacts [.inr ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩]
  have key : curveChain b.S b.next ((C.patch t).pushVertex (borderCell k e x) e.opposite 2)
      ((C.patch t).pushVertex (borderCell k e x) e.opposite 3) = 1 := by
    refine hb.curveChain_eq_one (.inr ⟨_, hmem, ?_⟩) fun y hy hy' => ?_
    · change IsNewSide (C.pushEnd M 0 _) (C.pushEnd M 1 _) (C.pushEnd M 2 _) (C.pushEnd M 3 _) _ _
      simp only [hend]
      exact .inr (.inl ⟨rfl, rfl⟩)
    obtain ⟨t', c', d', n', hd', rfl, -, -, -, hend'⟩ := exists_data hk hodd hy
    change C.pushEnd M 0 _ = _ ∧ C.pushEnd M 1 _ = _ at hy'
    simp only [hend'] at hy'
    rcases hd'.door_cases C M hk hodd with ⟨rfl, rfl⟩ | ⟨hin, -⟩
    · obtain ⟨e₀, e₁⟩ := pushVertex_first (C := C) (M := M) hk t'
      rw [e₀, e₁] at hy'
      obtain ⟨hj₀, hj⟩ := M.doorOffset_bounds P hk t'
      have hadj : Adjacent (C.lower t e) (C.upper t e) :=
        adjacent_of_boundary_ne_zero (right_ne_zero_of_mul ((C.chart t).side e))
      have hadj' : Adjacent (P.doorStart t') (P.doorStop t') :=
        adjacent_of_boundary_ne_zero (right_ne_zero_of_mul
          (by rw [P.edgeSign_door]; decide :
            edgeSign sq a.τ t' (P.doorStart t') (P.doorStop t') ≠ 0))
      rcases hpts with ⟨p₂, p₃⟩ | ⟨p₂, p₃⟩ <;> rw [p₂, p₃] at hy' <;>
        rcases eq_or_eq_of_edgePoint_eq hadj' hadj (m := M.doorOffset P k t') (by omega) (by omega)
          (by omega) hy'.1 with ⟨a₁, a₂, a₃⟩ | ⟨a₁, a₂, a₃⟩ <;>
        rcases eq_or_eq_of_edgePoint_eq hadj' hadj (m := M.doorOffset P k t' + 1) (by omega)
          (by omega) (by omega) hy'.2 with ⟨b₁, b₂, b₃⟩ | ⟨b₁, b₂, b₃⟩
      all_goals first
        | omega
        | exact hno t' (.inl ⟨a₁, a₂, by omega⟩)
        | exact hno t' (.inr ⟨a₁, a₂, by omega⟩)
    · simp only [FlatPatch.pushVertex, FlatPatch.place, C.orient t', C.orient t, if_true,
        Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one] at hy'
      rcases hin with hp | hp
      · obtain rfl : t' = t := hd.eq_of_inner hk hp hy'.1.symm
        have heq := (C.patch t').point_inj _ _ (cellRound_le (hd'.lt C M hk) _ _).1
          (cellRound_le (hd'.lt C M hk) _ _).2 (cellRound_le (hd.lt C M hk) _ _).1
          (cellRound_le (hd.lt C M hk) _ _).2 hy'.1
        obtain ⟨m, hm⟩ : ∃ m, cellRound (borderCell k e x) e.opposite _ = borderPoint k e m :=
          (((borderCell_newPoints (show x < k by omega)).2 _).1
            (isNewPoint_iff.2 (.inr rfl))).elim (fun he => ⟨_, he⟩) fun he => ⟨_, he⟩
        exact not_isInnerPoint_borderPoint (hm ▸ heq ▸ hp)
      · obtain rfl : t' = t := hd.eq_of_inner hk hp hy'.2.symm
        have heq := (C.patch t').point_inj _ _ (cellRound_le (hd'.lt C M hk) _ _).1
          (cellRound_le (hd'.lt C M hk) _ _).2 (cellRound_le (hd.lt C M hk) _ _).1
          (cellRound_le (hd.lt C M hk) _ _).2 hy'.2
        obtain ⟨m, hm⟩ : ∃ m, cellRound (borderCell k e x) e.opposite _ = borderPoint k e m :=
          (((borderCell_newPoints (show x < k by omega)).2 _).1
            (isNewPoint_iff.2 (.inl rfl))).elim (fun he => ⟨_, he⟩) fun he => ⟨_, he⟩
        exact not_isInnerPoint_borderPoint (hm ▸ heq ▸ hp)
  rcases hpts with ⟨p₂, p₃⟩ | ⟨p₂, p₃⟩ <;> rw [p₂, p₃] at key
  · rw [key]; decide
  · rw [curveChain_swap, key]; decide

end DoorCharts

end FloerLinks.Detection
