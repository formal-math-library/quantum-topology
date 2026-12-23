/-
Lemmas only: the cells along a side of a coarse square of a paired forest lie on no cycle.
-/
import Canon.Lemmas.FloerLinks.Detection.Forest.DeadSides
import Canon.Lemmas.FloerLinks.Detection.Forest.PairedCurve

/-!
# Cells along the sides of the coarse squares

In the final state of the forest of a paired chain the cell at the door of a square and the cells of
the received pairs have two opposite sides on the curve
(`FloerLinks.Detection.DoorCharts.not_isOnCycle_entry`).  Every other cell at a pair has its
inner side on the curve and its outer one dead, as the segment is on the curve or has just such
cells across (`FloerLinks.Detection.DoorCharts.isDeadSide_outer`).  Between two pairs both
radial sides are dead.  So away from the ends of a side no cell is on a cycle of dual arrows
(`FloerLinks.Detection.DoorCharts.not_isOnCycle_borderCell`).
-/

open Grid.Cubical

namespace FloerLinks.Detection

open FloerLinks.Lattice (octantFace)

/-- The outer side of a cell at the border joins the ends of its segment. -/
theorem cellRound_borderCell {k x : ℕ} (e : CellSide) (hx : x < k) :
    (cellRound (borderCell k e x) e 0 = borderPoint k e x ∧
        cellRound (borderCell k e x) e 1 = borderPoint k e (x + 1)) ∨
      (cellRound (borderCell k e x) e 0 = borderPoint k e (x + 1) ∧
        cellRound (borderCell k e x) e 1 = borderPoint k e x) := by
  cases e <;> simp [borderCell, borderPoint, cellRound, Prod.ext_iff] <;> omega

/-- Neighbours at the border share a radial side. -/
theorem cellRound_after_borderCell (k x : ℕ) (e : CellSide) :
    cellAcross (borderCell k e x) e.after = borderCell k e (x + 1) ∧
      cellAcross (borderCell k e (x + 1)) e.before = borderCell k e x ∧
      cellRound (borderCell k e x) e.after 0 = cellRound (borderCell k e (x + 1)) e.before 1 ∧
      cellRound (borderCell k e x) e.after 1 = cellRound (borderCell k e (x + 1)) e.before 0 := by
  cases e <;> simp [borderCell, CellSide.before, CellSide.after, cellAcross, cellRound]

/-- The radial sides of a cell at the border are opposite, each with an inner end. -/
theorem radial_spec {k x : ℕ} (e : CellSide) :
    e.before.opposite = e.after ∧
      (1 ≤ x → x + 2 ≤ k →
        (IsInnerPoint k (cellRound (borderCell k e x) e.before 0) ∨
          IsInnerPoint k (cellRound (borderCell k e x) e.before 1)) ∧
        (IsInnerPoint k (cellRound (borderCell k e x) e.after 0) ∨
          IsInnerPoint k (cellRound (borderCell k e x) e.after 1))) := by
  cases e <;> refine ⟨rfl, fun h h' => ?_⟩ <;>
    simp [borderCell, CellSide.before, CellSide.after, cellRound, IsInnerPoint] <;> omega

/-- One of two neighbouring places is that of a pair. -/
theorem VertexPairing.isPairStart_near {ι : Type*} {S : Finset Vertex} {sq : ι → Square}
    {τ : ι → ℤˣ} (M : VertexPairing S sq τ) {k x : ℕ} {u v : Vertex} (hk : k % 2 = 1)
    (hx : 2 ≤ x) (hx' : x + 3 ≤ k) :
    M.IsPairStart k u v x ∨ (M.IsPairStart k u v (x - 1) ∧ M.IsPairStart k u v (x + 1)) := by
  by_cases hm : M.IsMated u v
  · by_cases h : x % 2 = 0
    · exact .inl (.inl ⟨hm, h, hx, hx'⟩)
    · exact .inr ⟨.inl ⟨hm, by omega, by omega, by omega⟩, .inl ⟨hm, by omega, by omega, by omega⟩⟩
  · by_cases h : x % 2 = 1
    · exact .inl (.inr ⟨hm, h, by omega⟩)
    · exact .inr ⟨.inr ⟨hm, by omega, by omega⟩, .inr ⟨hm, by omega, by omega⟩⟩

variable {ι : Type*} [Fintype ι] {lo hi : Vertex} {k : ℕ} {sq : ι → Square} {a : TongueState ι}
  {hS : IsCurve a.S a.next} {P : TonguePlan a.S a.next sq a.τ}

open Classical in
omit [Fintype ι] in
/-- An edge off the curve has at most three squares. -/
theorem IsSampledChain.eq_or_eq_or_eq [Fintype ι]
    (h : IsSampledChain lo hi a.S a.next sq a.τ a.lev) {u v : Vertex}
    (hc : curveChain a.S a.next u v = 0) {p q r y : ι} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hp : edgeSign sq a.τ p u v ≠ 0) (hq : edgeSign sq a.τ q u v ≠ 0)
    (hr : edgeSign sq a.τ r u v ≠ 0) (hy : edgeSign sq a.τ y u v ≠ 0) :
    y = p ∨ y = q ∨ y = r := by
  obtain ⟨A, B, -, -, -, hothers⟩ := h.edges u v p hc hp
  obtain ⟨E, hE⟩ : ∃ E, ∀ z, edgeSign sq a.τ z u v ≠ 0 → z = A ∨ z = B ∨ z = E := by
    by_cases hex : ∃ E, edgeSign sq a.τ E u v ≠ 0 ∧ E ≠ A ∧ E ≠ B
    · obtain ⟨E, hE₀, hA, hB⟩ := hex
      exact ⟨E, (hothers E hE₀ hA hB).2⟩
    · exact ⟨A, fun z hz => or_iff_not_imp_left.2 fun h₁ => .inl
        (by_contra fun h₂ => hex ⟨z, hz, h₁, h₂⟩)⟩
  by_contra hn
  push Not at hn
  have hsub : ({y, p, q, r} : Finset ι) ⊆ {A, B, E} := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with rfl | rfl | rfl | rfl
    exacts [hE _ hy, hE _ hp, hE _ hq, hE _ hr]
  have h₁ := (Finset.card_le_card hsub).trans Finset.card_le_three
  rw [Finset.card_eq_four.2 ⟨y, p, q, r, hn.1, hn.2.1, hn.2.2, hpq, hpr, hqr, rfl⟩] at h₁
  omega

namespace DoorCharts

variable {C : DoorCharts k sq a hS P} {M : VertexPairing a.S sq a.τ} {hk : 13 ≤ k}
  {hodd : k % 2 = 1} {h : IsSampledChain lo hi a.S a.next sq a.τ a.lev}
  {b : TongueState (ι × Fin k × Fin k)} {t : ι} {e : CellSide} {x : ℕ}

omit [Fintype ι] in
/-- A side of a square is named by one side of its chart, in one direction. -/
theorem eq_of_lower_upper (C : DoorCharts k sq a hS P) (hk : 0 < k) {t : ι} {e e' : CellSide} :
    (C.lower t e = C.lower t e' → C.upper t e = C.upper t e' → e = e') ∧
      ¬(C.lower t e = C.upper t e' ∧ C.upper t e = C.lower t e') := by
  have key : ∀ {i j m n : ℕ}, i ≤ k → j ≤ k → m ≤ k → n ≤ k →
      edgePoint k (C.lower t e) (C.upper t e) i = edgePoint k (C.lower t e') (C.upper t e') m →
      edgePoint k (C.lower t e) (C.upper t e) j = edgePoint k (C.lower t e') (C.upper t e') n →
      borderPoint k e i = borderPoint k e' m ∧ borderPoint k e j = borderPoint k e' n := by
    intro i j m n hi hj hm hn h₁ h₂
    rw [← (C.chart t).point e i hi, ← (C.chart t).point e' m hm] at h₁
    rw [← (C.chart t).point e j hj, ← (C.chart t).point e' n hn] at h₂
    exact ⟨(C.patch t).point_inj _ _ (borderPoint_le hi).1 (borderPoint_le hi).2
        (borderPoint_le hm).1 (borderPoint_le hm).2 h₁,
      (C.patch t).point_inj _ _ (borderPoint_le hj).1 (borderPoint_le hj).2
        (borderPoint_le hn).1 (borderPoint_le hn).2 h₂⟩
  constructor
  · intro h₁ h₂
    obtain ⟨b₁, b₂⟩ := key (Nat.zero_le k) le_rfl (Nat.zero_le k) le_rfl
      (by rw [edgePoint_zero, edgePoint_zero, h₁]) (by rw [edgePoint_self, edgePoint_self, h₂])
    cases e <;> cases e' <;> simp [borderPoint] at b₁ b₂ ⊢ <;> omega
  · rintro ⟨h₁, h₂⟩
    obtain ⟨b₁, b₂⟩ := key (Nat.zero_le k) le_rfl le_rfl (Nat.zero_le k)
      (by rw [edgePoint_zero, edgePoint_self, h₁]) (by rw [edgePoint_self, edgePoint_zero, h₂])
    cases e <;> cases e' <;> simp [borderPoint] at b₁ b₂ <;> omega

omit [Fintype ι] in
/-- The outer side of a cell at the border is the piece of its segment. -/
theorem point_cellRound_borderCell (C : DoorCharts k sq a hS P) (hx : x < k) :
    ((C.patch t).point (cellRound (borderCell k e x) e 0) =
        edgePoint k (C.lower t e) (C.upper t e) x ∧
      (C.patch t).point (cellRound (borderCell k e x) e 1) =
        edgePoint k (C.lower t e) (C.upper t e) (x + 1)) ∨
      ((C.patch t).point (cellRound (borderCell k e x) e 0) =
        edgePoint k (C.lower t e) (C.upper t e) (x + 1) ∧
      (C.patch t).point (cellRound (borderCell k e x) e 1) =
        edgePoint k (C.lower t e) (C.upper t e) x) := by
  rcases cellRound_borderCell e hx with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩ <;>
    rw [e₀, e₁, (C.chart t).point e _ (by omega), (C.chart t).point e _ (by omega)]
  exacts [.inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩]

omit [Fintype ι] in
/-- A refined square at a piece of an edge is the cell at that segment of its square. -/
theorem exists_borderCell_of_piece (C : DoorCharts k sq a hS P) {u v : Vertex}
    (huv : Adjacent u v) (hx : x < k) {y : ι × Fin k × Fin k}
    (hy : (refinedSquare k sq y).boundary (edgePoint k u v x) (edgePoint k u v (x + 1)) ≠ 0) :
    edgeSign sq a.τ y.1 u v ≠ 0 ∧ ∃ e' x', x' < k ∧
      y = (C.patch y.1).cell (borderCell k e' x') ∧
      ((C.lower y.1 e' = u ∧ C.upper y.1 e' = v ∧ x' = x) ∨
        (C.lower y.1 e' = v ∧ C.upper y.1 e' = u ∧ x' = k - 1 - x)) := by
  obtain ⟨g, hg₁, hg₂, hg₃⟩ := exists_pieceSection (sq := sq) (τ := a.τ)
    (show IsPiece k u v (edgePoint k u v x) (edgePoint k u v (x + 1)) from
      ⟨huv, x, hx, rfl, rfl⟩)
  have hne := (edgeSign_ne_zero_iff (fun z => a.τ z.1) y _ _).2 hy
  have hgy := hg₃ y hne
  have hs : edgeSign sq a.τ y.1 u v ≠ 0 := by rwa [hgy, hg₂] at hne
  obtain ⟨e', x', hx', hpos, hpts⟩ : ∃ e' x', x' < k ∧
      ((C.lower y.1 e' = u ∧ C.upper y.1 e' = v ∧ x' = x) ∨
        (C.lower y.1 e' = v ∧ C.upper y.1 e' = u ∧ x' = k - 1 - x)) ∧
      ((edgePoint k (C.lower y.1 e') (C.upper y.1 e') x' = edgePoint k u v x ∧
          edgePoint k (C.lower y.1 e') (C.upper y.1 e') (x' + 1) = edgePoint k u v (x + 1)) ∨
        (edgePoint k (C.lower y.1 e') (C.upper y.1 e') x' = edgePoint k u v (x + 1) ∧
          edgePoint k (C.lower y.1 e') (C.upper y.1 e') (x' + 1) = edgePoint k u v x)) := by
    obtain ⟨e', ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩⟩ := (C.chart y.1).exists_side _ _ hs
    · refine ⟨e', x, hx, .inl ⟨e₁.symm, e₂.symm, rfl⟩, .inl ?_⟩
      rw [← e₁, ← e₂]
      exact ⟨rfl, rfl⟩
    · refine ⟨e', k - 1 - x, by omega, .inr ⟨e₂.symm, e₁.symm, rfl⟩, .inr ?_⟩
      rw [← e₁, ← e₂, edgePoint_swap (show k - 1 - x ≤ k by omega) u v,
        edgePoint_swap (show k - 1 - x + 1 ≤ k by omega) u v,
        show k - (k - 1 - x) = x + 1 by omega, show k - (k - 1 - x + 1) = x by omega]
      exact ⟨rfl, rfl⟩
  refine ⟨hs, e', x', hx', ?_, hpos⟩
  set z := (C.patch y.1).cell (borderCell k e' x')
  have hb := (C.patch y.1).boundary_side_ne_zero (borderCell_newPoints (e := e') hx').1 e'
  have hz : (refinedSquare k sq z).boundary (edgePoint k u v x) (edgePoint k u v (x + 1)) ≠ 0 := by
    have hswap : (refinedSquare k sq z).boundary (edgePoint k u v (x + 1)) (edgePoint k u v x) ≠ 0 →
        (refinedSquare k sq z).boundary (edgePoint k u v x) (edgePoint k u v (x + 1)) ≠ 0 :=
      fun hb => by rw [boundary_swap]; exact neg_ne_zero.2 hb
    rcases C.point_cellRound_borderCell (t := y.1) (e := e') hx' with ⟨p₀, p₁⟩ | ⟨p₀, p₁⟩ <;>
      rw [p₀, p₁] at hb <;> rcases hpts with ⟨q₀, q₁⟩ | ⟨q₀, q₁⟩ <;> rw [q₀, q₁] at hb <;>
      first | exact hb | exact hswap hb
  have := hg₃ z ((edgeSign_ne_zero_iff (fun z => a.τ z.1) z _ _).2 hz)
  rw [(C.chart y.1).fst_cell] at this
  exact hgy.trans this.symm

open Classical in
/-- **The cell at the door of a square is on no cycle.** -/
theorem not_isOnCycle_entry
    (hb : (C.pairedForest M hk hodd h).IsReached (C.pairedForest M hk hodd h).pushed b) (t : ι) :
    ¬IsOnCycle (refinedSquare k sq) b
      ((C.patch t).cell (borderCell k .bottom (M.doorOffset P k t))) := by
  obtain ⟨h₁, h₂⟩ := M.doorOffset_bounds P hk t
  set j := M.doorOffset P k t
  have hd : C.IsPushData M t (j, 0) .bottom _ := .inl (isRingPush_entry k j)
  refine (C.patch t).not_isOnCycle (c := (j, 0)) (d := .left) ⟨by omega, by omega⟩
    (isDeadSide_of_curve (curveChain_side_ne_zero hb hd (by decide) ?_ fun n' hn' => ?_))
    (isDeadSide_of_curve (curveChain_side_ne_zero hb hd (by decide) ?_ fun n' hn' => ?_))
  · simp [cellRound, IsInnerPoint]
    omega
  · rcases not_isPushData_borderCell (e := .bottom) (x := j - 1) hk hodd (by omega) (by omega)
      (by simpa [borderCell, cellAcross] using hn') with ⟨h, -⟩ | ⟨-, -, h⟩ <;>
      exact absurd h (by decide)
  · simp [cellRound, CellSide.opposite, IsInnerPoint]
    omega
  · rcases not_isPushData_borderCell (e := .bottom) (x := j + 1) hk hodd (by omega) (by omega)
      (by simpa [borderCell, cellAcross, CellSide.opposite] using hn') with ⟨h, -⟩ | ⟨-, -, h⟩ <;>
      exact absurd h (by decide)

open Classical in
/-- **A received segment off the corners is on no cycle.** -/
theorem not_isOnCycle_segment
    (hb : (C.pairedForest M hk hodd h).IsReached (C.pairedForest M hk hodd h).pushed b)
    (hs : C.IsSegment M t e x) (hx : 2 ≤ x) (hx' : x + 3 ≤ k) :
    ¬IsOnCycle (refinedSquare k sq) b ((C.patch t).cell (borderCell k e x)) :=
  (C.patch t).not_isOnCycle (d := e.before) (borderCell_newPoints (show x < k by omega)).1
    (isDeadSide_of_curve (curveChain_acrossSide_ne_zero hb hs (.inl ⟨rfl, hx⟩)))
    ((radial_spec (k := k) (x := x) e).1.symm ▸
      isDeadSide_of_curve (curveChain_acrossSide_ne_zero hb hs (.inr ⟨rfl, hx'⟩)))

open Classical in
/-- **A segment of the curve stays on it** unless a square enters by it. -/
theorem curveChain_piece_ne_zero
    (hb : (C.pairedForest M hk hodd h).IsReached (C.pairedForest M hk hodd h).pushed b)
    {u v : Vertex} (hc : curveChain a.S a.next u v ≠ 0) (hx : x < k)
    (hno : ∀ s, ¬M.IsDoorAt P k s u v x) :
    curveChain b.S b.next (edgePoint k u v x) (edgePoint k u v (x + 1)) ≠ 0 := by
  have key : ∀ {u v : Vertex} {x : ℕ}, u ∈ a.S → a.next u = v → x < k →
      (∀ s, ¬M.IsDoorAt P k s u v x) →
      curveChain b.S b.next (edgePoint k u v x) (edgePoint k u v (x + 1)) = 1 := by
    intro u v x hu huv hx hno
    subst huv
    refine hb.curveChain_eq_one (.inl ⟨edgePoint_mem hS hu (by omega) hx.le,
      refinedNext_edgePoint hS hu hx⟩) fun r hr hr' => ?_
    obtain ⟨t', c', d', n', hd', rfl, -, -, -, hend'⟩ := exists_data hk hodd hr
    change C.pushEnd M 0 _ = _ ∧ C.pushEnd M 1 _ = _ at hr'
    simp only [hend'] at hr'
    rcases hd'.door_cases C M hk hodd with ⟨rfl, rfl⟩ | ⟨hin, -⟩
    · obtain ⟨e₀, e₁⟩ := pushVertex_first (C := C) (M := M) hk t'
      rw [e₀, e₁] at hr'
      obtain ⟨hj₀, hj⟩ := M.doorOffset_bounds P hk t'
      have hadj' : Adjacent (P.doorStart t') (P.doorStop t') :=
        adjacent_of_boundary_ne_zero (right_ne_zero_of_mul
          (by rw [P.edgeSign_door]; decide :
            edgeSign sq a.τ t' (P.doorStart t') (P.doorStop t') ≠ 0))
      rcases eq_or_eq_of_edgePoint_eq hadj' (hS.adjacent u hu) (by omega) (by omega)
          (by omega) hr'.1 with ⟨a₁, a₂, a₃⟩ | ⟨a₁, a₂, a₃⟩ <;>
        rcases eq_or_eq_of_edgePoint_eq hadj' (hS.adjacent u hu) (m := M.doorOffset P k t' + 1)
          (by omega) (by omega) (by omega) hr'.2 with ⟨b₁, b₂, b₃⟩ | ⟨b₁, b₂, b₃⟩ <;>
        first
          | omega
          | exact hno t' (.inl ⟨a₁, a₂, by omega⟩)
    · simp only [FlatPatch.pushVertex, FlatPatch.place, C.orient t', if_true,
        Matrix.cons_val_zero, Matrix.cons_val_one] at hr'
      rcases hin with hin | hin
      exacts [(C.patch t').notMem _ hin (hr'.1 ▸ edgePoint_mem hS hu (by omega) hx.le),
        (C.patch t').notMem _ hin (hr'.2 ▸ edgePoint_mem hS hu (by omega) hx)]
  by_cases hfwd : u ∈ a.S ∧ a.next u = v
  · rw [key hfwd.1 hfwd.2 hx hno]
    decide
  obtain ⟨hv, hvu⟩ : v ∈ a.S ∧ a.next v = u := by
    by_contra hn
    exact hc (by rw [curveChain, if_neg hfwd, if_neg hn, sub_zero])
  have := key (x := k - 1 - x) hv hvu (by omega) fun s hs => hno s (by
    rcases hs with ⟨a₁, a₂, a₃⟩ | ⟨a₁, a₂, a₃⟩
    exacts [.inr ⟨a₁, a₂, a₃⟩, .inl ⟨a₁, a₂, by omega⟩])
  rw [edgePoint_swap (show k - 1 - x ≤ k by omega) u v,
    edgePoint_swap (show k - 1 - x + 1 ≤ k by omega) u v,
    show k - (k - 1 - x) = x + 1 by omega, show k - (k - 1 - x + 1) = x by omega,
    curveChain_swap] at this
  intro h0
  rw [h0] at this
  exact absurd this (by decide)

open Classical in
/-- **The segment of a pair that another square receives is dead.** -/
theorem isDeadSide_outer
    (hb : (C.pairedForest M hk hodd h).IsReached (C.pairedForest M hk hodd h).pushed b)
    (hpair : M.IsPairStart k (C.lower t e) (C.upper t e) x) (hnot : ¬C.IsSegment M t e x)
    (hdoor : ¬(e = .bottom ∧ x = M.doorOffset P k t)) :
    IsDeadSide (refinedSquare k sq) b ((C.patch t).cell (borderCell k e x))
      ((C.patch t).point (cellRound (borderCell k e x) e 0))
      ((C.patch t).point (cellRound (borderCell k e x) e 1)) := by
  have hx : x + 2 ≤ k := by rcases hpair with ⟨_, _, _, _⟩ | ⟨_, _, _⟩ <;> omega
  set u := C.lower t e with hu
  set v := C.upper t e with hv
  suffices key : IsDeadSide (refinedSquare k sq) b ((C.patch t).cell (borderCell k e x))
      (edgePoint k u v x) (edgePoint k u v (x + 1)) by
    rcases C.point_cellRound_borderCell (t := t) (e := e) (show x < k by omega) with
      ⟨p₀, p₁⟩ | ⟨p₀, p₁⟩ <;> rw [p₀, p₁]
    exacts [key, key.comm]
  have hst : edgeSign sq a.τ t u v ≠ 0 := (C.chart t).side e
  have hadj : Adjacent u v := adjacent_of_boundary_ne_zero (right_ne_zero_of_mul hst)
  by_cases hex : ∃ s, M.IsDoorAt P k s u v x
  · -- the squares there are the receiver, those entering and `t`
    obtain ⟨s, hs⟩ := hex
    have hts : t ≠ s := fun hts => by
      subst hts
      rcases hs with ⟨a₁, a₂, a₃⟩ | ⟨a₁, a₂, -⟩
      · refine hdoor ⟨?_, a₃.symm⟩
        refine ((C.eq_of_lower_upper (t := t) (e := .bottom) (e' := e) (by omega)).1 ?_ ?_).symm
        · rw [C.lower_bottom, a₁, hu]
        · rw [C.upper_bottom, a₂, hv]
      · exact (C.eq_of_lower_upper (e := .bottom) (e' := e) (by omega)).2
          ⟨by rw [C.lower_bottom, a₁, hv], by rw [C.upper_bottom, a₂, hu]⟩
    have hss : edgeSign sq a.τ s u v ≠ 0 := by
      rcases hs with ⟨a₁, a₂, -⟩ | ⟨a₁, a₂, -⟩
      · rw [← a₁, ← a₂, P.edgeSign_door]
        decide
      · rw [edgeSign_swap, ← a₁, ← a₂, P.edgeSign_door]
        decide
    intro y hy _
    obtain ⟨hys, e', x', hx', hcell, hpos⟩ :=
      C.exists_borderCell_of_piece hadj (show x < k by omega) hy.boundary_ne_zero.2
    have hyt : y.1 ≠ t := fun he => by
      obtain ⟨t', c₁, c₂⟩ := y
      change t' = t at he
      subst he
      refine hy.ne (hcell.trans ?_).symm
      rcases hpos with ⟨a₁, a₂, a₃⟩ | ⟨a₁, a₂, -⟩
      · obtain rfl := (C.eq_of_lower_upper (e := e') (e' := e) (by omega)).1
          (a₁.trans hu) (a₂.trans hv)
        rw [a₃]
      · exact ((C.eq_of_lower_upper (e := e') (e' := e) (by omega)).2
          ⟨a₁.trans hv, a₂.trans hu⟩).elim
    have hentry : y.1 = s → ¬IsOnCycle (refinedSquare k sq) b y := fun he => by
      subst he
      obtain ⟨rfl, rfl⟩ : e' = .bottom ∧ x' = M.doorOffset P k y.1 := by
        have hb' := C.eq_of_lower_upper (t := y.1) (e := e') (e' := .bottom)
          (show 0 < k by omega)
        rw [C.lower_bottom, C.upper_bottom] at hb'
        rcases hs with ⟨a₁, a₂, a₃⟩ | ⟨a₁, a₂, a₃⟩ <;>
          rcases hpos with ⟨b₁, b₂, b₃⟩ | ⟨b₁, b₂, b₃⟩ <;>
          first
            | exact ⟨hb'.1 (b₁.trans a₁.symm) (b₂.trans a₂.symm), b₃.trans a₃.symm⟩
            | exact (hb'.2 ⟨b₁.trans a₂.symm, b₂.trans a₁.symm⟩).elim
      rw [hcell]
      exact not_isOnCycle_entry hb y.1
    by_cases hc : curveChain a.S a.next u v = 0
    · obtain ⟨r, hr, -⟩ := M.existsUnique_gets P (k := k) (x := x) (by omega) hc hst
      have hrt : r ≠ t := fun he => hnot (.inl ⟨hpair, (he ▸ hr : M.Gets P k t u v x)⟩)
      have hrs : r ≠ s := fun he => by
        subst he
        rcases hs with ⟨a₁, a₂, a₃⟩ | ⟨a₁, a₂, a₃⟩ <;>
          refine M.not_gets_doorOffset P hk r ?_ <;> rw [a₁, a₂, a₃]
        exacts [hr, (M.gets_swap P hx).2 hr]
      rcases h.eq_or_eq_or_eq hc hrt hrs hts (hr.edgeSign_ne_zero M) hst hss hys with he | he | he
      · subst he
        have hseg : C.IsSegment M y.1 e' x' := .inl (by
          rcases hpos with ⟨a₁, a₂, a₃⟩ | ⟨a₁, a₂, a₃⟩ <;> rw [a₁, a₂, a₃]
          exacts [⟨hpair, hr⟩, ⟨M.isPairStart_swap hodd hpair, (M.gets_swap P hx).2 hr⟩])
        rw [hcell]
        obtain ⟨hj₀, hj⟩ := M.doorOffset_bounds P hk s
        refine not_isOnCycle_segment hb hseg ?_ ?_ <;>
          rcases hs with ⟨-, -, a₃⟩ | ⟨-, -, a₃⟩ <;>
          rcases hpos with ⟨-, -, b₃⟩ | ⟨-, -, b₃⟩ <;> omega
      exacts [absurd he hyt, hentry he]
    · obtain ⟨t₀, t₁, -, -, -, -, hall⟩ := h.knot u v hc
      refine hentry ?_
      rcases hall t hst with rfl | rfl <;> rcases hall s hss with rfl | rfl <;>
        rcases hall y.1 hys with e₁ | e₁ <;>
        first | exact e₁ | exact absurd rfl hts | exact absurd e₁ hyt
  · push Not at hex
    refine isDeadSide_of_curve ?_
    by_cases hc : curveChain a.S a.next u v = 0
    · obtain ⟨r, hr, -⟩ := M.existsUnique_gets P (k := k) (x := x) (by omega) hc hst
      obtain ⟨e', ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩⟩ := (C.chart r).exists_side u v (hr.edgeSign_ne_zero M)
      · rw [e₁, e₂] at hpair hr hex ⊢
        exact curveChain_pair_ne_zero hb hpair hr hex
      · have hpair' := M.isPairStart_swap hodd hpair
        have hr' := (M.gets_swap P hx).2 hr
        rw [e₁, e₂] at hpair' hr'
        have := curveChain_pair_ne_zero hb hpair' hr' fun s hs => hex s (by
          rw [e₁, e₂]
          rcases hs with ⟨a₁, a₂, a₃⟩ | ⟨a₁, a₂, a₃⟩
          exacts [.inr ⟨a₁, a₂, a₃⟩, .inl ⟨a₁, a₂, by omega⟩])
        rw [← e₁, ← e₂, edgePoint_swap (show k - 1 - x ≤ k by omega) u v,
          edgePoint_swap (show k - 1 - x + 1 ≤ k by omega) u v,
          show k - (k - 1 - x) = x + 1 by omega, show k - (k - 1 - x + 1) = x by omega,
          curveChain_swap, neg_ne_zero] at this
        exact this
    · exact curveChain_piece_ne_zero hb hc (by omega) hex

open Classical in
/-- **A cell at a pair that the square does not receive is on no cycle.** -/
theorem not_isOnCycle_pair
    (hb : (C.pairedForest M hk hodd h).IsReached (C.pairedForest M hk hodd h).pushed b)
    (hpair : M.IsPairStart k (C.lower t e) (C.upper t e) x) (hnot : ¬C.IsSegment M t e x) :
    ¬IsOnCycle (refinedSquare k sq) b ((C.patch t).cell (borderCell k e x)) := by
  by_cases hdoor : e = .bottom ∧ x = M.doorOffset P k t
  · obtain ⟨rfl, rfl⟩ := hdoor
    exact not_isOnCycle_entry hb t
  have hx : 1 ≤ x ∧ x + 2 ≤ k := by rcases hpair with ⟨_, _, _, _⟩ | ⟨_, _, _⟩ <;> omega
  refine (C.patch t).not_isOnCycle (d := e) (borderCell_newPoints (show x < k by omega)).1
    (isDeadSide_outer hb hpair hnot hdoor)
    (isDeadSide_of_curve (curveChain_innerSide_ne_zero hb hx.1 hx.2 hnot fun he => ?_))
  subst he
  have hne : x ≠ M.doorOffset P k t := fun he => hdoor ⟨rfl, he⟩
  rw [C.lower_bottom, C.upper_bottom] at hpair
  have hplace := M.isPairStart_of_isDoorPlace hodd hk (M.isDoorPlace_doorOffset P hk t)
  rcases hpair with ⟨hm, _, _, _⟩ | ⟨hm, _, _⟩ <;>
    rcases hplace with ⟨hm', _, _, _⟩ | ⟨hm', _, _⟩ <;>
    first | exact absurd hm hm' | exact absurd hm' hm | omega

open Classical in
/-- **Off the ends of a side no cell at the border is on a cycle.** -/
theorem not_isOnCycle_borderCell
    (hb : (C.pairedForest M hk hodd h).IsReached (C.pairedForest M hk hodd h).pushed b)
    (hx : 2 ≤ x) (hx' : x + 3 ≤ k) :
    ¬IsOnCycle (refinedSquare k sq) b ((C.patch t).cell (borderCell k e x)) := by
  by_cases hs : C.IsSegment M t e x
  · exact not_isOnCycle_segment hb hs hx hx'
  rcases M.isPairStart_near (u := C.lower t e) (v := C.upper t e) hodd hx hx' with
    hpair | ⟨hlo, hhi⟩
  · exact not_isOnCycle_pair hb hpair hs
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hlo
  obtain ⟨hopp, hin⟩ := radial_spec (k := k) (x := y + 1) e
  obtain ⟨hin₁, hin₂⟩ := hin (by omega) (by omega)
  obtain ⟨-, hbefore, hp₀, hp₁⟩ := cellRound_after_borderCell k y e
  obtain ⟨hafter, -, hq₀, hq₁⟩ := cellRound_after_borderCell k (y + 1) e
  have hc := (borderCell_newPoints (e := e) (show y + 1 < k by omega)).1
  refine (C.patch t).not_isOnCycle (d := e.before) hc ?_ ?_
  · by_cases hy : C.IsSegment M t e y
    · have := curveChain_acrossSide_ne_zero hb hy (s := e.after) (.inr ⟨rfl, by omega⟩)
      rw [hp₀, hp₁] at this
      exact (isDeadSide_of_curve this).comm
    · exact (C.patch t).isDeadSide_of_inner hc hin₁
        (by rw [hbefore]; exact not_isOnCycle_pair hb hlo hy)
  · rw [hopp]
    by_cases hy : C.IsSegment M t e (y + 1 + 1)
    · have := curveChain_acrossSide_ne_zero hb hy (s := e.before) (.inl ⟨rfl, by omega⟩)
      rw [← hq₀, ← hq₁] at this
      exact (isDeadSide_of_curve this).comm
    · exact (C.patch t).isDeadSide_of_inner hc hin₂
        (by rw [hafter]; exact not_isOnCycle_pair hb hhi hy)

end DoorCharts

end FloerLinks.Detection
