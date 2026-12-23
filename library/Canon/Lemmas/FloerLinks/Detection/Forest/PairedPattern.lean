/-
Lemmas only: the pushes that a refined square makes in a paired chain.
-/
import Canon.Lemmas.FloerLinks.Detection.Forest.DoorChart
import Canon.Lemmas.FloerLinks.Detection.Forest.PairedPoints
import Canon.Lemmas.FloerLinks.Detection.Forest.SegmentPattern

/-!
# The pushes of a square of a refined paired chain

Every square is read in a chart turned to its door (`FloerLinks.Detection.DoorCharts`).  It
pushes the ring pattern of its door, hangs from it the pairs of border points it receives, and
pushes the cell at a corner whose two vertices are mated through it
(`FloerLinks.Detection.DoorCharts.IsPushData`).

* No cell is pushed in two ways (`FloerLinks.Detection.DoorCharts.IsPushData.unique`).
* A push has its door on a new side of an earlier one of the same square, next to an inner point,
  or it is the first (`FloerLinks.Detection.DoorCharts.IsPushData.door_cases`).
* Its new points are inner, received or mated through the square
  (`FloerLinks.Detection.DoorCharts.IsPushData.new_cases`).
-/

open Grid.Cubical

namespace FloerLinks.Detection

/-- The end of a side at the corner of the cell of its first or last segment. -/
def sideEnd (k x : ℕ) : ℕ := if x = 0 then 0 else k

/-- The other end. -/
def farEnd (k x : ℕ) : ℕ := if x = 0 then k else 0

/-- The two ends of the side of a segment at one of its ends. -/
theorem sideEnd_cases {k x : ℕ} (hk : 2 ≤ k) (hx : x = 0 ∨ x + 1 = k) :
    (x = 0 ∧ sideEnd k x = 0 ∧ farEnd k x = k) ∨
      ((∃ y, x = y + 1 ∧ y + 2 = k) ∧ sideEnd k x = k ∧ farEnd k x = 0) := by
  rcases hx with rfl | hx
  · exact .inl ⟨rfl, rfl, rfl⟩
  · have hx0 : x ≠ 0 := by omega
    exact .inr ⟨⟨x - 1, by omega⟩, if_neg hx0, if_neg hx0⟩

/-- Corner cells of one cell have one corner of the array. -/
theorem borderPoint_sideEnd_eq {k x x' : ℕ} {e e' : CellSide} (hk : 2 ≤ k)
    (hx : x = 0 ∨ x + 1 = k) (hx' : x' = 0 ∨ x' + 1 = k)
    (h : borderCell k e x = borderCell k e' x') :
    borderPoint k e (sideEnd k x) = borderPoint k e' (sideEnd k x') := by
  rcases sideEnd_cases hk hx with ⟨rfl, e₁, -⟩ | ⟨⟨y, rfl, hy⟩, e₁, -⟩ <;>
    rcases sideEnd_cases hk hx' with ⟨rfl, e₁', -⟩ | ⟨⟨y', rfl, hy'⟩, e₁', -⟩ <;>
    simp only [e₁, e₁'] <;> cases e <;> cases e' <;>
    simp [borderCell, borderPoint, Prod.ext_iff] at h ⊢ <;> omega

/-- A corner and the other end determine the side and its end. -/
theorem eq_of_ends_eq {k x x' : ℕ} {e e' : CellSide} (hk : 2 ≤ k)
    (hx : x = 0 ∨ x + 1 = k) (hx' : x' = 0 ∨ x' + 1 = k)
    (h : borderPoint k e (sideEnd k x) = borderPoint k e' (sideEnd k x'))
    (h' : borderPoint k e (farEnd k x) = borderPoint k e' (farEnd k x')) : e = e' ∧ x = x' := by
  rcases sideEnd_cases hk hx with ⟨rfl, e₁, e₂⟩ | ⟨⟨y, rfl, hy⟩, e₁, e₂⟩ <;>
    rcases sideEnd_cases hk hx' with ⟨rfl, e₁', e₂'⟩ | ⟨⟨y', rfl, hy'⟩, e₁', e₂'⟩ <;>
    simp only [e₁, e₁'] at h <;> simp only [e₂, e₂'] at h' <;> cases e <;> cases e' <;>
    simp [borderPoint, Prod.ext_iff] at h h' ⊢ <;> omega

/-- The far end of a side is not on the side turned to. -/
theorem farEnd_ne_turnSide {k x m : ℕ} {e : CellSide} (hk : 2 ≤ k) (hx : x = 0 ∨ x + 1 = k) :
    borderPoint k e (farEnd k x) ≠ borderPoint k (turnSide e x) m := by
  rcases sideEnd_cases hk hx with ⟨rfl, -, e₂⟩ | ⟨⟨y, rfl, hy⟩, -, e₂⟩ <;> rw [e₂] <;>
    cases e <;> simp [borderPoint, turnSide, Prod.ext_iff] <;> omega

/-- The points of a side are in the array. -/
theorem borderPoint_le {k m : ℕ} {e : CellSide} (hm : m ≤ k) :
    (borderPoint k e m).1 ≤ k ∧ (borderPoint k e m).2 ≤ k := by
  cases e <;> simp [borderPoint, hm]

/-- Entered from inside, the cell at a segment has an inner end of its door. -/
theorem exists_inner_door {k x : ℕ} {e : CellSide} (hk : 3 ≤ k) (hx : x < k) :
    IsInnerPoint k (cellRound (borderCell k e x) e.opposite 0) ∨
      IsInnerPoint k (cellRound (borderCell k e x) e.opposite 1) := by
  cases e <;> simp [borderCell, CellSide.opposite, cellRound, IsInnerPoint] <;> omega

variable {ι : Type*} {k : ℕ} {sq : ι → Square} {a : TongueState ι}

/-- Charts of the refined squares turned to their doors. -/
structure DoorCharts (k : ℕ) (sq : ι → Square) (a : TongueState ι) (hS : IsCurve a.S a.next)
    (P : TonguePlan a.S a.next sq a.τ) where
  /-- The patch of a square. -/
  patch : ι → FlatPatch (refinedSquare k sq) (refinedState k a hS) k
  /-- The first end of a side. -/
  lower : ι → CellSide → Vertex
  /-- The second end of a side. -/
  upper : ι → CellSide → Vertex
  /-- They are charts. -/
  chart : ∀ t, IsChartOf t (patch t) (lower t) (upper t)
  /-- The door begins the bottom. -/
  lower_bottom : ∀ t, lower t .bottom = P.doorStart t
  /-- The door ends the bottom. -/
  upper_bottom : ∀ t, upper t .bottom = P.doorStop t
  /-- They run round with the coordinates. -/
  orient : ∀ t, (patch t).orient = true

variable {hS : IsCurve a.S a.next} {P : TonguePlan a.S a.next sq a.τ}

/-- Charts turned to the doors exist. -/
theorem exists_doorCharts (hsq : Function.Injective sq) (hk : 0 < k) (hS : IsCurve a.S a.next)
    (P : TonguePlan a.S a.next sq a.τ) : Nonempty (DoorCharts k sq a hS P) := by
  choose Q U V hQ hU hV ho using fun t => exists_doorChart hS hsq hk (P.edgeSign_door t)
  exact ⟨⟨Q, U, V, hQ, hU, hV, ho⟩⟩

namespace DoorCharts

variable (C : DoorCharts k sq a hS P) (M : VertexPairing a.S sq a.τ) {t r : ι} {c : ℕ × ℕ}
  {d d' : CellSide} {e : CellSide} {n n' x : ℕ}

/-- The square pushes the cell at the segment: a pair it receives, or the end of a mated edge of
its own. -/
def IsSegment (t : ι) (e : CellSide) (x : ℕ) : Prop :=
  (M.IsPairStart k (C.lower t e) (C.upper t e) x ∧
      M.Gets P k t (C.lower t e) (C.upper t e) x) ∨
    ((x = 0 ∨ x + 1 = k) ∧ M.IsMated (C.lower t e) (C.upper t e) ∧
      M.square (C.lower t e) = t)

variable [Fintype ι]

open Classical in
/-- The pushes of a square: cell, side of entry and rank. -/
def IsPushData (t : ι) (c : ℕ × ℕ) (d : CellSide) (n : ℕ) : Prop :=
  IsRingPush k (M.doorOffset P k t) c d n ∨
    ∃ e x, C.IsSegment M t e x ∧ c = borderCell k e x ∧ d = e.opposite ∧
      n = if x = 0 ∨ x + 1 = k then 6 * k + 2 else 6 * k + 1

omit [Fintype ι] in
/-- A segment is one of the side, and one of a pair is off its ends. -/
theorem IsSegment.bounds (hk : 13 ≤ k) (h : C.IsSegment M t e x) :
    x < k ∧ ((x = 0 ∨ x + 1 = k) ∨
      (1 ≤ x ∧ x + 2 ≤ k ∧ M.IsPairStart k (C.lower t e) (C.upper t e) x ∧
        M.Gets P k t (C.lower t e) (C.upper t e) x)) := by
  rcases h with ⟨hx, hg⟩ | ⟨hx, -, -⟩
  · have : 1 ≤ x ∧ x + 2 ≤ k := by rcases hx with ⟨_, _, _, _⟩ | ⟨_, _, _⟩ <;> omega
    exact ⟨by omega, .inr ⟨this.1, this.2, hx, hg⟩⟩
  · exact ⟨by omega, .inl hx⟩

/-- A segment on the side of the door is not next to the door. -/
theorem IsSegment.off_door (hk : 13 ≤ k) (hodd : k % 2 = 1) (h : C.IsSegment M t .bottom x) :
    x < M.doorOffset P k t ∨ M.doorOffset P k t + 2 ≤ x := by
  obtain ⟨h₁, h₂⟩ := M.doorOffset_bounds P hk t
  rcases h.bounds C M hk with ⟨-, hx | ⟨-, -, hpair, hg⟩⟩
  · omega
  have hdoor := M.isPairStart_of_isDoorPlace hodd hk (M.isDoorPlace_doorOffset P hk t)
  rw [C.lower_bottom, C.upper_bottom] at hpair hg
  have hne : x ≠ M.doorOffset P k t := fun he => M.not_gets_doorOffset P hk t (he ▸ hg)
  rcases hpair with ⟨hm, _, _, _⟩ | ⟨hm, _, _⟩ <;> rcases hdoor with ⟨hm', _, _, _⟩ | ⟨hm', _, _⟩ <;>
    first | exact absurd hm hm' | exact absurd hm' hm | omega

omit [Fintype ι] in
/-- The ranks in the ring pattern are small. -/
theorem ring_rank_le {j : ℕ} (hj : j + 4 ≤ k) (h : IsRingPush k j c d n) : n ≤ 6 * k := by
  simp only [IsRingPush] at h
  omega

omit [Fintype ι] in
/-- The vertex at the end of a side. -/
theorem point_end (t : ι) (e : CellSide) (x : ℕ) :
    (C.patch t).point (borderPoint k e (sideEnd k x)) =
        scaled k (if x = 0 then C.lower t e else C.upper t e) ∧
      (C.patch t).point (borderPoint k e (farEnd k x)) =
        scaled k (if x = 0 then C.upper t e else C.lower t e) := by
  unfold sideEnd farEnd
  split_ifs <;>
    simp [(C.chart t).point e _ (Nat.zero_le k), (C.chart t).point e _ le_rfl]

omit [Fintype ι] in
/-- The two ends of a corner segment are mated through the square. -/
theorem mate_of_corner (hm : M.IsMated (C.lower t e) (C.upper t e))
    (hsq : M.square (C.lower t e) = t) (x : ℕ) :
    (if x = 0 then C.lower t e else C.upper t e) ∉ a.S ∧
      M.mate (if x = 0 then C.lower t e else C.upper t e) =
        (if x = 0 then C.upper t e else C.lower t e) ∧
      M.square (if x = 0 then C.lower t e else C.upper t e) = t := by
  split_ifs
  · exact ⟨hm.2.1, hm.2.2.2, hsq⟩
  · exact ⟨hm.2.2.1, (M.isMated_comm.1 hm).2.2.2,
      (M.boundary_square_ne_zero hm).2.trans hsq⟩

omit [Fintype ι] in
/-- Coarse vertices are told apart by their points. -/
theorem eq_of_scaled_eq (hk : 0 < k) {u v : Vertex} (h : scaled k u = scaled k v) : u = v := by
  rw [← (scaled_spec hk u).2, h, (scaled_spec hk v).2]

omit [Fintype ι] in
/-- Two corner segments of one square at one corner are one. -/
theorem corner_unique (hk : 2 ≤ k) {e' : CellSide} {x' : ℕ}
    (h : M.IsMated (C.lower t e) (C.upper t e)) (hs : M.square (C.lower t e) = t)
    (h' : M.IsMated (C.lower t e') (C.upper t e')) (hs' : M.square (C.lower t e') = t)
    (hx : x = 0 ∨ x + 1 = k) (hx' : x' = 0 ∨ x' + 1 = k)
    (hend : borderPoint k e (sideEnd k x) = borderPoint k e' (sideEnd k x')) :
    e = e' ∧ x = x' := by
  obtain ⟨e₁, e₂⟩ := C.point_end t e x
  obtain ⟨e₁', e₂'⟩ := C.point_end t e' x'
  have hv := eq_of_scaled_eq (by omega) (e₁.symm.trans ((congrArg _ hend).trans e₁'))
  have hfar : (C.patch t).point (borderPoint k e (farEnd k x)) =
      (C.patch t).point (borderPoint k e' (farEnd k x')) := by
    rw [e₂, e₂', ← (C.mate_of_corner M h hs x).2.1, hv, (C.mate_of_corner M h' hs' x').2.1]
  refine eq_of_ends_eq hk hx hx' hend ((C.patch t).point_inj _ _ ?_ ?_ ?_ ?_ hfar) <;>
    cases e <;> cases e' <;> simp [borderPoint, farEnd] <;> split_ifs <;> omega

/-- **No cell is pushed in two ways.** -/
theorem IsPushData.unique (hk : 13 ≤ k) (hodd : k % 2 = 1) (h : C.IsPushData M t c d n)
    (h' : C.IsPushData M t c d' n') : d = d' ∧ n = n' := by
  obtain ⟨h₁, h₂⟩ := M.doorOffset_bounds P hk t
  have hoff : ∀ {e x d n}, C.IsSegment M t e x →
      ¬IsRingPush k (M.doorOffset P k t) (borderCell k e x) d n := fun {e x d n} hs hr => by
    obtain ⟨rfl, rfl⟩ := hr.eq_door_of_borderCell (by omega) (by omega) (by omega)
    have := hs.off_door C M hk hodd
    omega
  rcases h with h | ⟨e, x, hs, rfl, rfl, rfl⟩
  · rcases h' with h' | ⟨e', x', hs', rfl, -, -⟩
    · exact h.unique (by omega) (by omega) (by omega) h'
    · exact absurd h (hoff hs')
  · rcases h' with h' | ⟨e', x', hs', hc, rfl, rfl⟩
    · exact absurd h' (hoff hs)
    · obtain ⟨hx, hs₀⟩ := hs.bounds C M hk
      obtain ⟨hx', hs₀'⟩ := hs'.bounds C M hk
      rcases borderCell_inj (by omega) hx hx' hc with ⟨rfl, rfl⟩ | ⟨hc₀, hc₀'⟩
      · exact ⟨rfl, rfl⟩
      · rcases hs with ⟨hp, -⟩ | ⟨-, hm, hsq⟩
        · rcases hp with ⟨_, _, _, _⟩ | ⟨_, _, _⟩ <;> omega
        rcases hs' with ⟨hp, -⟩ | ⟨-, hm', hsq'⟩
        · rcases hp with ⟨_, _, _, _⟩ | ⟨_, _, _⟩ <;> omega
        obtain ⟨rfl, rfl⟩ := C.corner_unique M (by omega) hm hsq hm' hsq' hc₀ hc₀'
          (borderPoint_sideEnd_eq (by omega) hc₀ hc₀' hc)
        exact ⟨rfl, rfl⟩

/-- The pushed cells are in the array. -/
theorem IsPushData.lt (hk : 13 ≤ k) (h : C.IsPushData M t c d n) : c.1 < k ∧ c.2 < k := by
  obtain ⟨h₁, h₂⟩ := M.doorOffset_bounds P hk t
  rcases h with h | ⟨e, x, hs, rfl, -, -⟩
  · exact h.lt (by omega) (by omega)
  · exact (borderCell_newPoints (hs.bounds C M hk).1).1

omit [Fintype ι] in
/-- The square of a vertex receives the pair next to it on its side that is not mated. -/
theorem isSegment_turn (hk : 13 ≤ k) (hodd : k % 2 = 1) (hx : x = 0 ∨ x + 1 = k)
    (hm : M.IsMated (C.lower t e) (C.upper t e)) (hsq : M.square (C.lower t e) = t) :
    C.IsSegment M t (turnSide e x) (turnPlace k e) := by
  obtain ⟨hu, hmate, hsqu⟩ := C.mate_of_corner M hm hsq x
  obtain ⟨-, -, hpt⟩ := cellAcross_cornerCell (e := e) (show 4 ≤ k by omega) hx
  obtain ⟨e₁, e₂⟩ := C.point_end t e x
  have hside : ∀ {w z : Vertex}, ((w = C.lower t (turnSide e x) ∧ z = C.upper t (turnSide e x)) ∨
      (z = C.lower t (turnSide e x) ∧ w = C.upper t (turnSide e x))) →
      (sq t).boundary w z ≠ 0 := fun {w z} h => by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact right_ne_zero_of_mul ((C.chart t).side _)
    · rw [boundary_swap]
      exact neg_ne_zero.2 (right_ne_zero_of_mul ((C.chart t).side _))
  have hnot : ¬M.IsMated (C.lower t (turnSide e x)) (C.upper t (turnSide e x)) := by
    intro hm'
    have key : ∀ m, m ≤ k → scaled k (M.mate (if x = 0 then C.lower t e else C.upper t e)) ≠
        (C.patch t).point (borderPoint k (turnSide e x) m) := fun m hm₀ he => by
      rw [hmate, ← e₂] at he
      exact farEnd_ne_turnSide (by omega) hx ((C.patch t).point_inj _ _
        (borderPoint_le (by unfold farEnd; split_ifs <;> omega)).1
        (borderPoint_le (by unfold farEnd; split_ifs <;> omega)).2
        (borderPoint_le hm₀).1 (borderPoint_le hm₀).2 he)
    have hpt' := congrArg (C.patch t).point hpt
    rw [show (if x = 0 then 0 else k) = sideEnd k x from rfl, e₁] at hpt'
    by_cases hplace : turnPlace k e = 1
    · rw [if_pos hplace, (C.chart t).point _ _ (Nat.zero_le k), edgePoint_zero] at hpt'
      refine key k le_rfl ?_
      rw [(C.chart t).point _ _ le_rfl, edgePoint_self, eq_of_scaled_eq (by omega) hpt',
        hm'.2.2.2]
    · rw [if_neg hplace, (C.chart t).point _ _ le_rfl, edgePoint_self] at hpt'
      refine key 0 (Nat.zero_le k) ?_
      rw [(C.chart t).point _ _ (Nat.zero_le k), edgePoint_zero,
        eq_of_scaled_eq (by omega) hpt', (M.isMated_comm.1 hm').2.2.2]
  have hpt' := congrArg (C.patch t).point hpt
  rw [show (if x = 0 then 0 else k) = sideEnd k x from rfl, e₁] at hpt'
  left
  by_cases hplace : turnPlace k e = 1
  · rw [if_pos hplace, (C.chart t).point _ _ (Nat.zero_le k), edgePoint_zero] at hpt'
    have hv := eq_of_scaled_eq (by omega) hpt'
    rw [hplace]
    refine ⟨.inr ⟨hnot, rfl, by omega⟩, ?_⟩
    have hb : (sq (M.square (C.lower t (turnSide e x)))).boundary (C.lower t (turnSide e x))
        (C.upper t (turnSide e x)) ≠ 0 := by
      rw [← hv, hsqu, hv]
      exact hside (.inl ⟨rfl, rfl⟩)
    have := M.gets_square (P := P) (k := k) (by omega) (hv ▸ hu) hnot hb
    rwa [← hv, hsqu, hv] at this
  · rw [if_neg hplace, (C.chart t).point _ _ le_rfl, edgePoint_self] at hpt'
    have hv := eq_of_scaled_eq (by omega) hpt'
    have hplace' : turnPlace k e = k - 2 := by
      cases e <;> simp_all [turnPlace]
    rw [hplace']
    refine ⟨.inr ⟨hnot, by omega, by omega⟩, ?_⟩
    have hb : (sq (M.square (C.upper t (turnSide e x)))).boundary (C.upper t (turnSide e x))
        (C.lower t (turnSide e x)) ≠ 0 := by
      rw [← hv, hsqu, hv]
      exact hside (.inr ⟨rfl, rfl⟩)
    have := M.gets_square (P := P) (k := k) (by omega) (hv ▸ hu)
      (fun he => hnot (M.isMated_comm.1 he)) hb
    rw [← hv, hsqu, hv, show (1 : ℕ) = k - 1 - (k - 2) by omega] at this
    exact (M.gets_swap P (by omega)).1 this

/-- **A door within a square.**  A push has its door on a new side of an earlier push of the
square, with an inner end and of one level, or it is the first of the square. -/
theorem IsPushData.door_cases (hk : 13 ≤ k) (hodd : k % 2 = 1) (h : C.IsPushData M t c d n) :
    (c = (M.doorOffset P k t, 0) ∧ d = .bottom) ∨
      ((IsInnerPoint k (cellRound c d 0) ∨ IsInnerPoint k (cellRound c d 1)) ∧
        ∃ c' d' n', C.IsPushData M t c' d' n' ∧ n' < n ∧
          IsNewSide ((C.patch t).pushVertex c' d' 0) ((C.patch t).pushVertex c' d' 1)
            ((C.patch t).pushVertex c' d' 2) ((C.patch t).pushVertex c' d' 3)
            ((C.patch t).pushVertex c d 0) ((C.patch t).pushVertex c d 1)) := by
  obtain ⟨h₁, h₂⟩ := M.doorOffset_bounds P hk t
  rcases h with h | ⟨e, x, hs, rfl, rfl, rfl⟩
  · rcases (C.patch t).exists_parent_isRingPush (by omega) (by omega) (by omega) h with
      h' | ⟨c', d', n', h', hlt, hside, -⟩
    · exact .inl h'
    refine .inr ⟨?_, c', d', n', .inl h', hlt, hside⟩
    have hle : ∀ {c : ℕ × ℕ}, c.1 < k ∧ c.2 < k → ∀ d i,
        (cellRound c d i).1 ≤ k ∧ (cellRound c d i).2 ≤ k := fun {c} hc d i => by
      have := FlatPatch.isCellCorner_cellRound c d i
      simp only [IsCellCorner] at this
      omega
    obtain ⟨w, hw, hnew⟩ : ∃ i : Fin 4, (i = 0 ∨ i = 1) ∧
        ((C.patch t).pushVertex c d i = (C.patch t).pushVertex c' d' 2 ∨
          (C.patch t).pushVertex c d i = (C.patch t).pushVertex c' d' 3) := by
      rcases hside with ⟨-, e⟩ | ⟨e, -⟩ | ⟨e, -⟩
      exacts [⟨1, .inr rfl, .inl e⟩, ⟨0, .inl rfl, .inl e⟩, ⟨0, .inl rfl, .inr e⟩]
    obtain ⟨p, hp, he⟩ := (C.patch t).pushVertex_new_iff.1 hnew
    have hin := h'.inner (by omega) (by omega) (by omega) hp
    have hpi : cellRound c d ((C.patch t).place w) = p :=
      (C.patch t).point_inj _ _ (hle (h.lt (by omega) (by omega)) _ _).1
        (hle (h.lt (by omega) (by omega)) _ _).2 hin.2.1.le hin.2.2.2.le he
    have horient := C.orient t
    rcases hw with rfl | rfl <;> simp [FlatPatch.place, horient] at hpi <;> subst hpi
    exacts [.inl hin, .inr hin]
  · obtain ⟨hxk, hcase⟩ := hs.bounds C M hk
    refine .inr ⟨exists_inner_door (by omega) hxk, ?_⟩
    rcases hcase with hx | ⟨hx₁, hx₂, -, -⟩
    · rcases hs with ⟨hp, -⟩ | ⟨-, hm, hsq⟩
      · rcases hp with ⟨_, _, _, _⟩ | ⟨_, _, _⟩ <;> omega
      obtain ⟨hacross, hne, -⟩ := cellAcross_cornerCell (e := e) (show 4 ≤ k by omega) hx
      refine ⟨_, (turnSide e x).opposite, 6 * k + 1,
        .inr ⟨_, _, C.isSegment_turn M hk hodd hx hm hsq, rfl, rfl, ?_⟩, by rw [if_pos hx]; omega,
        ?_⟩
      · rw [if_neg]
        cases e <;> simp [turnPlace] <;> omega
      · rw [← hacross]
        exact (C.patch t).isNewSide_cellAcross hne fun he => (turnSide_ne e x).2 (by
          rw [he]; cases e <;> rfl)
    · obtain ⟨c', d', n', h', hside⟩ := (C.patch t).exists_parent_borderCell
        (j := M.doorOffset P k t) (by omega) (by omega) e hx₁ hx₂
        (fun he => by subst he; exact hs.off_door C M hk hodd)
      refine ⟨c', d', n', .inl h', ?_, hside⟩
      have := ring_rank_le (by omega) h'
      split_ifs <;> omega

/-- **The new points of a push.**  They are inner points, points within a side that the square
receives, or corners whose vertices are mated through the square. -/
theorem IsPushData.new_cases (hk : 13 ≤ k) (h : C.IsPushData M t c d n) {p : ℕ × ℕ}
    (hp : IsNewPoint c d p) :
    IsInnerPoint k p ∨
      (∃ e m, 0 < m ∧ m < k ∧ p = borderPoint k e m ∧
        M.GetsPoint P k t (C.lower t e) (C.upper t e) m) ∨
      ∃ e x, (x = 0 ∨ x + 1 = k) ∧ p = borderPoint k e (sideEnd k x) ∧
        M.IsMated (C.lower t e) (C.upper t e) ∧ M.square (C.lower t e) = t := by
  obtain ⟨h₁, h₂⟩ := M.doorOffset_bounds P hk t
  rcases h with h | ⟨e, x, hs, rfl, rfl, -⟩
  · exact .inl (h.inner (by omega) (by omega) (by omega) hp)
  · obtain ⟨hxk, -⟩ := hs.bounds C M hk
    obtain ⟨m, hm, rfl⟩ : ∃ m, (m = x ∨ m = x + 1) ∧ p = borderPoint k e m := by
      rcases ((borderCell_newPoints hxk).2 p).1 hp with rfl | rfl
      exacts [⟨x, .inl rfl, rfl⟩, ⟨x + 1, .inr rfl, rfl⟩]
    rcases hs with ⟨hpair, hg⟩ | ⟨hx, hmated, hsq⟩
    · refine .inr (.inl ⟨e, m, ?_, ?_, rfl, .inr ⟨x, hpair, hm, hg⟩⟩) <;>
        rcases hpair with ⟨_, _, _, _⟩ | ⟨_, _, _⟩ <;> omega
    · by_cases hmid : 0 < m ∧ m < k
      · exact .inr (.inl ⟨e, m, hmid.1, hmid.2, rfl, .inl ⟨hmated, by omega, hsq.symm⟩⟩)
      · refine .inr (.inr ⟨e, x, hx, ?_, hmated, hsq⟩)
        rw [show m = sideEnd k x by unfold sideEnd; split_ifs <;> omega]

end DoorCharts

end FloerLinks.Detection
