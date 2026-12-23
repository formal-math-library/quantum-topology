/-
Lemmas only: the chart of a refined square turned to its door.
-/
import Canon.Lemmas.FloerLinks.Detection.Forest.RefinedBorder

/-!
# Charts turned to a door

The flat patch of a refined square, reflected and transposed, is a chart of it whose four sides
are the four edges of the coarse square (`FloerLinks.Detection.IsChartOf`).  For each edge
along which the square runs there is one that has this edge at the bottom and runs round with the
coordinates (`FloerLinks.Detection.exists_doorChart`), so the ring pattern with the door at the
bottom serves for every door.
-/

open Grid.Cubical

namespace FloerLinks.Detection

variable {ι : Type*} {k : ℕ} {sq : ι → Square} {a : TongueState ι} {hS : IsCurve a.S a.next}

/-- The patch is one of the subdivided square `t`, with the edge from `U e` to `V e` at the side
`e`. -/
structure IsChartOf (t : ι) (P : FlatPatch (refinedSquare k sq) (refinedState k a hS) k)
    (U V : CellSide → Vertex) : Prop where
  /-- The cells subdivide the square. -/
  fst_cell : ∀ c, (P.cell c).1 = t
  /-- They are all the squares subdividing it. -/
  exists_cell : ∀ x : ι × Fin k × Fin k, x.1 = t →
    ∃ c : ℕ × ℕ, c.1 < k ∧ c.2 < k ∧ P.cell c = x
  /-- The level is that of the square. -/
  level_eq : P.level = a.lev t
  /-- The sides are edges of the square. -/
  side : ∀ e, edgeSign sq a.τ t (U e) (V e) ≠ 0
  /-- Every edge of the square is a side. -/
  exists_side : ∀ x y, edgeSign sq a.τ t x y ≠ 0 →
    ∃ e, (x = U e ∧ y = V e) ∨ (x = V e ∧ y = U e)
  /-- The points of a side are those of its edge. -/
  point : ∀ e m, m ≤ k → P.point (borderPoint k e m) = edgePoint k (U e) (V e) m

namespace IsChartOf

variable {t : ι} {P : FlatPatch (refinedSquare k sq) (refinedState k a hS) k}
  {U V : CellSide → Vertex}

/-- A chart read from right to left. -/
theorem reflect (h : IsChartOf t P U V) :
    IsChartOf t P.reflect
      (fun | .bottom => V .bottom | .top => V .top | .left => U .right | .right => U .left)
      (fun | .bottom => U .bottom | .top => U .top | .left => V .right | .right => V .left) where
  fst_cell c := h.fst_cell _
  exists_cell x hx := by
    obtain ⟨c, h₁, h₂, rfl⟩ := h.exists_cell x hx
    refine ⟨(k - 1 - c.1, c.2), by dsimp only; omega, h₂, ?_⟩
    change P.cell (k - 1 - (k - 1 - c.1), c.2) = P.cell c
    rw [show k - 1 - (k - 1 - c.1) = c.1 by omega]
  level_eq := h.level_eq
  side e := by
    cases e <;> dsimp only
    · rw [edgeSign_swap, neg_ne_zero]
      exact h.side .bottom
    · rw [edgeSign_swap, neg_ne_zero]
      exact h.side .top
    · exact h.side .right
    · exact h.side .left
  exists_side x y hxy := by
    obtain ⟨e, he⟩ := h.exists_side x y hxy
    cases e
    exacts [⟨.bottom, he.symm⟩, ⟨.top, he.symm⟩, ⟨.right, he⟩, ⟨.left, he⟩]
  point e m hm := by
    cases e
    · exact (h.point .bottom (k - m) (Nat.sub_le _ _)).trans (edgePoint_swap hm _ _).symm
    · exact (h.point .top (k - m) (Nat.sub_le _ _)).trans (edgePoint_swap hm _ _).symm
    · simpa [FlatPatch.reflect, borderPoint] using h.point .right m hm
    · simpa [FlatPatch.reflect, borderPoint] using h.point .left m hm

/-- A chart with the coordinates exchanged. -/
theorem transpose (h : IsChartOf t P U V) :
    IsChartOf t P.transpose
      (fun | .bottom => U .left | .top => U .right | .left => U .bottom | .right => U .top)
      (fun | .bottom => V .left | .top => V .right | .left => V .bottom | .right => V .top) where
  fst_cell c := h.fst_cell _
  exists_cell x hx := by
    obtain ⟨c, h₁, h₂, e⟩ := h.exists_cell x hx
    exact ⟨(c.2, c.1), h₂, h₁, e⟩
  level_eq := h.level_eq
  side e := by
    cases e
    exacts [h.side .left, h.side .right, h.side .bottom, h.side .top]
  exists_side x y hxy := by
    obtain ⟨e, he⟩ := h.exists_side x y hxy
    cases e
    exacts [⟨.left, he⟩, ⟨.right, he⟩, ⟨.bottom, he⟩, ⟨.top, he⟩]
  point e m hm := by
    cases e
    exacts [h.point .left m hm, h.point .right m hm, h.point .bottom m hm, h.point .top m hm]

/-- Some chart has a given edge of the square at the bottom, in the given direction. -/
theorem exists_bottom (h : IsChartOf t P U V) {u v : Vertex}
    (he : edgeSign sq a.τ t u v ≠ 0) :
    ∃ (Q : FlatPatch (refinedSquare k sq) (refinedState k a hS) k) (U' V' : CellSide → Vertex),
      IsChartOf t Q U' V' ∧ U' .bottom = u ∧ V' .bottom = v := by
  obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h.exists_side u v he <;> cases e
  exacts [⟨_, _, _, h, rfl, rfl⟩, ⟨_, _, _, h.transpose.reflect.transpose, rfl, rfl⟩,
    ⟨_, _, _, h.transpose, rfl, rfl⟩, ⟨_, _, _, h.reflect.transpose, rfl, rfl⟩,
    ⟨_, _, _, h.reflect, rfl, rfl⟩, ⟨_, _, _, h.transpose.reflect.transpose.reflect, rfl, rfl⟩,
    ⟨_, _, _, h.transpose.reflect, rfl, rfl⟩,
    ⟨_, _, _, h.reflect.transpose.reflect, rfl, rfl⟩]

/-- A square that runs along the bottom of its chart runs round with the coordinates. -/
theorem orient_eq_true (h : IsChartOf t P U V) (hk : 0 < k)
    (hb : edgeSign sq a.τ t (U .bottom) (V .bottom) = 1) : P.orient = true := by
  have hp : IsPiece k (U .bottom) (V .bottom) (P.point (borderPoint k .bottom 0))
      (P.point (borderPoint k .bottom 1)) :=
    ⟨adjacent_of_boundary_ne_zero (right_ne_zero_of_mul (h.side _)), 0, hk,
      h.point _ 0 (Nat.zero_le k), h.point _ 1 hk⟩
  obtain ⟨g, -, hg₂, hg₃⟩ := exists_pieceSection (sq := sq) (τ := a.τ) hp
  have e : edgeSign (refinedSquare k sq) (fun x => a.τ x.1) (P.cell (0, 0))
      (P.point (borderPoint k .bottom 0)) (P.point (borderPoint k .bottom 1)) =
      if P.orient then 1 else -1 := P.edgeSign_round (c := (0, 0)) ⟨hk, hk⟩ .bottom 0
  rw [hg₃ (P.cell (0, 0)) (by rw [e]; split <;> decide), h.fst_cell, hg₂, hb] at e
  cases ho : P.orient
  · simp [ho] at e
  · rfl

/-- The vertices of the squares subdividing the square are points of the array. -/
theorem exists_point_of_mem (h : IsChartOf t P U V) {x : ι × Fin k × Fin k} (hx : x.1 = t)
    {w : Vertex} (hw : w ∈ squareVertices (refinedSquare k sq x)) :
    ∃ p : ℕ × ℕ, p.1 ≤ k ∧ p.2 ≤ k ∧ w = P.point p := by
  obtain ⟨c, h₁, h₂, rfl⟩ := h.exists_cell x hx
  obtain ⟨y, hy⟩ := exists_boundary_ne_zero hw
  have hne := (edgeSign_ne_zero_iff (refinedState k a hS).τ (P.cell c) w y).2 hy
  rw [P.circle c h₁ h₂] at hne
  by_contra hn
  push Not at hn
  refine hne ?_
  simp [edgeChain, hn (c.1, c.2) h₁.le h₂.le, hn (c.1 + 1, c.2) h₁ h₂.le,
    hn (c.1 + 1, c.2 + 1) h₁ h₂, hn (c.1, c.2 + 1) h₁.le h₂]

end IsChartOf

/-- The four sides are all edges of a square. -/
theorem exists_sideEnds_eq {s : Square} {x y : Vertex} (h : s.boundary x y ≠ 0) :
    ∃ e, (x = (sideEnds s e).1 ∧ y = (sideEnds s e).2) ∨
      (x = (sideEnds s e).2 ∧ y = (sideEnds s e).1) := by
  by_contra hn
  push Not at hn
  refine h ?_
  obtain ⟨b₁, b₂⟩ := hn .bottom
  obtain ⟨t₁, t₂⟩ := hn .top
  obtain ⟨l₁, l₂⟩ := hn .left
  obtain ⟨r₁, r₂⟩ := hn .right
  simp only [sideEnds] at b₁ b₂ t₁ t₂ l₁ l₂ r₁ r₂
  simp only [Square.boundary, edgeChain]
  rw [if_neg fun e => b₁ e.1 e.2, if_neg fun e => b₂ e.1 e.2, if_neg fun e => r₁ e.1 e.2,
    if_neg fun e => r₂ e.1 e.2, if_neg fun e => t₂ e.1 e.2, if_neg fun e => t₁ e.1 e.2,
    if_neg fun e => l₂ e.1 e.2, if_neg fun e => l₁ e.1 e.2]
  norm_num

variable (hS) in
/-- The patch of a refined square is a chart of it. -/
theorem isChartOf_refinedPatch (hsq : Function.Injective sq) (hk : 0 < k) (t : ι) :
    IsChartOf t (refinedPatch sq hsq hk a hS t) (fun e => (sideEnds (sq t) e).1)
      (fun e => (sideEnds (sq t) e).2) where
  fst_cell _ := rfl
  exists_cell x hx := by
    obtain ⟨t', i, j⟩ := x
    obtain rfl : t' = t := hx
    exact ⟨(i, j), i.2, j.2, by
      simp [refinedPatch, Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2]⟩
  level_eq := rfl
  side e := mul_ne_zero (Units.ne_zero _) (boundary_sideEnds_ne_zero _ e)
  exists_side x y hxy := exists_sideEnds_eq (right_ne_zero_of_mul hxy)
  point e m _ := subdivisionPoint_borderPoint k (sq t) e m

variable (hS) in
/-- **A chart turned to a door**: the edge is at the bottom and the square runs round with the
coordinates. -/
theorem exists_doorChart (hsq : Function.Injective sq) (hk : 0 < k) {t : ι} {u v : Vertex}
    (h : edgeSign sq a.τ t u v = 1) :
    ∃ (P : FlatPatch (refinedSquare k sq) (refinedState k a hS) k) (U V : CellSide → Vertex),
      IsChartOf t P U V ∧ U .bottom = u ∧ V .bottom = v ∧ P.orient = true := by
  obtain ⟨P, U, V, hP, rfl, rfl⟩ :=
    (isChartOf_refinedPatch hS hsq hk t).exists_bottom (u := u) (v := v) (by rw [h]; decide)
  exact ⟨P, U, V, hP, rfl, rfl, hP.orient_eq_true hk h⟩

end FloerLinks.Detection
