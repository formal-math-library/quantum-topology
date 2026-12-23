/-
Lemmas only: squares of a flat patch that lie on no cycle of dual arrows.
-/
import Canon.Lemmas.FloerLinks.Detection.Forest.SegmentPattern

/-!
# Dead sides

Two squares meet at an *arrow edge* (`FloerLinks.Detection.IsArrowEdge`) if a dual arrow can
cross it between them.  A side of a square is *dead* (`FloerLinks.Detection.IsDeadSide`) if no
arrow edge there joins the square to another on a cycle when it is on one itself.  A path of arrows
enters and leaves a square across sides with a common end, so a cell with two opposite dead sides
lies on no cycle (`FloerLinks.Detection.FlatPatch.not_isOnCycle`).  Across a side with an inner
end lies just the next cell of the patch, so such a side is dead when that cell is on no cycle
(`FloerLinks.Detection.FlatPatch.isDeadSide_of_inner`).
-/

open Grid.Cubical Relation

namespace FloerLinks.Detection

variable {ι : Type*} {sq : ι → Square} {a b : TongueState ι} {k : ℕ} {x y : ι} {u v : Vertex}

/-- The square is on a cycle of dual arrows. -/
def IsOnCycle (sq : ι → Square) (b : TongueState ι) (x : ι) : Prop :=
  TransGen (IsDualArrow b.S b.next sq b.τ b.lev) x x

/-- The two squares have opposite signs and one level on an edge free of the curve and of lower
levels. -/
def IsArrowEdge (sq : ι → Square) (b : TongueState ι) (x y : ι) (u v : Vertex) : Prop :=
  curveChain b.S b.next u v = 0 ∧ b.lev x = b.lev y ∧
    (∀ r, b.lev r < b.lev x → (sq r).boundary u v = 0) ∧
      edgeSign sq b.τ x u v ≠ 0 ∧ edgeSign sq b.τ y u v = -edgeSign sq b.τ x u v

/-- Arrow edges do not depend on the direction. -/
theorem IsArrowEdge.comm (h : IsArrowEdge sq b x y u v) : IsArrowEdge sq b x y v u := by
  obtain ⟨hc, hl, hlow, hx, hy⟩ := h
  refine ⟨by rw [curveChain_swap, hc, neg_zero], hl, fun r hr => ?_, ?_, ?_⟩
  · rw [boundary_swap, hlow r hr, neg_zero]
  · rw [edgeSign_swap]
    exact neg_ne_zero.2 hx
  · rw [edgeSign_swap y, edgeSign_swap x, hy]

/-- Arrow edges do not depend on the order of the squares. -/
theorem IsArrowEdge.symm (h : IsArrowEdge sq b x y u v) : IsArrowEdge sq b y x u v := by
  obtain ⟨hc, hl, hlow, hx, hy⟩ := h
  exact ⟨hc, hl.symm, fun r hr => hlow r (hl ▸ hr), by rw [hy]; exact neg_ne_zero.2 hx,
    by rw [hy, neg_neg]⟩

/-- The two squares at an arrow edge are different. -/
theorem IsArrowEdge.ne (h : IsArrowEdge sq b x y u v) : x ≠ y := by
  rintro rfl
  obtain ⟨-, -, -, hx, hy⟩ := h
  omega

/-- Both squares have the edge. -/
theorem IsArrowEdge.boundary_ne_zero (h : IsArrowEdge sq b x y u v) :
    (sq x).boundary u v ≠ 0 ∧ (sq y).boundary u v ≠ 0 :=
  ⟨right_ne_zero_of_mul (a := (b.τ _ : ℤ)) h.2.2.2.1,
    right_ne_zero_of_mul (a := (b.τ _ : ℤ)) (h.2.2.2.2.trans_ne (neg_ne_zero.2 h.2.2.2.1))⟩

/-- An arrow crosses an arrow edge. -/
theorem exists_isArrowEdge (h : IsDualArrow b.S b.next sq b.τ b.lev x y) :
    ∃ u v, u.level % 2 = 0 ∧ IsArrowEdge sq b x y u v ∧ edgeSign sq b.τ x u v = 1 := by
  obtain ⟨hl, u, v, hu, hc, hlow, hout, hin⟩ := h
  exact ⟨u, v, hu, ⟨hc, hl, hlow, hout.trans_ne one_ne_zero, by rw [edgeSign, edgeSign, hout, hin]⟩,
    hout⟩

/-- If the square is on a cycle no other one on a cycle meets it at an arrow edge there. -/
def IsDeadSide (sq : ι → Square) (b : TongueState ι) (x : ι) (u v : Vertex) : Prop :=
  ∀ y, IsArrowEdge sq b x y u v → IsOnCycle sq b x → ¬IsOnCycle sq b y

/-- Dead sides do not depend on the direction. -/
theorem IsDeadSide.comm (h : IsDeadSide sq b x u v) : IsDeadSide sq b x v u :=
  fun y hy => h y hy.comm

/-- An edge of the curve is dead. -/
theorem isDeadSide_of_curve (h : curveChain b.S b.next u v ≠ 0) : IsDeadSide sq b x u v :=
  fun _ hy => absurd hy.1 h

/-- Only the cell and the one across have both ends of a side for corners. -/
theorem eq_or_eq_cellAcross {c c' : ℕ × ℕ} {d : CellSide}
    (h₀ : IsCellCorner c' (cellRound c d 0)) (h₁ : IsCellCorner c' (cellRound c d 1)) :
    c' = c ∨ c' = cellAcross c d := by
  obtain ⟨x, y⟩ := c
  obtain ⟨x', y'⟩ := c'
  cases d <;> simp [IsCellCorner, cellRound, cellAcross] at h₀ h₁ ⊢ <;> omega

/-- Two different sides with a common end are not opposite. -/
theorem cellRound_ne_of_opposite (c : ℕ × ℕ) (d : CellSide) (i j : Fin 4)
    (hi : i = 0 ∨ i = 1) (hj : j = 0 ∨ j = 1) : cellRound c d i ≠ cellRound c d.opposite j := by
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> cases d <;>
    simp [CellSide.opposite, cellRound, Prod.ext_iff]

/-- Of the four sides of a cell two that are neither a side nor its opposite are the same or
opposite. -/
theorem eq_or_eq_opposite {d e e' : CellSide} (h₁ : e ≠ d) (h₂ : e ≠ d.opposite) (h₃ : e' ≠ d)
    (h₄ : e' ≠ d.opposite) : e' = e ∨ e' = e.opposite := by
  cases d <;> cases e <;> cases e' <;> simp_all [CellSide.opposite]

namespace FlatPatch

variable (P : FlatPatch sq a k) {c : ℕ × ℕ}

/-- **The sides of a cell** are the four sides round it. -/
theorem exists_side_of_boundary_ne_zero (hc : c.1 < k ∧ c.2 < k)
    (h : (sq (P.cell c)).boundary u v ≠ 0) :
    ∃ d, (u = P.point (cellRound c d 0) ∧ v = P.point (cellRound c d 1)) ∨
      (u = P.point (cellRound c d 1) ∧ v = P.point (cellRound c d 0)) := by
  have hne := (edgeSign_ne_zero_iff a.τ (P.cell c) u v).2 h
  rw [P.circle c hc.1 hc.2] at hne
  by_contra hn
  push Not at hn
  refine hne ?_
  have key : ∀ d, edgeChain (P.point (cellRound c d 0)) (P.point (cellRound c d 1)) u v = 0 :=
    fun d => by
    rw [edgeChain, if_neg, if_neg, sub_zero]
    · exact fun e => (hn d).2 e.1 e.2
    · exact fun e => (hn d).1 e.1 e.2
  have h₁ := key .bottom
  have h₂ := key .right
  have h₃ := key .top
  have h₄ := key .left
  simp only [cellRound, Matrix.cons_val_zero, Matrix.cons_val_one] at h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]
  simp

/-- A cell has each of its sides. -/
theorem boundary_side_ne_zero (hc : c.1 < k ∧ c.2 < k) (d : CellSide) :
    (sq (P.cell c)).boundary (P.point (cellRound c d 0)) (P.point (cellRound c d 1)) ≠ 0 := by
  have h := P.edgeSign_round hc d 0
  exact (edgeSign_ne_zero_iff a.τ _ _ _).1 (by rw [show (1 : Fin 4) = 0 + 1 from rfl, h]; split <;>
    decide)

/-- **At a side with an inner end are the cell and the next one alone.** -/
theorem eq_or_eq_of_side (hc : c.1 < k ∧ c.2 < k) {d : CellSide}
    (hin : IsInnerPoint k (cellRound c d 0) ∨ IsInnerPoint k (cellRound c d 1)) {y : ι}
    (hy : (sq y).boundary (P.point (cellRound c d 0)) (P.point (cellRound c d 1)) ≠ 0) :
    y = P.cell c ∨ (y = P.cell (cellAcross c d) ∧
      (cellAcross c d).1 < k ∧ (cellAcross c d).2 < k) := by
  have h₀ : P.point (cellRound c d 0) ∈ squareVertices (sq y) :=
    mem_squareVertices_of_boundary_ne_zero hy
  have h₁ : P.point (cellRound c d 1) ∈ squareVertices (sq y) :=
    mem_squareVertices_of_boundary_ne_zero (u := P.point (cellRound c d 1))
      (v := P.point (cellRound c d 0)) (by rw [boundary_swap]; exact neg_ne_zero.2 hy)
  have hle : ∀ i, (cellRound c d i).1 ≤ k ∧ (cellRound c d i).2 ≤ k := fun i => by
    have := isCellCorner_cellRound c d i
    simp only [IsCellCorner] at this
    omega
  obtain ⟨c', hc₁, hc₂, rfl⟩ : ∃ c' : ℕ × ℕ, c'.1 < k ∧ c'.2 < k ∧ y = P.cell c' := by
    rcases hin with h | h
    · exact (P.squares y _ h h₀).imp fun c' h => ⟨h.1, h.2.1, h.2.2.1⟩
    · exact (P.squares y _ h h₁).imp fun c' h => ⟨h.1, h.2.1, h.2.2.1⟩
  rcases eq_or_eq_cellAcross (P.isCellCorner_of_mem ⟨hc₁, hc₂⟩ (hle 0) h₀)
    (P.isCellCorner_of_mem ⟨hc₁, hc₂⟩ (hle 1) h₁) with rfl | rfl
  exacts [.inl rfl, .inr ⟨rfl, hc₁, hc₂⟩]

/-- A side with an inner end is dead if the next cell is on no cycle. -/
theorem isDeadSide_of_inner (hc : c.1 < k ∧ c.2 < k) {d : CellSide}
    (hin : IsInnerPoint k (cellRound c d 0) ∨ IsInnerPoint k (cellRound c d 1))
    (h : ¬IsOnCycle sq b (P.cell (cellAcross c d))) :
    IsDeadSide sq b (P.cell c) (P.point (cellRound c d 0)) (P.point (cellRound c d 1)) := by
  intro y hy _
  rcases P.eq_or_eq_of_side hc hin hy.boundary_ne_zero.2 with rfl | ⟨rfl, -⟩
  exacts [absurd rfl hy.ne, h]

/-- **A cell with two opposite dead sides is on no cycle.** -/
theorem not_isOnCycle (hc : c.1 < k ∧ c.2 < k) {d : CellSide}
    (h₁ : IsDeadSide sq b (P.cell c) (P.point (cellRound c d 0)) (P.point (cellRound c d 1)))
    (h₂ : IsDeadSide sq b (P.cell c) (P.point (cellRound c d.opposite 0))
      (P.point (cellRound c d.opposite 1))) :
    ¬IsOnCycle sq b (P.cell c) := by
  intro hcyc
  obtain ⟨p, hp, hpx⟩ := TransGen.tail'_iff.1 hcyc
  obtain ⟨q, hxq, hq⟩ := TransGen.head'_iff.1 hcyc
  have hpp : IsOnCycle sq b p := TransGen.head' hpx hp
  have hqq : IsOnCycle sq b q := TransGen.tail' hq hxq
  set X := P.cell c
  obtain ⟨u, v, hu, hedge, hout⟩ := exists_isArrowEdge hpx
  obtain ⟨u', v', hu', hedge', hout'⟩ := exists_isArrowEdge hxq
  have hb := hedge.boundary_ne_zero.2
  have hb' := hedge'.boundary_ne_zero.1
  have hmeet := (sq X).common_end_of_boundary_eq_neg hu hu' hb (by
    have hτ : (b.τ X : ℤ) * b.τ X = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    have hin : (b.τ X : ℤ) * (sq X).boundary u v = -1 := hedge.2.2.2.2.trans (by rw [hout])
    rw [edgeSign] at hout'
    linear_combination (b.τ X : ℤ) * hout' + (b.τ X : ℤ) * hin -
      ((sq X).boundary u' v' + (sq X).boundary u v) * hτ)
  -- both are sides with live neighbours
  have hlive : ∀ {e : CellSide} {y : ι} {u v : Vertex}, IsOnCycle sq b y →
      IsArrowEdge sq b X y u v →
      (u = P.point (cellRound c e 0) ∧ v = P.point (cellRound c e 1)) ∨
        (u = P.point (cellRound c e 1) ∧ v = P.point (cellRound c e 0)) →
      e ≠ d ∧ e ≠ d.opposite := fun {e y u v} hy hby hsides => by
    constructor <;> intro he <;> subst he <;> rcases hsides with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h₁ y hby hcyc hy, h₁.comm y hby hcyc hy, h₂ y hby hcyc hy, h₂.comm y hby hcyc hy]
  obtain ⟨e, he⟩ := P.exists_side_of_boundary_ne_zero hc hb
  obtain ⟨e', he'⟩ := P.exists_side_of_boundary_ne_zero hc hb'
  obtain ⟨n₁, n₂⟩ := hlive hpp hedge.symm he
  obtain ⟨n₃, n₄⟩ := hlive hqq hedge' he'
  have hle : ∀ d i, (cellRound c d i).1 ≤ k ∧ (cellRound c d i).2 ≤ k := fun d i => by
    have := isCellCorner_cellRound c d i
    simp only [IsCellCorner] at this
    omega
  have hapart : ∀ i j : Fin 4, (i = 0 ∨ i = 1) → (j = 0 ∨ j = 1) →
      P.point (cellRound c e i) ≠ P.point (cellRound c e.opposite j) := fun i j hi hj h =>
    cellRound_ne_of_opposite c e i j hi hj
      (P.point_inj _ _ (hle _ _).1 (hle _ _).2 (hle _ _).1 (hle _ _).2 h)
  have hp₁ := ((sq X).side_of_boundary_ne_zero hb).1
  rcases eq_or_eq_opposite n₁ n₂ n₃ n₄ with rfl | rfl
  · -- one side twice
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first
        | (rcases hmeet with ⟨-, h⟩ | ⟨-, h⟩ <;> exact h rfl)
        | omega
  · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hmeet with ⟨h, -⟩ | ⟨h, -⟩ <;>
      exact hapart _ _ (by simp) (by simp) h

end FlatPatch

end FloerLinks.Detection
