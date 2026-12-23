/-
Lemmas only: flat patches of squares in which tongues are pushed.
-/
import Canon.Lemmas.FloerLinks.Detection.Forest.RingPattern
import Canon.Lemmas.FloerLinks.Detection.Tongue.Schedule

/-!
# Flat patches

A *flat patch* (`FloerLinks.Detection.FlatPatch`) of side `k` is a square array of squares of a
state, all of one level and turned one way, whose inner points are off the curve, meet no other
square and see one sign on each side.  Reflected and transposed it is a flat patch again, so a
pattern written for one position of the door serves for all eight.

A square of the patch pushed onto two corners meets the conditions of a forest of pushes that
concern it alone as soon as its two new corners and its new sides do where they lie on the border
(`FloerLinks.Detection.FlatPatch.canPush`).
-/

open Grid.Cubical

namespace FloerLinks.Detection

variable {ι : Type*} {sq : ι → Square} {a : TongueState ι} {k : ℕ}

/-- The four corners of a cell in the direct sense from its door. -/
def cellRound (c : ℕ × ℕ) : CellSide → Fin 4 → ℕ × ℕ
  | .bottom => ![(c.1, c.2), (c.1 + 1, c.2), (c.1 + 1, c.2 + 1), (c.1, c.2 + 1)]
  | .right => ![(c.1 + 1, c.2), (c.1 + 1, c.2 + 1), (c.1, c.2 + 1), (c.1, c.2)]
  | .top => ![(c.1 + 1, c.2 + 1), (c.1, c.2 + 1), (c.1, c.2), (c.1 + 1, c.2)]
  | .left => ![(c.1, c.2 + 1), (c.1, c.2), (c.1 + 1, c.2), (c.1 + 1, c.2 + 1)]

/-- The point is strictly inside the array. -/
def IsInnerPoint (k : ℕ) (p : ℕ × ℕ) : Prop := 0 < p.1 ∧ p.1 < k ∧ 0 < p.2 ∧ p.2 < k

/-- The point is a corner of the cell. -/
def IsCellCorner (c p : ℕ × ℕ) : Prop :=
  (p.1 = c.1 ∨ p.1 = c.1 + 1) ∧ (p.2 = c.2 ∨ p.2 = c.2 + 1)

variable (sq a) in
/-- The square can be pushed from the door from `u` to `v` onto `p` and `q`: the conditions of a
forest of pushes on it alone. -/
structure CanPush (t : ι) (u v p q : Vertex) : Prop where
  /-- The square runs from the door on round the new vertices. -/
  circle : ∀ x y, edgeSign sq a.τ t x y =
    edgeChain u v x y + edgeChain v q x y + edgeChain q p x y + edgeChain p u x y
  /-- The new vertices are off the curve. -/
  notMem : p ∉ a.S ∧ q ∉ a.S
  /-- The new vertices are different. -/
  ne : p ≠ q
  /-- On a new side every other square runs against it. -/
  against : ∀ r x y, r ≠ t → edgeSign sq a.τ r x y ≠ 0 → IsNewSide u v p q x y →
    edgeSign sq a.τ r x y = -edgeSign sq a.τ t x y
  /-- It is free at its new vertex of even level. -/
  free : ∀ w, w = p ∨ w = q → w.level % 2 = 0 → IsFreeAt sq a.τ t w
  /-- Above the first level its new vertices are off the first level. -/
  fresh : a.lev t ≠ 0 → ∀ r, a.lev r = 0 →
    p ∉ squareVertices (sq r) ∧ q ∉ squareVertices (sq r)

variable (sq a k) in
/-- A square array of squares of the state, flat and of one level, with inner points off the
curve, on no other square and free. -/
structure FlatPatch where
  /-- The lattice points. -/
  point : ℕ × ℕ → Vertex
  /-- The squares. -/
  cell : ℕ × ℕ → ι
  /-- Whether the squares run round in the sense of the coordinates. -/
  orient : Bool
  /-- The common level. -/
  level : ℕ
  /-- Different points are different vertices. -/
  point_inj : ∀ p q : ℕ × ℕ, p.1 ≤ k → p.2 ≤ k → q.1 ≤ k → q.2 ≤ k → point p = point q → p = q
  /-- Different cells are different squares. -/
  cell_inj : ∀ c c' : ℕ × ℕ, c.1 < k → c.2 < k → c'.1 < k → c'.2 < k → cell c = cell c' → c = c'
  /-- All squares run round one way. -/
  circle : ∀ c : ℕ × ℕ, c.1 < k → c.2 < k → ∀ x y, edgeSign sq a.τ (cell c) x y =
    (if orient then 1 else -1) *
      (edgeChain (point (c.1, c.2)) (point (c.1 + 1, c.2)) x y +
        edgeChain (point (c.1 + 1, c.2)) (point (c.1 + 1, c.2 + 1)) x y +
        edgeChain (point (c.1 + 1, c.2 + 1)) (point (c.1, c.2 + 1)) x y +
        edgeChain (point (c.1, c.2 + 1)) (point (c.1, c.2)) x y)
  /-- All squares have the level. -/
  lev_eq : ∀ c : ℕ × ℕ, c.1 < k → c.2 < k → a.lev (cell c) = level
  /-- Inner points are off the curve. -/
  notMem : ∀ p, IsInnerPoint k p → point p ∉ a.S
  /-- Only squares of the array meet inner points. -/
  squares : ∀ r p, IsInnerPoint k p → point p ∈ squareVertices (sq r) →
    ∃ c : ℕ × ℕ, c.1 < k ∧ c.2 < k ∧ r = cell c ∧ IsCellCorner c p
  /-- The squares are free at inner points. -/
  free : ∀ c p, IsInnerPoint k p → IsCellCorner c p → IsFreeAt sq a.τ (cell c) (point p)

namespace FlatPatch

variable (P : FlatPatch sq a k)

/-- The patch read from right to left. -/
def reflect : FlatPatch sq a k where
  point p := P.point (k - p.1, p.2)
  cell c := P.cell (k - 1 - c.1, c.2)
  orient := !P.orient
  level := P.level
  point_inj p q hp hp' hq hq' e := by
    have := P.point_inj (k - p.1, p.2) (k - q.1, q.2) (Nat.sub_le _ _) hp' (Nat.sub_le _ _) hq' e
    simp only [Prod.mk.injEq] at this
    exact Prod.ext (by omega) this.2
  cell_inj c c' hc hc₂ hc' hc'₂ e := by
    have := P.cell_inj (k - 1 - c.1, c.2) (k - 1 - c'.1, c'.2) (by dsimp only; omega) hc₂
      (by dsimp only; omega) hc'₂ e
    simp only [Prod.mk.injEq] at this
    exact Prod.ext (by omega) this.2
  circle c hc hc₂ x y := by
    rw [P.circle (k - 1 - c.1, c.2) (by dsimp only; omega) hc₂]
    dsimp only
    rw [show k - 1 - c.1 = k - (c.1 + 1) by omega, show k - (c.1 + 1) + 1 = k - c.1 by omega]
    simp only [edgeChain_swap (P.point (k - (c.1 + 1), c.2)) (P.point (k - c.1, c.2)),
      edgeChain_swap (P.point (k - c.1, c.2)) (P.point (k - c.1, c.2 + 1)),
      edgeChain_swap (P.point (k - c.1, c.2 + 1)) (P.point (k - (c.1 + 1), c.2 + 1)),
      edgeChain_swap (P.point (k - (c.1 + 1), c.2 + 1)) (P.point (k - (c.1 + 1), c.2))]
    cases P.orient <;> simp <;> ring
  lev_eq c hc hc₂ := P.lev_eq _ (by dsimp only; omega) hc₂
  notMem p hp := P.notMem _ ⟨by simp only [IsInnerPoint] at hp ⊢; omega,
    by simp only [IsInnerPoint] at hp ⊢; omega, hp.2.2.1, hp.2.2.2⟩
  squares r p hp hr := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hp
    obtain ⟨c, hc, hc', e, hcorner⟩ :=
      P.squares r (k - p.1, p.2) ⟨by dsimp only; omega, by dsimp only; omega, h₃, h₄⟩ hr
    refine ⟨(k - 1 - c.1, c.2), by dsimp only; omega, hc', ?_, ?_⟩
    · rw [e, show k - 1 - (k - 1 - c.1) = c.1 by omega]
    · simp only [IsCellCorner] at hcorner ⊢
      omega
  free c p hp hcorner := P.free _ _ ⟨by simp only [IsInnerPoint] at hp ⊢; omega,
      by simp only [IsInnerPoint] at hp ⊢; omega, hp.2.2.1, hp.2.2.2⟩ (by
    simp only [IsCellCorner, IsInnerPoint] at hcorner hp ⊢
    omega)

/-- The patch with the two coordinates exchanged. -/
def transpose : FlatPatch sq a k where
  point p := P.point (p.2, p.1)
  cell c := P.cell (c.2, c.1)
  orient := !P.orient
  level := P.level
  point_inj p q hp hp' hq hq' e := by
    have := P.point_inj (p.2, p.1) (q.2, q.1) hp' hp hq' hq e
    simp only [Prod.mk.injEq] at this
    exact Prod.ext this.2 this.1
  cell_inj c c' hc hc₂ hc' hc'₂ e := by
    have := P.cell_inj (c.2, c.1) (c'.2, c'.1) hc₂ hc hc'₂ hc' e
    simp only [Prod.mk.injEq] at this
    exact Prod.ext this.2 this.1
  circle c hc hc₂ x y := by
    rw [P.circle (c.2, c.1) hc₂ hc]
    dsimp only
    simp only [edgeChain_swap (P.point (c.2, c.1)) (P.point (c.2 + 1, c.1)),
      edgeChain_swap (P.point (c.2 + 1, c.1)) (P.point (c.2 + 1, c.1 + 1)),
      edgeChain_swap (P.point (c.2 + 1, c.1 + 1)) (P.point (c.2, c.1 + 1)),
      edgeChain_swap (P.point (c.2, c.1 + 1)) (P.point (c.2, c.1))]
    cases P.orient <;> simp <;> ring
  lev_eq c hc hc₂ := P.lev_eq _ hc₂ hc
  notMem p hp := P.notMem _ ⟨hp.2.2.1, hp.2.2.2, hp.1, hp.2.1⟩
  squares r p hp hr := by
    obtain ⟨c, hc, hc', e, h⟩ := P.squares r (p.2, p.1) ⟨hp.2.2.1, hp.2.2.2, hp.1, hp.2.1⟩ hr
    exact ⟨(c.2, c.1), hc', hc, e, h.2, h.1⟩
  free c p hp h := P.free _ _ ⟨hp.2.2.1, hp.2.2.2, hp.1, hp.2.1⟩ ⟨h.2, h.1⟩

/-- The place among the corners round a cell of the ends of its door and its new vertices. -/
def place : Fin 4 → Fin 4 := if P.orient then ![0, 1, 3, 2] else ![1, 0, 2, 3]

/-- The vertices of a push: ends of the door, first and second new vertex. -/
def pushVertex (c : ℕ × ℕ) (d : CellSide) (i : Fin 4) : Vertex :=
  P.point (cellRound c d (P.place i))

/-- The four corners round a cell are its corners. -/
theorem isCellCorner_cellRound (c : ℕ × ℕ) (d : CellSide) (i : Fin 4) :
    IsCellCorner c (cellRound c d i) := by
  fin_cases i <;> cases d <;> simp [cellRound, IsCellCorner]

/-- A point at which the square of a cell has a vertex is a corner of the cell. -/
theorem isCellCorner_of_mem {c : ℕ × ℕ} (hc : c.1 < k ∧ c.2 < k) {p : ℕ × ℕ}
    (hp : p.1 ≤ k ∧ p.2 ≤ k) (h : P.point p ∈ squareVertices (sq (P.cell c))) :
    IsCellCorner c p := by
  obtain ⟨y, hy⟩ := exists_boundary_ne_zero h
  have hne := (edgeSign_ne_zero_iff a.τ (P.cell c) (P.point p) y).2 hy
  rw [P.circle c hc.1 hc.2] at hne
  by_contra hn
  have key : ∀ q : ℕ × ℕ, IsCellCorner c q → P.point p ≠ P.point q := fun q hq e => by
    have hq' := hq
    simp only [IsCellCorner] at hq'
    exact hn (P.point_inj p q hp.1 hp.2 (by omega) (by omega) e ▸ hq)
  simp [edgeChain, key (c.1, c.2) (by simp [IsCellCorner]),
    key (c.1 + 1, c.2) (by simp [IsCellCorner]),
    key (c.1 + 1, c.2 + 1) (by simp [IsCellCorner]),
    key (c.1, c.2 + 1) (by simp [IsCellCorner])] at hne

/-- A cell runs round the corners in the sense of its orientation from every door. -/
theorem circle_pushVertex {c : ℕ × ℕ} (hc : c.1 < k) (hc' : c.2 < k) (d : CellSide)
    (x y : Vertex) :
    edgeSign sq a.τ (P.cell c) x y =
      edgeChain (P.pushVertex c d 0) (P.pushVertex c d 1) x y +
        edgeChain (P.pushVertex c d 1) (P.pushVertex c d 3) x y +
        edgeChain (P.pushVertex c d 3) (P.pushVertex c d 2) x y +
        edgeChain (P.pushVertex c d 2) (P.pushVertex c d 0) x y := by
  rw [P.circle c hc hc']
  cases h : P.orient <;> cases d <;>
    simp only [pushVertex, place, h, cellRound, Bool.false_eq_true, if_false, if_true,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, edgeChain] <;>
    ring

/-- The sign of a cell on the sides round it. -/
theorem edgeSign_round {c : ℕ × ℕ} (hc : c.1 < k ∧ c.2 < k) (d : CellSide) (i : Fin 4) :
    edgeSign sq a.τ (P.cell c) (P.point (cellRound c d i)) (P.point (cellRound c d (i + 1))) =
      if P.orient then 1 else -1 := by
  have hle : ∀ j, (cellRound c d j).1 ≤ k ∧ (cellRound c d j).2 ≤ k := fun j => by
    have := isCellCorner_cellRound c d j
    simp only [IsCellCorner] at this
    omega
  have hpt : ∀ u v, P.point (cellRound c d u) = P.point (cellRound c d v) ↔
      cellRound c d u = cellRound c d v := fun u v =>
    ⟨P.point_inj _ _ (hle u).1 (hle u).2 (hle v).1 (hle v).2, congrArg _⟩
  rw [P.circle_pushVertex hc.1 hc.2 d]
  simp only [pushVertex, edgeChain, hpt]
  cases h : P.orient <;> fin_cases i <;> cases d <;>
    simp [place, h, cellRound, Prod.ext_iff]

/-- A cell has a sign on an edge of the array only if this is one of its sides. -/
theorem exists_round_of_edgeSign_ne_zero {c : ℕ × ℕ} (hc : c.1 < k ∧ c.2 < k) {p q : ℕ × ℕ}
    (hp : p.1 ≤ k ∧ p.2 ≤ k) (hq : q.1 ≤ k ∧ q.2 ≤ k)
    (h : edgeSign sq a.τ (P.cell c) (P.point p) (P.point q) ≠ 0) :
    ∃ i, (p = cellRound c .bottom i ∧ q = cellRound c .bottom (i + 1)) ∨
      (q = cellRound c .bottom i ∧ p = cellRound c .bottom (i + 1)) := by
  by_contra hn
  push Not at hn
  refine h ?_
  have key : ∀ i, edgeChain (P.point (cellRound c .bottom i))
      (P.point (cellRound c .bottom (i + 1))) (P.point p) (P.point q) = 0 := fun i => by
    have hle : ∀ j, (cellRound c .bottom j).1 ≤ k ∧ (cellRound c .bottom j).2 ≤ k := fun j => by
      have := isCellCorner_cellRound c .bottom j
      simp only [IsCellCorner] at this
      omega
    rw [edgeChain, if_neg, if_neg, sub_zero]
    · rintro ⟨e, e'⟩
      exact (hn i).2 (P.point_inj _ _ hq.1 hq.2 (hle _).1 (hle _).2 e')
        (P.point_inj _ _ hp.1 hp.2 (hle _).1 (hle _).2 e)
    · rintro ⟨e, e'⟩
      exact (hn i).1 (P.point_inj _ _ hp.1 hp.2 (hle _).1 (hle _).2 e)
        (P.point_inj _ _ hq.1 hq.2 (hle _).1 (hle _).2 e')
  rw [P.circle c hc.1 hc.2]
  have h₀ := key 0
  have h₁ := key 1
  have h₂ := key 2
  have h₃ := key 3
  simp only [cellRound, Fin.reduceAdd, Matrix.cons_val, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h₀ h₁ h₂ h₃
  rw [h₀, h₁, h₂, h₃]
  simp

/-- Two cells of the array at an edge run against each other. -/
theorem against_of_mem {c c' : ℕ × ℕ} (hc : c.1 < k ∧ c.2 < k) (hc' : c'.1 < k ∧ c'.2 < k)
    (hne : c ≠ c') {p q : ℕ × ℕ} (hp : p.1 ≤ k ∧ p.2 ≤ k) (hq : q.1 ≤ k ∧ q.2 ≤ k)
    (h : edgeSign sq a.τ (P.cell c) (P.point p) (P.point q) ≠ 0)
    (h' : edgeSign sq a.τ (P.cell c') (P.point p) (P.point q) ≠ 0) :
    edgeSign sq a.τ (P.cell c') (P.point p) (P.point q) =
      -edgeSign sq a.τ (P.cell c) (P.point p) (P.point q) := by
  have hsame : ∀ i j, cellRound c .bottom i = cellRound c' .bottom j →
      cellRound c .bottom (i + 1) = cellRound c' .bottom (j + 1) → False := fun i j e e' =>
    hne (by fin_cases i <;> fin_cases j <;> simp [cellRound, Prod.ext_iff] at e e' ⊢ <;> omega)
  obtain ⟨i, hi⟩ := P.exists_round_of_edgeSign_ne_zero hc hp hq h
  obtain ⟨j, hj⟩ := P.exists_round_of_edgeSign_ne_zero hc' hp hq h'
  rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hj with ⟨e, e'⟩ | ⟨e, e'⟩
  · exact (hsame i j e e').elim
  · rw [P.edgeSign_round hc .bottom i, e, e', edgeSign_swap,
      P.edgeSign_round hc' .bottom j]
  · rw [edgeSign_swap (P.cell c), P.edgeSign_round hc .bottom i, neg_neg, e, e',
      P.edgeSign_round hc' .bottom j]
  · exact (hsame i j e e').elim

/-- **The conditions on one push in a flat patch.**  A square of the patch can be pushed onto two
of its corners from the opposite side as soon as these corners are good where they lie on the
border and the others run against it on each new side without an inner end. -/
theorem canPush {c : ℕ × ℕ} (hc : c.1 < k ∧ c.2 < k) (d : CellSide)
    (hpoint : ∀ i : Fin 4, i = 2 ∨ i = 3 → IsInnerPoint k (cellRound c d i) ∨
      (P.point (cellRound c d i) ∉ a.S ∧
        ((P.point (cellRound c d i)).level % 2 = 0 →
          IsFreeAt sq a.τ (P.cell c) (P.point (cellRound c d i))) ∧
        (P.level ≠ 0 → ∀ r, a.lev r = 0 →
          P.point (cellRound c d i) ∉ squareVertices (sq r))))
    (hborder : ∀ i j : Fin 4, (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 0) →
      IsInnerPoint k (cellRound c d i) ∨ IsInnerPoint k (cellRound c d j) ∨
        ∀ r, r ≠ P.cell c →
          edgeSign sq a.τ r (P.point (cellRound c d i)) (P.point (cellRound c d j)) ≠ 0 →
          edgeSign sq a.τ r (P.point (cellRound c d i)) (P.point (cellRound c d j)) =
            -edgeSign sq a.τ (P.cell c) (P.point (cellRound c d i))
              (P.point (cellRound c d j))) :
    CanPush sq a (P.cell c) (P.pushVertex c d 0) (P.pushVertex c d 1) (P.pushVertex c d 2)
      (P.pushVertex c d 3) := by
  have hle : ∀ i, (cellRound c d i).1 ≤ k ∧ (cellRound c d i).2 ≤ k := fun i => by
    have := isCellCorner_cellRound c d i
    simp only [IsCellCorner] at this
    omega
  have hgood : ∀ i : Fin 4, i = 2 ∨ i = 3 → P.point (cellRound c d i) ∉ a.S ∧
      ((P.point (cellRound c d i)).level % 2 = 0 →
        IsFreeAt sq a.τ (P.cell c) (P.point (cellRound c d i))) ∧
      (P.level ≠ 0 → ∀ r, a.lev r = 0 →
        P.point (cellRound c d i) ∉ squareVertices (sq r)) := fun i hi => by
    rcases hpoint i hi with h | h
    · refine ⟨P.notMem _ h, fun _ => P.free c _ h (isCellCorner_cellRound c d i),
        fun hl r hr hmem => hl ?_⟩
      obtain ⟨c', h₁, h₂, rfl, -⟩ := P.squares r _ h hmem
      rw [← P.lev_eq c' h₁ h₂, hr]
    · exact h
  have hpair : ∀ i j : Fin 4, (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 0) →
      ∀ r, r ≠ P.cell c →
        edgeSign sq a.τ r (P.point (cellRound c d i)) (P.point (cellRound c d j)) ≠ 0 →
        edgeSign sq a.τ r (P.point (cellRound c d i)) (P.point (cellRound c d j)) =
          -edgeSign sq a.τ (P.cell c) (P.point (cellRound c d i)) (P.point (cellRound c d j)) := by
    intro i j hij r hr hne
    have hin := (hborder i j hij).imp_right (Or.imp_right fun h => h r hr hne)
    have hb := (edgeSign_ne_zero_iff _ _ _ _).1 hne
    have hcell : edgeSign sq a.τ (P.cell c) (P.point (cellRound c d i))
        (P.point (cellRound c d j)) ≠ 0 := by
      obtain rfl : j = i + 1 := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      rw [P.edgeSign_round hc d i]
      split <;> decide
    have hfrom : ∀ u, IsInnerPoint k (cellRound c d u) →
        P.point (cellRound c d u) ∈ squareVertices (sq r) →
        edgeSign sq a.τ r (P.point (cellRound c d i)) (P.point (cellRound c d j)) =
          -edgeSign sq a.τ (P.cell c) (P.point (cellRound c d i))
            (P.point (cellRound c d j)) := fun u hu hmem => by
      obtain ⟨c', h₁, h₂, rfl, -⟩ := P.squares r _ hu hmem
      exact P.against_of_mem hc ⟨h₁, h₂⟩ (fun e => hr (e ▸ rfl)) (hle i) (hle j) hcell hne
    rcases hin with h | h | h
    · exact hfrom i h (mem_squareVertices_of_boundary_ne_zero hb)
    · exact hfrom j h (mem_squareVertices_of_boundary_ne_zero (u := P.point (cellRound c d j))
        (v := P.point (cellRound c d i)) (by rw [boundary_swap]; exact neg_ne_zero.2 hb))
    · exact h
  refine ⟨P.circle_pushVertex hc.1 hc.2 d, ?_, fun e => ?_, fun r x y hr hne hside => ?_,
    fun w hw hev => ?_, fun hl r hr => ?_⟩
  · cases h : P.orient <;> simp only [pushVertex, place, h, Bool.false_eq_true, if_false, if_true,
      Matrix.cons_val]
    exacts [⟨(hgood 2 (.inl rfl)).1, (hgood 3 (.inr rfl)).1⟩,
      ⟨(hgood 3 (.inr rfl)).1, (hgood 2 (.inl rfl)).1⟩]
  · have := P.point_inj _ _ (hle _).1 (hle _).2 (hle _).1 (hle _).2 e
    cases h : P.orient <;> cases d <;> simp [place, h, cellRound, Prod.ext_iff] at this
  · have hback : ∀ i j : Fin 4, (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 0) →
        x = P.point (cellRound c d j) → y = P.point (cellRound c d i) →
        edgeSign sq a.τ r x y = -edgeSign sq a.τ (P.cell c) x y := by
      rintro i j hij rfl rfl
      rw [edgeSign_swap r, edgeSign_swap (P.cell c)] at *
      rw [hpair i j hij r hr (fun e => hne (by rw [e, neg_zero]))]
    cases h : P.orient <;> simp only [IsNewSide, pushVertex, place, h, Bool.false_eq_true,
      if_false, if_true, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one] at hside
    · rcases hside with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hpair 1 2 (.inl ⟨rfl, rfl⟩) r hr hne, hpair 2 3 (.inr (.inl ⟨rfl, rfl⟩)) r hr hne,
        hpair 3 0 (.inr (.inr ⟨rfl, rfl⟩)) r hr hne]
    · rcases hside with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
      exacts [hback 3 0 (.inr (.inr ⟨rfl, rfl⟩)) hx hy, hback 2 3 (.inr (.inl ⟨rfl, rfl⟩)) hx hy,
        hback 1 2 (.inl ⟨rfl, rfl⟩) hx hy]
  · cases h : P.orient <;> simp only [pushVertex, place, h, Bool.false_eq_true, if_false, if_true,
      Matrix.cons_val] at hw <;> rcases hw with rfl | rfl
    exacts [(hgood 2 (.inl rfl)).2.1 hev, (hgood 3 (.inr rfl)).2.1 hev,
      (hgood 3 (.inr rfl)).2.1 hev, (hgood 2 (.inl rfl)).2.1 hev]
  · rw [P.lev_eq c hc.1 hc.2] at hl
    cases h : P.orient <;> simp only [pushVertex, place, h, Bool.false_eq_true, if_false, if_true,
      Matrix.cons_val]
    exacts [⟨(hgood 2 (.inl rfl)).2.2 hl r hr, (hgood 3 (.inr rfl)).2.2 hl r hr⟩,
      ⟨(hgood 3 (.inr rfl)).2.2 hl r hr, (hgood 2 (.inl rfl)).2.2 hl r hr⟩]

/-- A square of level `0` entered over an edge with an inner end meets no level `1` there. -/
theorem slit_of_inner {p : ℕ × ℕ} (hp : IsInnerPoint k p) (hl : P.level = 0) {x y : Vertex}
    (hxy : x = P.point p ∨ y = P.point p) (s : ι) (hs : a.lev s = 1) :
    edgeSign sq a.τ s x y = 0 := by
  by_contra hne
  have hb := (edgeSign_ne_zero_iff _ _ _ _).1 hne
  have hmem : P.point p ∈ squareVertices (sq s) := by
    rcases hxy with rfl | rfl
    · exact mem_squareVertices_of_boundary_ne_zero hb
    · exact mem_squareVertices_of_boundary_ne_zero (u := P.point p) (v := x)
        (by rw [boundary_swap]; exact neg_ne_zero.2 hb)
  obtain ⟨c, h₁, h₂, rfl, -⟩ := P.squares s p hp hmem
  rw [P.lev_eq c h₁ h₂, hl] at hs
  omega

end FlatPatch

end FloerLinks.Detection
