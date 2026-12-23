/-
Lemmas only: lattice curves as grid diagrams, lattice chains bounded by them as tiled surfaces.
-/
import Canon.Lemmas.Grid.CubicalTiles.Tiles
import Mathlib.Data.Finset.Sort

/-!
# Lattice curves and the chains of squares they bound

A lattice curve is a finite set `S` of vertices with a successor permutation `next` that moves
along lattice edges and never straight back.  The vertices of even level number the columns and
those of odd level the rows, in the straightening order; the `O` of a column lies in the row of
the successor and its `X` in the row of the predecessor
(`Grid.Cubical.IsCurve.exists_diagram`).

A signed family of squares with all vertices in `S` whose boundary is the curve becomes a tiled
surface of this diagram (`Grid.Cubical.IsCurve.exists_isTiling`).
-/

namespace Grid.Cubical

/-- A finite set of lattice vertices is the range of an increasing numbering. -/
theorem exists_numbering (S : Finset Vertex) {n : ℕ} (h : S.card = n) :
    ∃ f : Fin n → Vertex, (∀ ⦃i j⦄, i < j → Precedes (f i) (f j)) ∧ Set.range f = S := by
  classical
  have : IsStrictTotalOrder Vertex Precedes :=
    { trichotomous := fun a b hab hba =>
        ((precedes_or_eq_or_precedes a b).resolve_left hab).resolve_right hba
      irrefl := Precedes.irrefl
      trans := fun _ _ _ => Precedes.trans }
  let _ := linearOrderOfSTO Precedes
  exact ⟨S.orderEmbOfFin h, fun i j hij => (S.orderEmbOfFin h).strictMono hij,
    S.range_orderEmbOfFin h⟩

/-- The edge from `a` to `b` as an antisymmetric function of its ends. -/
def edgeChain (a b u v : Vertex) : ℤ :=
  (if u = a ∧ v = b then 1 else 0) - (if u = b ∧ v = a then 1 else 0)

/-- Reversing an edge changes its sign. -/
theorem edgeChain_swap (a b u v : Vertex) : edgeChain b a u v = -edgeChain a b u v := by
  unfold edgeChain
  omega

/-- The boundary circle of a square, through the lowest vertex, the middle vertex on the first
axis, the highest vertex and the middle vertex on the second axis. -/
def Square.boundary (s : Square) (u v : Vertex) : ℤ :=
  edgeChain s.base s.middle₁ u v + edgeChain s.middle₁ s.top u v +
    edgeChain s.top s.middle₂ u v + edgeChain s.middle₂ s.base u v

/-- The boundary circle through the ends of the two intervals of a square is, up to sign, the
boundary of the square. -/
theorem Square.exists_boundary_eq (s : Square) :
    ∃ ε : ℤˣ, ∀ u v, (edgeChain s.start s.first u v + edgeChain s.first s.stop u v +
      edgeChain s.stop s.second u v + edgeChain s.second s.start u v) =
        (ε : ℤ) * s.boundary u v := by
  by_cases hw : s.Wraps <;> by_cases hz : s.base.z % 2 = 1
  all_goals simp only [start, stop, first, second, boundary, hw, hz, ↓reduceIte]
  · refine ⟨-1, fun u v => ?_⟩
    simp only [Units.val_neg, Units.val_one, edgeChain]
    ring
  · exact absurd hw.2 hz
  · refine ⟨1, fun u v => ?_⟩
    simp only [Units.val_one, one_mul]
  · refine ⟨-1, fun u v => ?_⟩
    simp only [Units.val_neg, Units.val_one, edgeChain]
    ring

variable {n : ℕ} {cols rows : Fin n → Vertex}

/-- The columns are numbered by vertices of even level and the rows by those of odd level. -/
structure IsBipartite (cols rows : Fin n → Vertex) : Prop where
  /-- The vertices of the columns have even level. -/
  cols_level : ∀ i, (cols i).level % 2 = 0
  /-- The vertices of the rows have odd level. -/
  rows_level : ∀ i, (rows i).level % 2 = 1

/-- The corners of the tile of a square are, up to a sign, the boundary of the square. -/
theorem Square.IsTileOf.exists_cornerChain_eq {s : Square} {T : RectB n}
    (hT : s.IsTileOf cols rows T) (h : IsStraightened cols rows) (hp : IsBipartite cols rows) :
    ∃ ε : ℤˣ, ∀ p, cornerChain T p = (ε : ℤ) * s.boundary (cols p.1) (rows p.2) := by
  classical
  obtain ⟨ε, hε⟩ := s.exists_boundary_eq
  have ic := injective_of_precedes h.cols_precedes
  have ir := injective_of_precedes h.rows_precedes
  have hd : ∀ i j, cols i ≠ rows j := fun i j e => by
    have h₁ := hp.cols_level i
    have h₂ := hp.rows_level j
    rw [e] at h₁
    omega
  have key : ∀ (a b : Fin n) (p : Fin n × Fin n),
      ((if (a, b) = p then 1 else 0 : ℤ) = edgeChain (cols a) (rows b) (cols p.1) (rows p.2)) := by
    intro a b p
    have h₁ : cols p.1 = cols a ↔ a = p.1 := ic.eq_iff.trans eq_comm
    have h₂ : rows p.2 = rows b ↔ b = p.2 := ir.eq_iff.trans eq_comm
    simp only [edgeChain, h₁, h₂, hd p.1 b, false_and, if_false, sub_zero, Prod.ext_iff]
  have e : ((ε : ℤ) * (ε : ℤ)) = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  rcases hT with ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩
  · refine ⟨ε, fun p => ?_⟩
    simp only [cornerChain, cornerSum, key, h₁, h₂, h₃, h₄, ← hε]
    simp only [edgeChain]
    ring
  · refine ⟨-ε, fun p => ?_⟩
    simp only [cornerChain, cornerSum, key, h₁, h₂, h₃, h₄, Units.val_neg, neg_mul, ← hε]
    simp only [edgeChain]
    ring

/-- A curve of the lattice: the successor stays in `S`, is a neighbour and is not also the
predecessor. -/
structure IsCurve (S : Finset Vertex) (next : Equiv.Perm Vertex) : Prop where
  /-- The successor of a vertex of the curve is on the curve. -/
  mem : ∀ v, v ∈ S ↔ next v ∈ S
  /-- A vertex and its successor are neighbours. -/
  adjacent : ∀ v ∈ S, Adjacent v (next v)
  /-- The curve does not turn straight back. -/
  not_back : ∀ v ∈ S, next (next v) ≠ v

/-- The curve as an antisymmetric function of the ends of an edge. -/
def curveChain (S : Finset Vertex) (next : Equiv.Perm Vertex) (u v : Vertex) : ℤ :=
  (if u ∈ S ∧ next u = v then 1 else 0) - (if v ∈ S ∧ next v = u then 1 else 0)

/-- The diagram `G` records the curve: the `O` of a column lies in the row of the successor and
its `X` in the row of the predecessor. -/
structure Records (G : Diagram n) (cols rows : Fin n → Vertex) (S : Finset Vertex)
    (next : Equiv.Perm Vertex) : Prop where
  /-- The numbering increases. -/
  straightened : IsStraightened cols rows
  /-- Columns are even, rows odd. -/
  bipartite : IsBipartite cols rows
  /-- The lines of the grid are numbered by all vertices of the curve. -/
  mem_iff : ∀ v, v ∈ S ↔ v ∈ Set.range cols ∨ v ∈ Set.range rows
  /-- The row of the `O` is the successor. -/
  rows_O : ∀ i, rows (G.O i) = next (cols i)
  /-- The row of the `X` is the predecessor. -/
  rows_X : ∀ i, next (rows (G.X i)) = cols i

variable {S : Finset Vertex} {next : Equiv.Perm Vertex}

/-- Neighbours have levels of different parity. -/
theorem Adjacent.level_emod {u v : Vertex} (h : Adjacent u v) :
    v.level % 2 = 1 - u.level % 2 := by
  unfold Adjacent Vertex.level at *
  omega

/-- A lattice curve is recorded by a grid diagram. -/
theorem IsCurve.exists_diagram (h : IsCurve S next) :
    ∃ (n : ℕ) (cols rows : Fin n → Vertex) (G : Diagram n), Records G cols rows S next := by
  classical
  set E := S.filter fun v => v.level % 2 = 0 with hE
  set O := S.filter fun v => v.level % 2 = 1 with hO
  have h₀ : ∀ v ∈ E, next v ∈ O := fun v hv => by
    rw [hE, Finset.mem_filter] at hv
    rw [hO, Finset.mem_filter]
    have := (h.adjacent v hv.1).level_emod
    exact ⟨(h.mem v).1 hv.1, by omega⟩
  have h₁ : ∀ v ∈ O, next v ∈ E := fun v hv => by
    rw [hO, Finset.mem_filter] at hv
    rw [hE, Finset.mem_filter]
    have := (h.adjacent v hv.1).level_emod
    exact ⟨(h.mem v).1 hv.1, by omega⟩
  have hcard : O.card = E.card :=
    le_antisymm (Finset.card_le_card_of_injOn next h₁ next.injective.injOn)
      (Finset.card_le_card_of_injOn next h₀ next.injective.injOn)
  obtain ⟨c, hc, hcr⟩ := exists_numbering E rfl
  obtain ⟨r, hr, hrr⟩ := exists_numbering O hcard
  have hcE : ∀ i, c i ∈ E := fun i => by
    have : c i ∈ Set.range c := ⟨i, rfl⟩
    rwa [hcr, Finset.mem_coe] at this
  have hrO : ∀ i, r i ∈ O := fun i => by
    have : r i ∈ Set.range r := ⟨i, rfl⟩
    rwa [hrr, Finset.mem_coe] at this
  have hr' : ∀ v ∈ O, ∃ i, r i = v := fun v hv => by
    rwa [← Finset.mem_coe, ← hrr] at hv
  have hmem : ∀ v ∈ E, v ∈ S := fun v hv => (Finset.mem_filter.1 hv).1
  choose fO hfO using fun i => hr' _ (h₀ _ (hcE i))
  have hsymm : ∀ i, next.symm (c i) ∈ O := fun i => by
    have hS : next.symm (c i) ∈ S := (h.mem _).2 (by simpa using hmem _ (hcE i))
    have hl := (h.adjacent _ hS).level_emod
    have hlev := (Finset.mem_filter.1 (hcE i)).2
    rw [Equiv.apply_symm_apply] at hl
    exact Finset.mem_filter.2 ⟨hS, by omega⟩
  choose fX hfX using fun i => hr' _ (hsymm i)
  have iO : Function.Injective fO := fun i j e =>
    injective_of_precedes hc (next.injective (by rw [← hfO i, ← hfO j, e]))
  have iX : Function.Injective fX := fun i j e =>
    injective_of_precedes hc (next.symm.injective (by rw [← hfX i, ← hfX j, e]))
  have hne : ∀ i, fO i ≠ fX i := fun i e => by
    apply h.not_back _ ((h.mem _).2 (by simpa using hmem _ (hcE i)) : next.symm (c i) ∈ S)
    rw [Equiv.apply_symm_apply, ← hfO i, e, hfX i]
  refine ⟨E.card, c, r, ⟨Equiv.ofBijective fO (Finite.injective_iff_bijective.1 iO),
    Equiv.ofBijective fX (Finite.injective_iff_bijective.1 iX), hne⟩,
    ⟨hc, hr⟩, ⟨fun i => (Finset.mem_filter.1 (hcE i)).2,
      fun i => (Finset.mem_filter.1 (hrO i)).2⟩, fun v => ?_, fun i => hfO i,
    fun i => by simp [hfX i]⟩
  rw [hcr, hrr]
  simp only [hE, hO, Finset.mem_coe, Finset.mem_filter]
  constructor
  · intro hv
    rcases Int.emod_two_eq v.level with e | e
    exacts [Or.inl ⟨hv, e⟩, Or.inr ⟨hv, e⟩]
  · rintro (hv | hv) <;> exact hv.1

variable {G : Diagram n}

/-- The decorations are edge cells. -/
theorem Records.isEdgeCell (h : Records G cols rows S next) (hcv : IsCurve S next) (i : Fin n) :
    IsEdgeCell cols rows (i, G.O i) ∧ IsEdgeCell cols rows (i, G.X i) := by
  constructor
  · have hS : cols i ∈ S := (h.mem_iff _).2 (Or.inl ⟨i, rfl⟩)
    simpa [IsEdgeCell, h.rows_O i] using hcv.adjacent _ hS
  · have hS : rows (G.X i) ∈ S := (h.mem_iff _).2 (Or.inr ⟨_, rfl⟩)
    have := (hcv.adjacent _ hS).symm
    rwa [h.rows_X i] at this

/-- On the cells the curve is `O - X`. -/
theorem Records.curveChain_eq (h : Records G cols rows S next) (p : Fin n × Fin n) :
    curveChain S next (cols p.1) (rows p.2) =
      (if G.O p.1 = p.2 then 1 else 0) - (if G.X p.1 = p.2 then 1 else 0) := by
  have ir := injective_of_precedes h.straightened.rows_precedes
  have hS : cols p.1 ∈ S ∧ rows p.2 ∈ S :=
    ⟨(h.mem_iff _).2 (Or.inl ⟨_, rfl⟩), (h.mem_iff _).2 (Or.inr ⟨_, rfl⟩)⟩
  have h₁ : next (cols p.1) = rows p.2 ↔ G.O p.1 = p.2 := by rw [← h.rows_O, ir.eq_iff]
  have h₂ : next (rows p.2) = cols p.1 ↔ G.X p.1 = p.2 := by
    rw [← h.rows_X, next.injective.eq_iff, ir.eq_iff, eq_comm]
  simp only [curveChain, hS, true_and, h₁, h₂]

/-- Following the link of the diagram is moving two steps along the curve. -/
theorem Records.cols_next (h : Records G cols rows S next) (i : Fin n) :
    cols (G.next i) = next (next (cols i)) := by
  rw [← h.rows_O i, ← h.rows_X (G.next i)]
  simp [Diagram.next]

/-- Iterates of the link of the diagram are iterates of two steps along the curve. -/
theorem Records.cols_iterate_next (h : Records G cols rows S next) (i : Fin n) (k : ℕ) :
    cols (G.next^[k] i) = next^[2 * k] (cols i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', h.cols_next, ih, Nat.mul_succ,
      ← Function.iterate_succ_apply' next, ← Function.iterate_succ_apply' next]

/-- The levels along a curve alternate in parity. -/
theorem IsCurve.level_iterate (hcv : IsCurve S next) {v : Vertex} (hv : v ∈ S) (k : ℕ) :
    next^[k] v ∈ S ∧ (next^[k] v).level % 2 = (v.level + k) % 2 := by
  induction k with
  | zero => simp [hv]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have := (hcv.adjacent _ ih.1).level_emod
    exact ⟨(hcv.mem _).1 ih.1, by push_cast; omega⟩

/-- If the curve is one circle, so is the link of the diagram. -/
theorem Records.sameCycle (h : Records G cols rows S next) (hcv : IsCurve S next)
    (hone : ∀ u ∈ S, ∀ v ∈ S, ∃ k : ℕ, next^[k] u = v) (i j : Fin n) :
    G.next.SameCycle i j := by
  have hS : cols i ∈ S := (h.mem_iff _).2 (Or.inl ⟨i, rfl⟩)
  obtain ⟨k, hk⟩ := hone _ hS _ ((h.mem_iff _).2 (Or.inl ⟨j, rfl⟩))
  have hl := (hcv.level_iterate hS k).2
  rw [hk, Int.add_emod, h.bipartite.cols_level, h.bipartite.cols_level] at hl
  obtain ⟨m, rfl⟩ : 2 ∣ k := by omega
  refine ⟨m, injective_of_precedes h.straightened.cols_precedes ?_⟩
  rw [zpow_natCast, ← hk, ← h.cols_iterate_next i m, Equiv.Perm.coe_pow]

/-- A square with all vertices on the curve has a tile. -/
theorem Records.exists_isTileOf (h : Records G cols rows S next) {s : Square}
    (hs : s.base ∈ S ∧ s.middle₁ ∈ S ∧ s.middle₂ ∈ S ∧ s.top ∈ S) :
    ∃ T : RectB n, s.IsTileOf cols rows T := by
  obtain ⟨hb, h₁, h₂, ht⟩ := hs
  have hS : s.start ∈ S ∧ s.stop ∈ S ∧ s.first ∈ S ∧ s.second ∈ S := by
    unfold Square.start Square.stop Square.first Square.second
    split_ifs <;> exact ⟨by assumption, by assumption, by assumption, by assumption⟩
  have even : ∀ v ∈ S, v.level % 2 = 0 → v ∈ Set.range cols := fun v hv e => by
    rcases (h.mem_iff v).1 hv with h' | ⟨j, rfl⟩
    · exact h'
    · have := h.bipartite.rows_level j
      omega
  have odd : ∀ v ∈ S, v.level % 2 = 1 → v ∈ Set.range rows := fun v hv e => by
    rcases (h.mem_iff v).1 hv with ⟨j, rfl⟩ | h'
    · have := h.bipartite.cols_level j
      omega
    · exact h'
  apply Square.exists_isTileOf
  obtain ⟨e₁, e₂⟩ := s.level_first_second
  obtain ⟨a, b, c, d⟩ := hS
  have e := s.level_start_stop
  rcases Int.emod_two_eq s.base.level with e' | e'
  · exact Or.inl ⟨even _ a (by omega), even _ b (by omega), odd _ c (by omega), odd _ d (by omega)⟩
  · exact Or.inr ⟨even _ c (by omega), even _ d (by omega), odd _ a (by omega), odd _ b (by omega)⟩

/-- A chain of squares with all vertices on the curve, bounded by the curve, is a tiled surface
of its diagram. -/
theorem Records.exists_isTiling {ι : Type*} [Fintype ι] (h : Records G cols rows S next)
    (hcv : IsCurve S next) (sq : ι → Square) (τ : ι → ℤˣ)
    (hs : ∀ t, (sq t).base ∈ S ∧ (sq t).middle₁ ∈ S ∧ (sq t).middle₂ ∈ S ∧ (sq t).top ∈ S)
    (hbd : ∀ u v, ∑ t, (τ t : ℤ) * (sq t).boundary u v = curveChain S next u v) :
    ∃ (T : ι → RectB n) (σ : ι → ℤˣ),
      (∀ t, (sq t).IsTileOf cols rows (T t)) ∧ G.IsTiling T σ := by
  choose T hT using fun t => h.exists_isTileOf (hs t)
  choose ε hε using fun t => (hT t).exists_cornerChain_eq h.straightened h.bipartite
  refine ⟨T, fun t => -(τ t * ε t), hT, ?_, ?_, ?_, ?_⟩
  · exact fun t i => (hT t).not_inTileBlock h.straightened (h.isEdgeCell hcv i).2
  · exact fun t i => (hT t).not_inTileBlock h.straightened (h.isEdgeCell hcv i).1
  · exact not_inTileBlock_corner h.straightened hT
  · intro p
    have e : ∀ t, ((-(τ t * ε t) : ℤˣ) : ℤ) * cornerChain (T t) p =
        -((τ t : ℤ) * (sq t).boundary (cols p.1) (rows p.2)) := fun t => by
      have : (ε t : ℤ) * (ε t : ℤ) = 1 := by
        rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
      rw [hε t p, Units.val_neg, Units.val_mul]
      linear_combination
        (-((τ t : ℤ) * (sq t).boundary (cols p.1) (rows p.2))) * this
    rw [Finset.sum_congr rfl fun t _ => e t, Finset.sum_neg_distrib, hbd, h.curveChain_eq, neg_sub]

end Grid.Cubical
