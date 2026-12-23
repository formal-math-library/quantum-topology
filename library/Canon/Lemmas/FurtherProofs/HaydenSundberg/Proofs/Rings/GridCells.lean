/-
Polygons of the components of a grid diagram, and cells along them.
-/
import Canon.Lemmas.Knot.PolygonChain.Isotopy
import Canon.Lemmas.FurtherProofs.HaydenSundberg.CoordinateBox
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.ComplementCertificate

/-!
# Polygons of grid diagrams

A component of a grid diagram is a closed polygon with edges along the axes: over the columns at
height one, below the rows at height minus one, and across the plane at the markings.  Boxes about
these edges are disjoint unless the edges are the same or neighbours.

## Main definitions

* `FurtherProofs.HaydenSundberg.cornerVertex`: the vertices.
* `FurtherProofs.HaydenSundberg.cornerCell`: the boxes.
* `FurtherProofs.HaydenSundberg.gridPolygon`: the polygon in integers.

## Main results

* `FurtherProofs.HaydenSundberg.exists_of_mem_cornerCell`: boxes that meet.
-/

open Set
open scoped InnerProductSpace

noncomputable section

namespace FurtherProofs.HaydenSundberg

open Canon

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} (G : GridDiagram n) (b : Fin n) (k : ℤ)

/-- The column of the marking `k` of the component through the column `b`. -/
def cornerColumn : Fin n := (G.componentPerm ^ (k / 2)) b

/-- The row of the marking `k`. -/
def cornerRow : Fin n := G.X (cornerColumn G b (k + 1))

variable {k}

/-- An even marking and the next one are in one column. -/
theorem cornerColumn_of_even (h : Even k) :
    cornerColumn G b (k + 1) = cornerColumn G b k := by
  obtain ⟨m, rfl⟩ := h
  simp only [cornerColumn]
  congr 2
  omega

/-- After an odd marking comes the next column of the component. -/
theorem cornerColumn_of_odd (h : Odd k) :
    cornerColumn G b (k + 1) = G.componentPerm (cornerColumn G b k) := by
  obtain ⟨m, rfl⟩ := h
  simp only [cornerColumn]
  rw [← Equiv.Perm.mul_apply, ← zpow_one_add]
  congr 2
  omega

/-- The even markings are of the kind `X`. -/
theorem cornerRow_of_even (h : Even k) : cornerRow G b k = G.X (cornerColumn G b k) := by
  rw [cornerRow, cornerColumn_of_even G b h]

/-- The odd markings are of the kind `O`. -/
theorem cornerRow_of_odd (h : Odd k) : cornerRow G b k = G.O (cornerColumn G b k) := by
  rw [cornerRow, cornerColumn_of_odd G b h]
  simp [GridDiagram.componentPerm]

/-- Along a row the row stays. -/
theorem cornerRow_add_one_of_odd (h : Odd k) : cornerRow G b (k + 1) = cornerRow G b k := by
  rw [cornerRow_of_even G b h.add_one, cornerRow]

variable (k) in
/-- The marking `k` as a point of the plane. -/
def gridCorner : E3 := !₂[(cornerColumn G b k : ℝ), (cornerRow G b k : ℝ), 0]

/-- The upward unit vector. -/
def upward : E3 := !₂[0, 0, 1]

/-- The two edges at a marking are orthogonal. -/
theorem inner_gridCorner_sub :
    ⟪gridCorner G b k - gridCorner G b (k - 1), gridCorner G b (k + 1) - gridCorner G b k⟫_ℝ =
      0 := by
  have key : ∀ j : ℤ, ⟪gridCorner G b (j + 1) - gridCorner G b j,
      gridCorner G b (j + 2) - gridCorner G b (j + 1)⟫_ℝ = 0 := fun j => by
    have e : j + 2 = j + 1 + 1 := by ring
    rcases Int.even_or_odd j with h | h
    · simp [PiLp.inner_apply, Fin.sum_univ_three, gridCorner, cornerColumn_of_even G b h, e,
        cornerRow_add_one_of_odd G b h.add_one]
    · simp [PiLp.inner_apply, Fin.sum_univ_three, gridCorner, cornerColumn_of_even G b h.add_one, e,
        cornerRow_add_one_of_odd G b h]
  have := key (k - 1)
  rwa [sub_add_cancel, show k - 1 + 2 = k + 1 by ring] at this

/-- An edge has length one at least. -/
theorem one_le_inner_gridCorner_sub :
    1 ≤ ⟪gridCorner G b (k + 1) - gridCorner G b k,
      gridCorner G b (k + 1) - gridCorner G b k⟫_ℝ := by
  have key : ∀ i j : Fin n, i ≠ j → (1 : ℝ) ≤ |(i : ℝ) - j| := fun i j h => by
    have h1 : ((i : ℕ) : ℤ) - (j : ℕ) ≠ 0 :=
      sub_ne_zero.2 fun e => h (Fin.ext (by exact_mod_cast e))
    exact_mod_cast Int.one_le_abs h1
  rcases Int.even_or_odd k with h | h
  · have h1 : cornerRow G b (k + 1) ≠ cornerRow G b k := by
      rw [cornerRow_of_odd G b h.add_one, cornerRow_of_even G b h, cornerColumn_of_even G b h]
      exact G.O_ne_X _
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simpa [gridCorner, cornerColumn_of_even G b h] using key _ _ h1
  · have h1 : cornerColumn G b (k + 1) ≠ cornerColumn G b k := by
      rw [cornerColumn_of_odd G b h]
      exact G.componentPerm_ne _
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simpa [gridCorner, cornerRow_add_one_of_odd G b h] using key _ _ h1

/-- The side of the plane, above at the columns and below at the rows, on which the vertex `j` of
the polygon of the component lies. -/
def cornerSide (j : ℤ) : ℤ := if j % 4 = 1 ∨ j % 4 = 2 then 1 else -1

/-- At an even marking the polygon crosses the plane upwards. -/
theorem cornerSide_of_even (h : Even k) : cornerSide (2 * k) = -1 ∧ cornerSide (2 * k + 1) = 1 := by
  obtain ⟨m, rfl⟩ := h
  constructor <;> rw [cornerSide]
  · rw [if_neg (by omega)]
  · rw [if_pos (by omega)]

/-- At an odd marking the polygon crosses the plane downwards. -/
theorem cornerSide_of_odd (h : Odd k) : cornerSide (2 * k) = 1 ∧ cornerSide (2 * k + 1) = -1 := by
  obtain ⟨m, rfl⟩ := h
  constructor <;> rw [cornerSide]
  · rw [if_pos (by omega)]
  · rw [if_neg (by omega)]

/-- The vertices of the polygon of the component: at each marking an edge crosses the plane. -/
def cornerVertex (j : ℤ) : E3 := gridCorner G b (j / 2) + (cornerSide j : ℝ) • upward

/-- The cells along the polygon: a column about each marking, and the rectangle over a column or
below a row from the height `z` on. -/
def cornerCell (z : ℝ) (j : ℤ) : Set E3 :=
  let p := gridCorner G b (j / 2)
  let q := gridCorner G b (j / 2 + 1)
  if Even j then coordinateBox ![p 0 - 1 / 4, p 1 - 1 / 4, -1] ![p 0 + 1 / 4, p 1 + 1 / 4, 1]
  else if Even (j / 2) then coordinateBox ![min (p 0) (q 0), min (p 1) (q 1), z]
    ![max (p 0) (q 0), max (p 1) (q 1), 1]
  else coordinateBox ![min (p 0) (q 0), min (p 1) (q 1), -1]
    ![max (p 0) (q 0), max (p 1) (q 1), -z]

/-- The markings repeat with the columns. -/
theorem gridCorner_add {N : ℤ} (hN : (G.componentPerm ^ N) b = b) (k : ℤ) :
    gridCorner G b (k + 2 * N) = gridCorner G b k := by
  have h : ∀ k, cornerColumn G b (k + 2 * N) = cornerColumn G b k := fun k => by
    rw [cornerColumn, Int.add_mul_ediv_left _ _ two_ne_zero, zpow_add, Equiv.Perm.mul_apply, hN]
    rfl
  simp only [gridCorner, cornerRow, add_right_comm k, h]

/-- The vertices repeat with the columns. -/
theorem cornerVertex_add {N : ℤ} (hN : (G.componentPerm ^ N) b = b) (j : ℤ) :
    cornerVertex G b (j + 4 * N) = cornerVertex G b j := by
  have h : (j + 4 * N) / 2 = j / 2 + 2 * N := by omega
  have h' : (j + 4 * N) % 4 = j % 4 := by omega
  rw [cornerVertex, h, gridCorner_add G b hN, cornerSide, h']
  rfl

/-- The cells repeat with the columns. -/
theorem cornerCell_add {N : ℤ} (hN : (G.componentPerm ^ N) b = b) (z : ℝ) (j : ℤ) :
    cornerCell G b z (j + 4 * N) = cornerCell G b z j := by
  have h : (j + 4 * N) / 2 = j / 2 + 2 * N := by omega
  have h1 : Even (j + 4 * N) ↔ Even j := by
    rw [Int.even_add]
    simp [show Even (4 * N) from ⟨2 * N, by ring⟩]
  have h2 : Even (j / 2 + 2 * N) ↔ Even (j / 2) := by
    rw [Int.even_add]
    simp
  simp only [cornerCell, h, h1, h2, add_right_comm (j / 2), gridCorner_add G b hN]

/-- The cells of an edge over a column contain points over the column alone. -/
theorem mem_cornerCell_even {z : ℝ} (hk : Even k) {p : E3}
    (hp : p ∈ cornerCell G b z (2 * k + 1)) : p 0 = cornerColumn G b k ∧ z ≤ p 2 := by
  have h : (2 * k + 1) / 2 = k := by omega
  have h1 : ¬Even (2 * k + 1) := by simp
  simp only [cornerCell, h, if_neg h1, if_pos hk] at hp
  have h0 := hp 0
  have h2 := hp 2
  simp only [gridCorner, cornerColumn_of_even G b hk, Matrix.cons_val_zero, min_self, max_self,
    Icc_self, mem_singleton_iff] at h0
  exact ⟨h0, h2.1⟩

/-- The cells of an edge below a row contain points below the row alone. -/
theorem mem_cornerCell_odd {z : ℝ} (hk : Odd k) {p : E3}
    (hp : p ∈ cornerCell G b z (2 * k + 1)) : p 1 = cornerRow G b k ∧ p 2 ≤ -z := by
  have h : (2 * k + 1) / 2 = k := by omega
  have h1 : ¬Even (2 * k + 1) := by simp
  simp only [cornerCell, h, if_neg h1, if_neg (Int.not_even_iff_odd.2 hk)] at hp
  have h0 := hp 1
  have h2 := hp 2
  simp only [gridCorner, cornerRow_add_one_of_odd G b hk, Matrix.cons_val_one, Matrix.cons_val_zero,
    min_self, max_self, Icc_self, mem_singleton_iff] at h0
  exact ⟨h0, h2.2⟩

/-- The cells about a marking. -/
theorem mem_cornerCell_two_mul {z : ℝ} {p : E3} (hp : p ∈ cornerCell G b z (2 * k)) :
    |p 0 - cornerColumn G b k| ≤ 1 / 4 ∧ |p 1 - cornerRow G b k| ≤ 1 / 4 := by
  have h : (2 * k) / 2 = k := by omega
  have h1 : Even (2 * k) := even_two_mul k
  simp only [cornerCell, h, if_pos h1] at hp
  have h0 := hp 0
  have h1 := hp 1
  simp only [gridCorner, Matrix.cons_val_one, Matrix.cons_val_zero, mem_Icc] at h0 h1
  constructor <;> rw [abs_le] <;> constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]

/-- Columns, or rows, nearer than one are equal. -/
theorem eq_of_abs_sub_lt_one {i j : Fin n} (h : |(i : ℝ) - j| < 1) : i = j := by
  have : |((i : ℕ) : ℤ) - (j : ℕ)| < 1 := by exact_mod_cast h
  rw [Int.abs_lt_one_iff] at this
  exact Fin.ext (by omega)

/-- Equal columns of two components. -/
theorem exists_of_cornerColumn_eq {b' : Fin n} {l : ℤ}
    (h : cornerColumn G b k = cornerColumn G b' l) :
    (G.componentPerm ^ (k / 2 - l / 2)) b = b' := by
  rw [sub_eq_neg_add, zpow_add, Equiv.Perm.mul_apply]
  rw [cornerColumn, cornerColumn] at h
  rw [h, ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel]
  rfl

/-- **Cells that meet** belong to one component, and their edges are the same or neighbours. -/
theorem exists_of_mem_cornerCell {z : ℝ} (hz : 0 < z) {b b' : Fin n} {j l : ℤ} {p : E3}
    (hp : p ∈ cornerCell G b z j) (hq : p ∈ cornerCell G b' z l) :
    ∃ m : ℤ, (G.componentPerm ^ m) b = b' ∧ |j - l - 4 * m| ≤ 1 := by
  -- a marking and an edge along a column or a row
  have key : ∀ {b b' : Fin n} {k l : ℤ}, p ∈ cornerCell G b z (2 * k) →
      p ∈ cornerCell G b' z (2 * l + 1) →
      ∃ m : ℤ, (G.componentPerm ^ m) b = b' ∧ |2 * k - (2 * l + 1) - 4 * m| ≤ 1 := by
    intro b b' k l hp hq
    obtain ⟨h0, h1⟩ := mem_cornerCell_two_mul G b hp
    rcases Int.even_or_odd l with hl | hl
    · obtain ⟨h2, -⟩ := mem_cornerCell_even G b' hl hq
      refine ⟨_, exists_of_cornerColumn_eq G b (k := k) (l := l)
        (eq_of_abs_sub_lt_one ?_), ?_⟩
      · rw [← h2, abs_sub_comm]
        linarith
      · obtain ⟨l, rfl⟩ := hl
        rw [abs_le]
        omega
    · obtain ⟨h2, -⟩ := mem_cornerCell_odd G b' hl hq
      refine ⟨_, exists_of_cornerColumn_eq G b (k := k + 1) (l := l + 1)
        (G.X.injective (eq_of_abs_sub_lt_one ?_)), ?_⟩
      · change |(cornerRow G b k : ℝ) - cornerRow G b' l| < 1
        rw [← h2, abs_sub_comm]
        linarith
      · obtain ⟨l, rfl⟩ := hl
        rw [abs_le]
        omega
  rcases Int.even_or_odd' j with ⟨k, rfl | rfl⟩ <;> rcases Int.even_or_odd' l with ⟨l, rfl | rfl⟩
  · obtain ⟨h0, h1⟩ := mem_cornerCell_two_mul G b hp
    obtain ⟨h2, h3⟩ := mem_cornerCell_two_mul G b' hq
    have e1 := exists_of_cornerColumn_eq G b (k := k) (l := l) (eq_of_abs_sub_lt_one (by
      rw [abs_lt]; rw [abs_le] at h0 h2; constructor <;> linarith [h0.1, h0.2, h2.1, h2.2]))
    have e2 := exists_of_cornerColumn_eq G b (k := k + 1) (l := l + 1)
      (G.X.injective (eq_of_abs_sub_lt_one (by
        change |(cornerRow G b k : ℝ) - cornerRow G b' l| < 1
        rw [abs_lt]; rw [abs_le] at h1 h3; constructor <;> linarith [h1.1, h1.2, h3.1, h3.2])))
    refine ⟨_, e1, ?_⟩
    have hm : (k + 1) / 2 - (l + 1) / 2 = k / 2 - l / 2 := by
      by_contra hne
      have h : ∀ m : ℤ, (G.componentPerm ^ m) b = b' → (G.componentPerm ^ (m + 1)) b ≠ b' :=
        fun m h h' => by
          rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply, h] at h'
          exact G.componentPerm_ne _ h'
      rcases (show (k + 1) / 2 - (l + 1) / 2 = k / 2 - l / 2 + 1 ∨
        k / 2 - l / 2 = (k + 1) / 2 - (l + 1) / 2 + 1 by omega) with h' | h'
      · exact h _ e1 (h' ▸ e2)
      · exact h _ e2 (h' ▸ e1)
    rw [abs_le]
    omega
  · exact key hp hq
  · obtain ⟨m, hm, h⟩ := key hq hp
    refine ⟨-m, ?_, ?_⟩
    · rw [← hm, ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel]
      rfl
    · rw [abs_le] at h ⊢
      omega
  · rcases Int.even_or_odd k with hk | hk <;> rcases Int.even_or_odd l with hl | hl
    · obtain ⟨h0, -⟩ := mem_cornerCell_even G b hk hp
      obtain ⟨h1, -⟩ := mem_cornerCell_even G b' hl hq
      refine ⟨_, exists_of_cornerColumn_eq G b (k := k) (l := l)
        (eq_of_abs_sub_lt_one (by rw [← h0, ← h1]; simp)), ?_⟩
      obtain ⟨k, rfl⟩ := hk
      obtain ⟨l, rfl⟩ := hl
      rw [abs_le]
      omega
    · linarith [(mem_cornerCell_even G b hk hp).2, (mem_cornerCell_odd G b' hl hq).2]
    · linarith [(mem_cornerCell_odd G b hk hp).2, (mem_cornerCell_even G b' hl hq).2]
    · obtain ⟨h0, -⟩ := mem_cornerCell_odd G b hk hp
      obtain ⟨h1, -⟩ := mem_cornerCell_odd G b' hl hq
      refine ⟨_, exists_of_cornerColumn_eq G b (k := k + 1) (l := l + 1)
        (G.X.injective (eq_of_abs_sub_lt_one (by
          change |(cornerRow G b k : ℝ) - cornerRow G b' l| < 1
          rw [← h0, ← h1]; simp))), ?_⟩
      obtain ⟨k, rfl⟩ := hk
      obtain ⟨l, rfl⟩ := hl
      rw [abs_le]
      omega


/-- The cells are compact and convex. -/
theorem isCompact_convex_cornerCell (z : ℝ) (j : ℤ) :
    IsCompact (cornerCell G b z j) ∧ Convex ℝ (cornerCell G b z j) := by
  rw [cornerCell]
  split_ifs <;> exact isCompact_convex_coordinateBox _ _

/-- The cell of an edge contains its two ends. -/
theorem cornerVertex_mem_cornerCell {z : ℝ} (hz : z ≤ 1) (j : ℤ) :
    cornerVertex G b j ∈ cornerCell G b z j ∧ cornerVertex G b (j + 1) ∈ cornerCell G b z j := by
  rcases Int.even_or_odd' j with ⟨k, rfl | rfl⟩
  · have h : (2 * k) / 2 = k := by omega
    have h1 : (2 * k + 1) / 2 = k := by omega
    simp only [cornerCell, h, if_pos (even_two_mul k), cornerVertex, h1]
    rcases Int.even_or_odd k with hk | hk
    · obtain ⟨e1, e2⟩ := cornerSide_of_even hk
      rw [e1, e2]
      constructor <;> intro i <;> fin_cases i <;> norm_num [upward, gridCorner]
    · obtain ⟨e1, e2⟩ := cornerSide_of_odd hk
      rw [e1, e2]
      constructor <;> intro i <;> fin_cases i <;> norm_num [upward, gridCorner]
  · have h : (2 * k + 1) / 2 = k := by omega
    have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have h2 : ¬Even (2 * k + 1) := by simp
    have h3 : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
    simp only [cornerCell, h, if_neg h2, cornerVertex, h1]
    rcases Int.even_or_odd k with hk | hk
    · rw [if_pos hk, (cornerSide_of_even hk).2, h3, (cornerSide_of_odd hk.add_one).1]
      constructor <;> intro i <;> fin_cases i <;> simp [upward, gridCorner, hz]
    · rw [if_neg (Int.not_even_iff_odd.2 hk), (cornerSide_of_odd hk).2, h3,
        (cornerSide_of_even hk.add_one).1]
      constructor <;> intro i <;> fin_cases i <;> simp [upward, gridCorner, hz]


/-- The edges of the polygon. -/
theorem cornerVertex_sub (k : ℤ) :
    cornerVertex G b (2 * k + 1) - cornerVertex G b (2 * k) =
        ((if Even k then 2 else -2 : ℝ)) • upward ∧
      cornerVertex G b (2 * k + 2) - cornerVertex G b (2 * k + 1) =
        gridCorner G b (k + 1) - gridCorner G b k := by
  have h : (2 * k) / 2 = k := by omega
  have h1 : (2 * k + 1) / 2 = k := by omega
  have h2 : (2 * k + 2) / 2 = k + 1 := by omega
  have h3 : 2 * k + 2 = 2 * (k + 1) := by ring
  rw [cornerVertex, cornerVertex, cornerVertex, h, h1, h2, h3]
  rcases Int.even_or_odd k with hk | hk
  · rw [if_pos hk, (cornerSide_of_even hk).1, (cornerSide_of_even hk).2,
      (cornerSide_of_odd hk.add_one).1]
    push_cast
    constructor <;> module
  · rw [if_neg (Int.not_even_iff_odd.2 hk), (cornerSide_of_odd hk).1, (cornerSide_of_odd hk).2,
      (cornerSide_of_even hk.add_one).1]
    push_cast
    constructor <;> module

/-- The vertical is orthogonal to the plane. -/
theorem inner_upward : ⟪upward, upward⟫_ℝ = 1 ∧
    ∀ k l, ⟪gridCorner G b k - gridCorner G b l, upward⟫_ℝ = 0 ∧
      ⟪upward, gridCorner G b k - gridCorner G b l⟫_ℝ = 0 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three]
  simp [upward, gridCorner]

open Knot.PolygonChain

/-- The vertices of the polygon in integers, in units of `1 / M`. -/
def cornerPoint (M : ℕ) (j : ℤ) : Point :=
  (M * (cornerColumn G b (j / 2) : ℕ), M * (cornerRow G b (j / 2) : ℕ), M * cornerSide j)

/-- The polygon of a component with `N` columns in integers. -/
def gridPolygon (M : ℕ) (N : ℕ) : List Point :=
  (List.range (4 * N)).map fun j : ℕ => cornerPoint G b M j

/-- The integer vertices in their unit. -/
theorem point_cornerPoint {M : ℕ} (hM : 0 < M) (j : ℤ) :
    point (M : ℝ)⁻¹ (cornerPoint G b M j) = cornerVertex G b j := by
  have h : (M : ℝ) ≠ 0 := by positivity
  ext i
  fin_cases i <;> simp [point, cornerPoint, cornerVertex, gridCorner, upward, h]

/-- The polygon seen from another column. -/
theorem cornerPoint_of_eq {b' : Fin n} {m : ℤ} (h : (G.componentPerm ^ m) b = b') (M : ℕ) (j : ℤ) :
    cornerPoint G b' M j = cornerPoint G b M (j + 4 * m) := by
  have e : ∀ k, cornerColumn G b' k = cornerColumn G b (k + 2 * m) := fun k => by
    rw [cornerColumn, cornerColumn, Int.add_mul_ediv_left _ _ two_ne_zero, zpow_add,
      Equiv.Perm.mul_apply, h]
  have h1 : (j + 4 * m) / 2 = j / 2 + 2 * m := by omega
  have h2 : (j + 4 * m) % 4 = j % 4 := by omega
  simp only [cornerPoint, cornerRow, e, h1, cornerSide, h2, add_right_comm (j / 2)]

/-- The polygon has all vertices of the component. -/
theorem cornerPoint_mem_gridPolygon {N : ℕ} (hN : 0 < N) (h : (G.componentPerm ^ (N : ℤ)) b = b)
    (M : ℕ) (j : ℤ) : cornerPoint G b M j ∈ gridPolygon G b M N := by
  have e : ∀ z : ℤ, cornerPoint G b M (j + z * (4 * N)) = cornerPoint G b M j := fun z => by
    have hp : Function.Periodic (cornerPoint G b M) (4 * N) := fun j =>
      (cornerPoint_of_eq G b h M j).symm
    exact hp.int_mul z j
  have h1 := e (-(j / (4 * N)))
  have h2 : j + -(j / (4 * N)) * (4 * N) = ((j % (4 * N)).toNat : ℤ) := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.emod_def]
    ring
  rw [← h1, h2]
  refine List.mem_map.2 ⟨_, List.mem_range.2 ?_, rfl⟩
  have := Int.emod_lt_of_pos j (show (0 : ℤ) < 4 * N by omega)
  omega


end FurtherProofs.HaydenSundberg

end
