/-
The torsion of a local system on a finite simplicial complex: values and properties.
-/
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Canon.Lemmas.Torsion.EulerCount
import Canon.Lemmas.Torsion.Laplacian
import Canon.Gauge.ReidemeisterTorsion

/-!
# The torsion of a local system on a finite simplicial complex

Lemmas on the matrices `Gauge.IsReidemeisterTorsion.coboundary`,
`Gauge.IsReidemeisterTorsion.laplacian` and on the number `Gauge.IsReidemeisterTorsion.value`
in the acyclic case, where the matrices of cocycles have no columns: the triangulated circle
and the polygons with a local system of rank one or of any rank, the independence of the frames,
and the comparison with the torsion `Torsion.acyclicTorsion` of the dual chain complex.
-/

namespace Gauge

open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator

namespace IsReidemeisterTorsion

variable {N r : ℕ} {R S : Type*} [CommRing R] [CommRing S]

/-- With no cohomology, where the matrices of cocycles have no columns, the torsion of a local
system is the product of the powers `(det Δ_q) ^ ((-1) ^ (q + 1) * q / 2)` of the determinants
of the Laplacians. -/
theorem value_zero (F : Finset (Finset (Fin N)))
    (g : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) ℝ)
    (Z : ∀ q, Matrix (Face F q × Fin r) (Fin ((0 : ℕ → ℕ) q)) ℝ) :
    value F g Z = ∏ q ∈ Finset.range N, (laplacian F g q).det ^ ((exponent q : ℝ) / 2) := by
  unfold value
  refine Finset.prod_congr rfl fun q _ => ?_
  have h1 : Z q * (Z q)ᵀ = 0 := by
    ext a b
    simp [Matrix.mul_apply]
  have h2 : ((Z q)ᵀ * Z q).det = 1 :=
    @Matrix.det_isEmpty _ _ _ _ _ (show IsEmpty (Fin 0) from inferInstance) _
  rw [h1, h2, add_zero, Real.one_rpow, mul_one]

/-- The faces of the boundary of a triangle, a triangulated circle: three vertices and three
edges. -/
def circleFaces : Finset (Finset (Fin 3)) :=
  {{0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}}

/-- The transition matrices of the local system of rank one on the triangulated circle with
holonomy `c`: every restriction is the identity, except that from the vertex `0` to the edge
`{0, 2}`, which is multiplication by `c`. -/
def twist {R : Type*} [CommRing R] (c : R) :
    Finset (Fin 3) → Finset (Fin 3) → Matrix (Fin 1) (Fin 1) R :=
  fun s s' => if s = {0} ∧ s' = {0, 2} then Matrix.of (fun _ _ => c) else 1

/-- The triangulated circle has three vertices. -/
theorem card_face_circleFaces_zero : Fintype.card (Face circleFaces 0) = 3 := by
  decide

/-- The triangulated circle has three edges. -/
theorem card_face_circleFaces_one : Fintype.card (Face circleFaces 1) = 3 := by
  decide

/-- The triangulated circle has no triangle. -/
theorem card_face_circleFaces_two : Fintype.card (Face circleFaces 2) = 0 := by
  decide

/-- The coboundary of a cochain `c` at the edge `{0, 1}` is `c 1 - c 0` or its opposite: the
coefficients of the two end points are opposite, and each of them is `1` or `-1`.  Which end
point has the coefficient `1` is the orientation of the edge, on which neither the Laplacians nor
the torsion depend. -/
theorem coboundary_circleFaces_ends :
    coboundary circleFaces (twist (5 : ℤ)) 1 0 (⟨{0, 1}, by decide⟩, 0) (⟨{0}, by decide⟩, 0) +
        coboundary circleFaces (twist (5 : ℤ)) 1 0 (⟨{0, 1}, by decide⟩, 0) (⟨{1}, by decide⟩, 0) =
      0 ∧
    coboundary circleFaces (twist (5 : ℤ)) 1 0 (⟨{0, 1}, by decide⟩, 0) (⟨{1}, by decide⟩, 0) ^ 2 =
      1 := by
  decide

/-- The Laplacian in degree zero of the circle with holonomy `5` has determinant
`(5 - 1) ^ 2`. -/
theorem det_laplacian_circleFaces_zero :
    (laplacian circleFaces (twist (5 : ℤ)) 0).det = 16 := by
  decide

/-- The Laplacian in degree one of the circle with holonomy `5` has determinant
`(5 - 1) ^ 2`. -/
theorem det_laplacian_circleFaces_one :
    (laplacian circleFaces (twist (5 : ℤ)) 1).det = 16 := by
  decide

/-- The exponents of `det Δ_q` in the torsion are `0`, `1 / 2`, `-1`, `3 / 2` in the degrees
`0`, `1`, `2`, `3`. -/
theorem exponent_values :
    exponent 0 = 0 ∧ exponent 1 = 1 ∧ exponent 2 = -2 ∧ exponent 3 = 3 := by
  decide

/-- The coboundary is compatible with a change of the ring of coefficients. -/
theorem coboundary_map (f : R →+* S) (F : Finset (Finset (Fin N)))
    (g : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) R) (p q : ℕ) :
    coboundary F (fun s s' => (g s s').map f) p q = (coboundary F g p q).map f := by
  ext a b
  simp only [coboundary, Matrix.map_apply, map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> simp

/-- The Laplacian is compatible with a change of the ring of coefficients. -/
theorem laplacian_map (f : R →+* S) (F : Finset (Finset (Fin N)))
    (g : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) R) (q : ℕ) :
    laplacian F (fun s s' => (g s s').map f) q = (laplacian F g q).map f := by
  ext a b
  simp only [laplacian, coboundary_map, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply,
    Matrix.transpose_apply, map_add, map_sum, map_mul]

/-- The determinant of the Laplacian is compatible with a change of the ring of coefficients. -/
theorem det_laplacian_map (f : R →+* S) (F : Finset (Finset (Fin N)))
    (g : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) R) (q : ℕ) :
    (laplacian F (fun s s' => (g s s').map f) q).det = f (laplacian F g q).det := by
  rw [laplacian_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]

/-- The twisted transition matrices with an integer holonomy, read over the real numbers. -/
theorem twist_intCast (c : ℤ) :
    twist (c : ℝ) = fun s s' => (twist c s s').map (Int.castRingHom ℝ) := by
  funext s s'
  unfold twist
  split_ifs
  · ext i j; simp
  · ext i j; simp [Matrix.one_apply]

/-- The torsion of the circle with a local system of rank one and holonomy `5` is `4`. -/
theorem value_circleFaces_five : value (k := 0) circleFaces (twist (5 : ℝ)) 0 = 4 := by
  have h0 := det_laplacian_circleFaces_zero
  have h1 := det_laplacian_circleFaces_one
  have h2 : (laplacian circleFaces (twist (5 : ℤ)) 2).det = 1 := by decide
  obtain ⟨e0, e1, e2, -⟩ := exponent_values
  have hc : twist (5 : ℝ) = fun s s' => (twist (5 : ℤ) s s').map (Int.castRingHom ℝ) := by
    have := twist_intCast 5
    simpa using this
  rw [value_zero, hc]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, det_laplacian_map, h0, h1, h2, e0,
    e1, e2]
  norm_num

/-- The faces of a complex of dimension two that collapses onto a circle: the boundary of the
triangle `{0, 1, 2}` together with the full triangle `{0, 1, 3}`, glued on along the edge
`{0, 1}`. -/
def kiteFaces : Finset (Finset (Fin 4)) :=
  {{0}, {1}, {2}, {3}, {0, 1}, {1, 2}, {0, 2}, {0, 3}, {1, 3}, {0, 1, 3}}

/-- The transition matrices of the local system of rank one on the complex `kiteFaces` with
holonomy `c` around the circle: every restriction is the identity, except that from the vertex
`0` to the edge `{0, 2}`, which is multiplication by `c`. -/
def twistKite {R : Type*} [CommRing R] (c : R) :
    Finset (Fin 4) → Finset (Fin 4) → Matrix (Fin 1) (Fin 1) R :=
  fun s s' => if s = {0} ∧ s' = {0, 2} then Matrix.of (fun _ _ => c) else 1

set_option maxRecDepth 8192 in
/-- A value in dimension two, where the degree `2` enters with the exponent `-1`: gluing a
triangle on a circle along an edge does not change the torsion.  For the holonomy `5` the
Laplacians have the determinants `48`, `144` and `3`, and the torsion is `√144 / 3 = 4`, the
value for the circle. -/
theorem value_kiteFaces_five : value (k := 0) kiteFaces (twistKite (5 : ℝ)) 0 = 4 := by
  -- Reading the Laplacians as matrices of integers first keeps the expansion of the determinants
  -- away from the subtypes of the vertices and of the edges.
  have h0 : (laplacian kiteFaces (twistKite (5 : ℤ)) 0).det = 48 := by
    have hb : Function.Bijective fun i : Fin 4 => ((![⟨{0}, by decide⟩, ⟨{1}, by decide⟩,
        ⟨{2}, by decide⟩, ⟨{3}, by decide⟩] : Fin 4 → Face kiteFaces 0) i, (0 : Fin 1)) := by
      decide
    rw [← Matrix.det_submatrix_equiv_self (Equiv.ofBijective _ hb),
      show (laplacian kiteFaces (twistKite (5 : ℤ)) 0).submatrix (Equiv.ofBijective _ hb)
        (Equiv.ofBijective _ hb) = !![27, -1, -5, -1; -1, 3, -1, -1; -5, -1, 2, 0;
          -1, -1, 0, 2] by
        ext i j
        simp only [Matrix.submatrix_apply, Equiv.ofBijective_apply]
        fin_cases i <;> fin_cases j <;> decide]
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  have h1 : (laplacian kiteFaces (twistKite (5 : ℤ)) 1).det = 144 := by
    have hb : Function.Bijective fun i : Fin 5 => ((![⟨{0, 1}, by decide⟩, ⟨{1, 2}, by decide⟩,
        ⟨{0, 2}, by decide⟩, ⟨{0, 3}, by decide⟩, ⟨{1, 3}, by decide⟩] :
          Fin 5 → Face kiteFaces 1) i, (0 : Fin 1)) := by decide
    rw [← Matrix.det_submatrix_equiv_self (Equiv.ofBijective _ hb),
      show (laplacian kiteFaces (twistKite (5 : ℤ)) 1).submatrix (Equiv.ofBijective _ hb)
        (Equiv.ofBijective _ hb) = !![3, -1, 5, 0, 0; -1, 2, 1, 0, 1; 5, 1, 26, 5, 0;
          0, 0, 5, 3, 0; 0, 1, 0, 0, 3] by
        ext i j
        simp only [Matrix.submatrix_apply, Equiv.ofBijective_apply]
        fin_cases i <;> fin_cases j <;> decide]
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  have h2 : (laplacian kiteFaces (twistKite (5 : ℤ)) 2).det = 3 := by decide
  have h3 : (laplacian kiteFaces (twistKite (5 : ℤ)) 3).det = 1 := by decide
  obtain ⟨e0, e1, e2, e3⟩ := exponent_values
  have hc : twistKite (5 : ℝ) =
      fun s s' => (twistKite (5 : ℤ) s s').map (Int.castRingHom ℝ) := by
    funext s s'
    unfold twistKite
    split_ifs
    · ext i j; simp
    · ext i j; simp [Matrix.one_apply]
  rw [value_zero, hc]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, det_laplacian_map, h0, h1, h2, h3,
    e0, e1, e2, e3]
  norm_num

/-- The determinant of the matrix of the coboundary of a polygon: `-1` on the diagonal and `1`
above it, except in the last row, which has `1` on the diagonal and `-c` in the first column. -/
theorem det_cyclic (k : ℕ) (hk : k ≠ 0) (c : R) :
    (Matrix.of fun i j : Fin (k + 1) =>
      (if j = i + 1 then (if i = Fin.last k then -c else 1) else 0) +
        (if j = i then (if i = Fin.last k then 1 else -1) else 0)).det = (-1) ^ k * (1 - c) := by
  set P : Matrix (Fin (k + 1)) (Fin (k + 1)) R := Matrix.of fun i j : Fin (k + 1) =>
      (if j = i + 1 then (if i = Fin.last k then -c else 1) else 0) +
        (if j = i then (if i = Fin.last k then 1 else -1) else 0) with hP
  set L : Matrix (Fin (k + 1)) (Fin (k + 1)) R := Matrix.of fun i j =>
    if i = Fin.last k then (if j = Fin.last k then 1 - c else -c)
    else (if j = i then -1 else 0) with hL
  have h0 : (0 : Fin (k + 1)) ≠ Fin.last k := by
    intro h
    exact hk (by simpa using (congrArg Fin.val h).symm)
  have h : L.det = P.det := by
    refine Matrix.det_eq_of_forall_col_eq_smul_add_pred (fun _ => 1) (fun i => ?_) fun i j => ?_
    · by_cases hi : i = Fin.last k
      · subst hi
        simp [hL, hP, h0]
      · have h1 : (0 : Fin (k + 1)) ≠ i + 1 := by
          intro h
          have := congrArg Fin.val h
          rw [Fin.val_add_one, if_neg hi] at this
          simp at this
        simp [hL, hP, hi, h1]
    · by_cases hi : i = Fin.last k
      · subst hi
        have h1 : j.castSucc ≠ Fin.last k := (Fin.castSucc_lt_last j).ne
        by_cases h3 : j.succ = Fin.last k
        · simp [hL, hP, h1, h3, h0.symm]
          ring
        · simp [hL, hP, h1, h3]
      · have h1 : (j.succ = i + 1) ↔ (j.castSucc = i) := by
          rw [Fin.ext_iff, Fin.ext_iff, Fin.val_add_one, if_neg hi]
          simp
        by_cases h2 : j.castSucc = i
        · have h3 : j.succ ≠ i := by
            rw [← h2]
            exact (Fin.castSucc_lt_succ).ne'
          simp [hL, hP, hi, h1, h2, h3]
        · have h4 : ¬j.succ = i + 1 := h1.not.2 h2
          simp [hL, hP, hi, h2, h4]
  rw [← h, Matrix.det_of_isLowerTriangular L ?_, Fin.prod_univ_castSucc]
  · have h1 : ∀ i : Fin k, i.castSucc ≠ Fin.last k := fun i => (Fin.castSucc_lt_last i).ne
    simp [hL, h1]
  · intro i j hij
    have hij' : i < j := hij
    by_cases hi : i = Fin.last k
    · subst hi
      exact absurd (Fin.le_last j) (not_le.2 hij')
    · simp [hL, hi, hij'.ne']

/-- The faces of the boundary of a polygon with `m + 3` vertices, a triangulated circle: the
vertices `{i}` and the edges `{i, i + 1}`, the last vertex being joined to the vertex `0`. -/
def polygonFaces (m : ℕ) : Finset (Finset (Fin (m + 3))) :=
  Finset.univ.image (fun i => {i}) ∪ Finset.univ.image (fun i => {i, i + 1})

/-- The transition matrices of the local system of rank one on the boundary of the polygon with
holonomy `c`: every restriction is the identity, except that from the vertex `0` to the edge
that joins it to the last vertex, which is multiplication by `c`. -/
def twistPolygon (m : ℕ) {R : Type*} [CommRing R] (c : R) :
    Finset (Fin (m + 3)) → Finset (Fin (m + 3)) → Matrix (Fin 1) (Fin 1) R :=
  fun s s' => if s = {0} ∧ s' = {0, Fin.last (m + 2)} then Matrix.of (fun _ _ => c) else 1

/-- The polygon with three vertices is the boundary of the triangle. -/
theorem polygonFaces_zero : polygonFaces 0 = circleFaces := by
  decide

/-- On the polygon with three vertices the twisted transition matrices are those of the boundary
of the triangle. -/
theorem twistPolygon_zero (c : R) : twistPolygon 0 c = twist c := rfl

/-- Consecutive vertices of the polygon are distinct. -/
theorem ne_add_one_polygon (m : ℕ) (i : Fin (m + 3)) : i ≠ i + 1 := by
  intro h
  have := congrArg Fin.val h
  rw [Fin.val_add_one] at this
  split_ifs at this with hi
  · rw [hi] at this
    simp at this
  · omega

/-- A polygon has at least three vertices: two steps do not lead back. -/
theorem add_one_add_one_ne_polygon (m : ℕ) (i : Fin (m + 3)) : i + 1 + 1 ≠ i := by
  have h01 : (0 : Fin (m + 3)) + 1 ≠ Fin.last (m + 2) := by
    intro h
    have := congrArg Fin.val h
    simp at this
  intro h
  by_cases h1 : i = Fin.last (m + 2)
  · subst h1
    rw [Fin.last_add_one] at h
    exact h01 h
  · by_cases h2 : i + 1 = Fin.last (m + 2)
    · rw [h2, Fin.last_add_one] at h
      subst h
      exact h01 h2
    · have := congrArg Fin.val h
      rw [Fin.val_add_one, if_neg h2, Fin.val_add_one, if_neg h1] at this
      omega

/-- The vertex `i` of the polygon, as an index of the cochains of degree zero. -/
def polygonVertex (m : ℕ) (i : Fin (m + 3)) : Face (polygonFaces m) 0 × Fin 1 :=
  (⟨{i}, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
    Finset.card_singleton i⟩, 0)

/-- The edge `{i, i + 1}` of the polygon, as an index of the cochains of degree one. -/
def polygonEdge (m : ℕ) (i : Fin (m + 3)) : Face (polygonFaces m) 1 × Fin 1 :=
  (⟨{i, i + 1}, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
    Finset.card_pair (ne_add_one_polygon m i)⟩, 0)

/-- The polygon has no other vertices. -/
theorem polygonVertex_bijective (m : ℕ) : Function.Bijective (polygonVertex m) := by
  constructor
  · intro i j h
    have h1 := congrArg (fun a : Face (polygonFaces m) 0 × Fin 1 => a.1.1) h
    exact Finset.singleton_injective h1
  · rintro ⟨⟨s, hs, hcard⟩, x⟩
    rcases Finset.mem_union.1 hs with h | h
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
      exact ⟨i, Prod.ext rfl (Subsingleton.elim _ _)⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
      rw [Finset.card_pair (ne_add_one_polygon m i)] at hcard
      omega

/-- The polygon has no other edges. -/
theorem polygonEdge_bijective (m : ℕ) : Function.Bijective (polygonEdge m) := by
  constructor
  · intro i j h
    have h1 : ({i, i + 1} : Finset (Fin (m + 3))) = {j, j + 1} :=
      congrArg (fun a : Face (polygonFaces m) 1 × Fin 1 => a.1.1) h
    have hi : i ∈ ({j, j + 1} : Finset (Fin (m + 3))) := h1 ▸ Finset.mem_insert_self _ _
    have hj : j ∈ ({i, i + 1} : Finset (Fin (m + 3))) := h1 ▸ Finset.mem_insert_self _ _
    rcases Finset.mem_insert.1 hi with hi | hi
    · exact hi
    · rcases Finset.mem_insert.1 hj with hj | hj
      · exact hj.symm
      · rw [Finset.mem_singleton] at hi hj
        exfalso
        have h2 : i + 1 + 1 = i := by rw [← hj]; exact hi.symm
        exact add_one_add_one_ne_polygon m i h2
  · rintro ⟨⟨s, hs, hcard⟩, x⟩
    rcases Finset.mem_union.1 hs with h | h
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
      rw [Finset.card_singleton] at hcard
      omega
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
      exact ⟨i, Prod.ext rfl (Subsingleton.elim _ _)⟩

/-- The polygon has no faces of dimension two or more. -/
theorem isEmpty_face_polygonFaces (m : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    IsEmpty (Face (polygonFaces m) q) := by
  refine ⟨fun ⟨s, hs, hcard⟩ => ?_⟩
  rcases Finset.mem_union.1 hs with h | h
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
    rw [Finset.card_singleton] at hcard
    omega
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
    rw [Finset.card_pair (ne_add_one_polygon m i)] at hcard
    omega

/-- The coboundary of the polygon from the vertices to the edges: at the edge `{i, i + 1}` it is
the value at `i + 1` minus the value at `i`, except at the edge that joins the last vertex to the
vertex `0`, where it is the value at the last vertex minus `c` times the value at `0`. -/
theorem coboundary_polygonFaces (m : ℕ) (c : R) (i j : Fin (m + 3)) :
    coboundary (polygonFaces m) (twistPolygon m c) 1 0 (polygonEdge m i) (polygonVertex m j) =
      (if j = i + 1 then (if i = Fin.last (m + 2) then -c else 1) else 0) +
        (if j = i then (if i = Fin.last (m + 2) then 1 else -1) else 0) := by
  have hne := ne_add_one_polygon m i
  have h1 : ({i, i + 1} : Finset (Fin (m + 3))).erase i = {i + 1} := by
    rw [Finset.erase_insert (by simp [hne])]
  have h2 : ({i, i + 1} : Finset (Fin (m + 3))).erase (i + 1) = {i} := by
    rw [Finset.pair_comm, Finset.erase_insert (by simp [hne.symm])]
  have h0 : (0 : Fin (m + 3)) ≠ Fin.last (m + 2) := by
    intro h
    have := congrArg Fin.val h
    simp at this
  unfold coboundary
  change ∑ v ∈ ({i, i + 1} : Finset (Fin (m + 3))),
    (if ({j} : Finset (Fin (m + 3))) = ({i, i + 1} : Finset (Fin (m + 3))).erase v then
      (-1) ^ (({i, i + 1} : Finset (Fin (m + 3))).filter (· < v)).card *
        twistPolygon m c {j} {i, i + 1} 0 0 else 0) = _
  rw [Finset.sum_pair hne, h1, h2]
  simp only [Finset.singleton_inj]
  by_cases hi : i = Fin.last (m + 2)
  · subst hi
    rw [Fin.last_add_one]
    have h3 : (({Fin.last (m + 2), 0} : Finset (Fin (m + 3))).filter
        (· < Fin.last (m + 2))).card = 1 := by
      rw [Finset.filter_insert, Finset.filter_singleton,
        if_neg (lt_irrefl _), if_pos (lt_of_le_of_ne (Fin.le_last _) h0)]
      rfl
    have h4 : (({Fin.last (m + 2), 0} : Finset (Fin (m + 3))).filter (· < 0)).card = 0 := by
      rw [Finset.filter_insert, Finset.filter_singleton,
        if_neg (Fin.not_lt_zero _), if_neg (lt_irrefl _)]
      rfl
    have hgA : twistPolygon m c {0} {Fin.last (m + 2), 0} 0 0 = c := by
      rw [Finset.pair_comm]
      simp [twistPolygon]
    have hgB : twistPolygon m c {Fin.last (m + 2)} {Fin.last (m + 2), 0} 0 0 = 1 := by
      simp [twistPolygon, h0.symm]
    rw [h3, h4, if_pos rfl, if_pos rfl]
    by_cases hj0 : j = 0
    · subst hj0
      rw [if_pos rfl, if_pos rfl, if_neg h0, if_neg h0, hgA]
      ring
    · by_cases hj1 : j = Fin.last (m + 2)
      · subst hj1
        rw [if_neg hj0, if_neg hj0, if_pos rfl, if_pos rfl, hgB]
        ring
      · rw [if_neg hj0, if_neg hj0, if_neg hj1, if_neg hj1]
  · have hlt : i < i + 1 := Fin.lt_add_one_iff.2 (lt_of_le_of_ne (Fin.le_last _) hi)
    have h3 : (({i, i + 1} : Finset (Fin (m + 3))).filter (· < i)).card = 0 := by
      rw [Finset.filter_insert, Finset.filter_singleton,
        if_neg (lt_irrefl _), if_neg (not_lt.2 hlt.le)]
      rfl
    have h4 : (({i, i + 1} : Finset (Fin (m + 3))).filter (· < i + 1)).card = 1 := by
      rw [Finset.filter_insert, Finset.filter_singleton,
        if_pos hlt, if_neg (lt_irrefl _)]
      rfl
    have hgA : twistPolygon m c {i + 1} {i, i + 1} 0 0 = 1 := by
      have : i + 1 ≠ 0 := fun h => (Fin.not_lt_zero i) (h ▸ hlt)
      simp [twistPolygon, this]
    have hgB : twistPolygon m c {i} {i, i + 1} 0 0 = 1 := by
      have : ¬(({i} : Finset (Fin (m + 3))) = {0} ∧
          ({i, i + 1} : Finset (Fin (m + 3))) = {0, Fin.last (m + 2)}) := by
        rintro ⟨h5, h6⟩
        rw [Finset.singleton_inj] at h5
        subst h5
        have h7 : (0 : Fin (m + 3)) + 1 ∈ ({0, Fin.last (m + 2)} : Finset (Fin (m + 3))) := by
          rw [← h6]
          simp
        rcases Finset.mem_insert.1 h7 with h8 | h8
        · exact hne h8.symm
        · rw [Finset.mem_singleton] at h8
          have := congrArg Fin.val h8
          simp at this
      simp only [twistPolygon, if_neg this, Matrix.one_apply_eq]
    rw [h3, h4, if_neg hi, if_neg hi]
    by_cases hj0 : j = i + 1
    · subst hj0
      rw [if_pos rfl, if_pos rfl, if_neg hne.symm, if_neg hne.symm, hgA]
      ring
    · by_cases hj1 : j = i
      · subst hj1
        rw [if_neg hj0, if_neg hj0, if_pos rfl, if_pos rfl, hgB]
        ring
      · rw [if_neg hj0, if_neg hj0, if_neg hj1, if_neg hj1]

/-- The Laplacian in degree one of the polygon with holonomy `c` has determinant `(c - 1) ^ 2`,
whatever the number of the vertices. -/
theorem det_laplacian_polygonFaces_one (m : ℕ) (c : R) :
    (laplacian (polygonFaces m) (twistPolygon m c) 1).det = (c - 1) ^ 2 := by
  have : IsEmpty (Face (polygonFaces m) (1 + 1)) := isEmpty_face_polygonFaces m le_rfl
  let e₀ := Equiv.ofBijective _ (polygonVertex_bijective m)
  let e₁ := Equiv.ofBijective _ (polygonEdge_bijective m)
  have hΔ : laplacian (polygonFaces m) (twistPolygon m c) 1 =
      coboundary (polygonFaces m) (twistPolygon m c) 1 0 *
        (coboundary (polygonFaces m) (twistPolygon m c) 1 0)ᵀ := by
    have h0 : (coboundary (polygonFaces m) (twistPolygon m c) (1 + 1) 1)ᵀ *
        coboundary (polygonFaces m) (twistPolygon m c) (1 + 1) 1 = 0 := by
      ext a b
      simp [Matrix.mul_apply]
    unfold laplacian
    rw [h0, zero_add]
  have hP : (coboundary (polygonFaces m) (twistPolygon m c) 1 0).submatrix e₁ e₀ =
      Matrix.of fun i j : Fin (m + 2 + 1) =>
        (if j = i + 1 then (if i = Fin.last (m + 2) then -c else 1) else 0) +
          (if j = i then (if i = Fin.last (m + 2) then 1 else -1) else 0) := by
    ext i j
    exact coboundary_polygonFaces m c i j
  have hs : ((-1 : R) ^ (m + 2)) * (-1) ^ (m + 2) = 1 := by
    rw [← pow_add]
    exact Even.neg_one_pow ⟨m + 2, rfl⟩
  rw [hΔ, ← Matrix.det_submatrix_equiv_self e₁, ← Matrix.submatrix_mul_equiv _ _ e₁ e₀ e₁,
    Matrix.det_mul, ← Matrix.transpose_submatrix, Matrix.det_transpose, hP,
    det_cyclic (m + 2) (by omega) c]
  linear_combination (1 - c) ^ 2 * hs

/-- The torsion of the circle with a local system of rank one and holonomy `c` is `|c - 1|`,
whatever the polygon that triangulates the circle: the value does not change under
subdivision, and it is the absolute value of the torsion `1 - c` (or its inverse) of the
sources. -/
theorem value_polygonFaces (m : ℕ) (c : ℝ) :
    value (k := 0) (polygonFaces m) (twistPolygon m c) 0 = |c - 1| := by
  rw [value_zero]
  rw [Finset.prod_eq_single 1]
  · have e1 : exponent 1 = 1 := by decide
    rw [det_laplacian_polygonFaces_one, e1, Int.cast_one, ← Real.sqrt_eq_rpow,
      Real.sqrt_sq_eq_abs]
  · intro q _ hq
    rcases Nat.lt_or_ge q 2 with h | h
    · have hq0 : q = 0 := by omega
      subst hq0
      have e0 : exponent 0 = 0 := by decide
      rw [e0, Int.cast_zero, zero_div, Real.rpow_zero]
    · have := isEmpty_face_polygonFaces m h
      rw [Matrix.det_isEmpty, Real.one_rpow]
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

/-- The torsion of the boundary of the triangle with a local system of rank one and holonomy `c`
is `|c - 1|`, for every real number `c`. -/
theorem value_circleFaces (c : ℝ) : value (k := 0) circleFaces (twist c) 0 = |c - 1| := by
  rw [← polygonFaces_zero, ← twistPolygon_zero, value_polygonFaces]

/-- The coboundary of a cochain `w`, at a face `a`: the alternating sum, over the vertices `v` of
`a`, of the values of `w` at the faces `a` without `v`, restricted to `a` by the transition
matrices. -/
theorem coboundary_mulVec (F : Finset (Finset (Fin N)))
    (g : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) R) (p q : ℕ)
    (w : Face F q × Fin r → R) (a : Face F p) (i : Fin r) :
    (coboundary F g p q).mulVec w (a, i) = ∑ v ∈ a.1,
      if h : a.1.erase v ∈ F ∧ (a.1.erase v).card = q + 1 then
        (-1) ^ (a.1.filter (· < v)).card * ∑ j, g (a.1.erase v) a.1 i j * w (⟨a.1.erase v, h⟩, j)
      else 0 := by
  simp only [Matrix.mulVec, dotProduct, coboundary, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Fintype.sum_prod_type]
  split_ifs with h
  · refine (Fintype.sum_eq_single (⟨a.1.erase v, h⟩ : Face F q) ?_).trans ?_
    · intro b hb
      have : ¬ b.1 = a.1.erase v := fun hbe => hb (Subtype.ext hbe)
      simp [this]
    · simp only [if_true, Finset.mul_sum, mul_assoc]
  · refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun j _ => ?_
    have : ¬ b.1 = a.1.erase v := fun hbe => h (hbe ▸ b.2)
    simp [this]

/-- The signs of the two end points of an edge cancel. -/
theorem sum_sign_of_card_eq_two (σ : Finset (Fin N)) (h : σ.card = 2) :
    ∑ v ∈ σ, (-1 : R) ^ (σ.filter (· < v)).card = 0 := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 h
  rw [Finset.sum_pair hxy]
  rcases lt_or_gt_of_ne hxy with hlt | hlt
  · have h1 : ({x, y} : Finset (Fin N)).filter (· < x) = ∅ := by
      ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      rintro (rfl | rfl) <;> simp [hlt.le]
    have h2 : ({x, y} : Finset (Fin N)).filter (· < y) = {x} := by
      ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hz⟩
        · rfl
        · exact absurd hz (lt_irrefl _)
      · rintro rfl; exact ⟨Or.inl rfl, hlt⟩
    rw [h1, h2]; simp
  · have h1 : ({x, y} : Finset (Fin N)).filter (· < y) = ∅ := by
      ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      rintro (rfl | rfl) <;> simp [hlt.le]
    have h2 : ({x, y} : Finset (Fin N)).filter (· < x) = {y} := by
      ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hz⟩
        · exact absurd hz (lt_irrefl _)
        · rfl
      · rintro rfl; exact ⟨Or.inr rfl, hlt⟩
    rw [h1, h2]; simp

/-- Over the real numbers the Laplacians are positive semidefinite. -/
theorem posSemidef_laplacian (F : Finset (Finset (Fin N)))
    (g : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) ℝ) (q : ℕ) :
    (laplacian F g q).PosSemidef := by
  unfold laplacian
  have h1 := Matrix.posSemidef_conjTranspose_mul_self (coboundary F g (q + 1) q)
  have h2 := Matrix.posSemidef_self_mul_conjTranspose (coboundary F g q (q - 1))
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h1 h2
  exact h1.add h2

/-- The torsion of an acyclic complex is a positive real number. -/
theorem value_pos (F : Finset (Finset (Fin N)))
    (g : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) ℝ)
    (h : ∀ q, (laplacian F g q).det ≠ 0) : 0 < value (k := 0) F g 0 := by
  rw [value_zero]
  exact Finset.prod_pos fun q _ => Real.rpow_pos_of_pos
    (lt_of_le_of_ne (posSemidef_laplacian F g q).det_nonneg (h q).symm) _

/-- The torsion of a local system of rank zero is `1`. -/
theorem value_of_isEmpty [IsEmpty (Fin r)] (F : Finset (Finset (Fin N)))
    (g : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) ℝ) : value (k := 0) F g 0 = 1 := by
  rw [value_zero]
  refine Finset.prod_eq_one fun q _ => ?_
  rw [Matrix.det_isEmpty, Real.one_rpow]

/-- A complex without vertices has no faces of any dimension. -/
theorem isEmpty_face_of_eq_zero (hN : N = 0) (F : Finset (Finset (Fin N))) (q : ℕ) :
    IsEmpty (Face F q) := by
  subst hN
  refine ⟨fun s => ?_⟩
  have h := s.2.2
  rw [Finset.card_eq_zero.2 (Finset.eq_empty_of_isEmpty s.1)] at h
  exact absurd h (Nat.succ_ne_zero q).symm

/-- The torsion of the complex without vertices is `1`. -/
theorem value_of_eq_zero (hN : N = 0) (F : Finset (Finset (Fin N)))
    (g : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) ℝ) : value (k := 0) F g 0 = 1 := by
  subst hN
  simp [value_zero]

/-- The block diagonal matrix on the cochains of degree `q` with the block `P s` at the face
`s`: the change of the frames `e s` into the frames `e' s j = ∑ i, P s i j • e s i`. -/
def frameChange (F : Finset (Finset (Fin N))) (P : Finset (Fin N) → Matrix (Fin r) (Fin r) R)
    (q : ℕ) : Matrix (Face F q × Fin r) (Face F q × Fin r) R :=
  fun a b => if a.1 = b.1 then P a.1.1 a.2 b.2 else 0

/-- The entries of a matrix between cochains after a change of the frames. -/
theorem frameChange_conj_apply (F : Finset (Finset (Fin N)))
    (P : Finset (Fin N) → Matrix (Fin r) (Fin r) R) (p q : ℕ)
    (X : Matrix (Face F p × Fin r) (Face F q × Fin r) R) (a : Face F p) (i : Fin r)
    (b : Face F q) (j : Fin r) :
    ((frameChange F P p)ᵀ * X * frameChange F P q) (a, i) (b, j) =
      ∑ k, ∑ l, P a.1 k i * X (a, k) (b, l) * P b.1 l j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, frameChange, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single b]
  · simp only [if_true]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_eq_single a]
    · simp only [if_true, Finset.sum_mul]
    · intro c _ hc
      simp [hc]
    · intro h; exact absurd (Finset.mem_univ a) h
  · intro c _ hc
    simp [hc]
  · intro h; exact absurd (Finset.mem_univ b) h

/-- The change of frames by orthogonal matrices is orthogonal. -/
theorem frameChange_transpose_mul_self (F : Finset (Finset (Fin N)))
    (P : Finset (Fin N) → Matrix (Fin r) (Fin r) R) (hP : ∀ s ∈ F, (P s)ᵀ * P s = 1) (q : ℕ) :
    (frameChange F P q)ᵀ * frameChange F P q = 1 := by
  ext ⟨a, i⟩ ⟨b, j⟩
  have h := frameChange_conj_apply F P q q 1 a i b j
  rw [Matrix.mul_one] at h
  rw [h]
  by_cases hab : a = b
  · subst hab
    have h1 := congrFun (congrFun (hP a.1 a.2.1) i) j
    rw [Matrix.mul_apply] at h1
    simp only [Matrix.transpose_apply] at h1
    simp only [Matrix.one_apply, Prod.mk.injEq, true_and, mul_ite, mul_one, mul_zero, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [h1, Matrix.one_apply]
  · simp [hab]

/-- A change of the frames by the matrices `P s` changes the coboundary by the block diagonal
matrices. -/
theorem coboundary_frameChange (F : Finset (Finset (Fin N)))
    (g g' : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) R)
    (P : Finset (Fin N) → Matrix (Fin r) (Fin r) R)
    (hg : ∀ s ∈ F, ∀ s' ∈ F, s ⊆ s' → g' s s' = (P s')ᵀ * g s s' * P s) (p q : ℕ) :
    coboundary F g' p q = (frameChange F P p)ᵀ * coboundary F g p q * frameChange F P q := by
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [frameChange_conj_apply]
  simp only [coboundary, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := a.1)]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs with hb
  · have h1 := hg b.1 b.2.1 a.1 a.2.1 (hb ▸ Finset.erase_subset _ _)
    rw [h1]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  · simp

/-- Conjugating `C₁` and `C₀` by orthogonal matrices conjugates `C₁ᵀ * C₁ + C₀ * C₀ᵀ`. -/
theorem conj_laplacian_aux {m n o : Type*} [Fintype m] [Fintype n] [Fintype o] [DecidableEq n]
    [DecidableEq o] (C₁ : Matrix n m R) (C₀ : Matrix m o R) (Dm : Matrix m m R) (Dn : Matrix n n R)
    (Do : Matrix o o R) (hn : Dn * Dnᵀ = 1) (ho : Do * Doᵀ = 1) :
    (Dnᵀ * C₁ * Dm)ᵀ * (Dnᵀ * C₁ * Dm) + (Dmᵀ * C₀ * Do) * (Dmᵀ * C₀ * Do)ᵀ =
      Dmᵀ * (C₁ᵀ * C₁ + C₀ * C₀ᵀ) * Dm := by
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Dn, hn, Matrix.one_mul, ← Matrix.mul_assoc Do, ho, Matrix.one_mul]

/-- A change of the frames by orthogonal matrices does not change the determinants of the
Laplacians. -/
theorem det_laplacian_frameChange (F : Finset (Finset (Fin N)))
    (g g' : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) R)
    (P : Finset (Fin N) → Matrix (Fin r) (Fin r) R) (hP : ∀ s ∈ F, (P s)ᵀ * P s = 1)
    (hg : ∀ s ∈ F, ∀ s' ∈ F, s ⊆ s' → g' s s' = (P s')ᵀ * g s s' * P s) (q : ℕ) :
    (laplacian F g' q).det = (laplacian F g q).det := by
  have h1 : ∀ q, (frameChange F P q)ᵀ * frameChange F P q = 1 :=
    frameChange_transpose_mul_self F P hP
  have h2 : ∀ q, frameChange F P q * (frameChange F P q)ᵀ = 1 := fun q =>
    mul_eq_one_comm.1 (h1 q)
  have key : laplacian F g' q =
      (frameChange F P q)ᵀ * laplacian F g q * frameChange F P q := by
    unfold laplacian
    rw [coboundary_frameChange F g g' P hg (q + 1) q, coboundary_frameChange F g g' P hg q (q - 1)]
    exact conj_laplacian_aux _ _ _ _ _ (h2 (q + 1)) (h2 (q - 1))
  rw [key, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, h1 q, Matrix.det_one,
    one_mul]

/-- A change of the frames by orthogonal matrices does not change the torsion. -/
theorem value_frameChange (F : Finset (Finset (Fin N)))
    (g g' : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) ℝ)
    (P : Finset (Fin N) → Matrix (Fin r) (Fin r) ℝ) (hP : ∀ s ∈ F, (P s)ᵀ * P s = 1)
    (hg : ∀ s ∈ F, ∀ s' ∈ F, s ⊆ s' → g' s s' = (P s')ᵀ * g s s' * P s) :
    value (k := 0) F g' 0 = value (k := 0) F g 0 := by
  rw [value_zero, value_zero]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [det_laplacian_frameChange F g g' P hP hg q]

/-- The signs of two vertices `v ≠ u` of a face `a`, removed in the two possible orders, are
opposite. -/
theorem neg_one_pow_card_filter_erase_add (a : Finset (Fin N)) {v u : Fin N} (hv : v ∈ a)
    (hu : u ∈ a) (hvu : v ≠ u) :
    (-1 : R) ^ (a.filter (· < v)).card * (-1) ^ ((a.erase v).filter (· < u)).card +
      (-1 : R) ^ (a.filter (· < u)).card * (-1) ^ ((a.erase u).filter (· < v)).card = 0 := by
  have key : ∀ {v u : Fin N}, v ∈ a → u ∈ a → v < u →
      (-1 : R) ^ (a.filter (· < v)).card * (-1) ^ ((a.erase v).filter (· < u)).card +
        (-1 : R) ^ (a.filter (· < u)).card * (-1) ^ ((a.erase u).filter (· < v)).card = 0 := by
    intro v u hv hu hlt
    have h1 : ((a.erase v).filter (· < u)).card + 1 = (a.filter (· < u)).card := by
      rw [Finset.filter_erase]
      exact Finset.card_erase_add_one (Finset.mem_filter.2 ⟨hv, hlt⟩)
    have h2 : (a.erase u).filter (· < v) = a.filter (· < v) := by
      rw [Finset.filter_erase]
      exact Finset.erase_eq_of_notMem fun h => absurd (Finset.mem_filter.1 h).2 (not_lt.2 hlt.le)
    rw [h2, ← h1, pow_succ]
    ring
  rcases lt_or_gt_of_ne hvu with h | h
  · exact key hv hu h
  · rw [add_comm]
    exact key hu hv h

/-- The coboundary of a cochain `w` at a face `a`, with the value `0` of `w` at the sets of
vertices that are not faces of the right dimension. -/
theorem coboundary_mulVec_mk (F : Finset (Finset (Fin N)))
    (g : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) R) (p q : ℕ)
    (w : Face F q × Fin r → R) (a : Finset (Fin N)) (ha : a ∈ F ∧ a.card = p + 1) (i : Fin r) :
    (coboundary F g p q).mulVec w ((⟨a, ha⟩ : Face F p), i) = ∑ v ∈ a,
      (-1) ^ (a.filter (· < v)).card * ∑ j, g (a.erase v) a i j *
        (if h : a.erase v ∈ F ∧ (a.erase v).card = q + 1 then w (⟨a.erase v, h⟩, j) else 0) := by
  refine (coboundary_mulVec F g p q w ⟨a, ha⟩ i).trans ?_
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : a.erase v ∈ F ∧ (a.erase v).card = q + 1
  · simp only [dif_pos h]
  · simp only [dif_neg h, mul_zero, Finset.sum_const_zero]

/-- **The coboundaries compose to zero.**  For a complex (a family of faces closed under
non-empty subsets) and transition matrices with the cocycle property
`g s' s'' * g s s' = g s s''`, the coboundary matrices satisfy `d d = 0`. -/
theorem coboundary_mul_coboundary (F : Finset (Finset (Fin N)))
    (g : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) R)
    (hF : ∀ s ∈ F, ∀ t : Finset (Fin N), t ⊆ s → t.Nonempty → t ∈ F)
    (hg : ∀ s ∈ F, ∀ s' ∈ F, ∀ s'' ∈ F, s ⊆ s' → s' ⊆ s'' → g s' s'' * g s s' = g s s'')
    (q : ℕ) : coboundary F g (q + 2) (q + 1) * coboundary F g (q + 1) q = 0 := by
  classical
  apply Matrix.mulVec_injective
  funext w
  rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec]
  funext ⟨⟨a, haF, hacard⟩, i⟩
  refine (coboundary_mulVec_mk F g (q + 2) (q + 1) _ a ⟨haF, hacard⟩ i).trans ?_
  let W : Finset (Fin N) → Fin r → R := fun s k =>
    if h : s ∈ F ∧ s.card = q + 1 then w (⟨s, h⟩, k) else 0
  let Φ : Fin N → Fin N → R := fun v u =>
    (-1 : R) ^ (a.filter (· < v)).card * (-1) ^ ((a.erase v).filter (· < u)).card *
      ∑ k, g ((a.erase v).erase u) a i k * W ((a.erase v).erase u) k
  have hstep : ∀ v ∈ a, (-1 : R) ^ (a.filter (· < v)).card * ∑ j, g (a.erase v) a i j *
      (if h : a.erase v ∈ F ∧ (a.erase v).card = q + 1 + 1 then
        (coboundary F g (q + 1) q).mulVec w (⟨a.erase v, h⟩, j) else 0) =
      ∑ u ∈ a.erase v, Φ v u := by
    intro v hv
    have hcard : (a.erase v).card = q + 1 + 1 := by
      rw [Finset.card_erase_of_mem hv, hacard]
      rfl
    have hmem : a.erase v ∈ F :=
      hF a haF _ (Finset.erase_subset _ _) (Finset.card_pos.1 (by omega))
    have hin : ∀ j, (if h : a.erase v ∈ F ∧ (a.erase v).card = q + 1 + 1 then
        (coboundary F g (q + 1) q).mulVec w (⟨a.erase v, h⟩, j) else 0) =
        ∑ u ∈ a.erase v, (-1 : R) ^ ((a.erase v).filter (· < u)).card *
          ∑ k, g ((a.erase v).erase u) (a.erase v) j k * W ((a.erase v).erase u) k := by
      intro j
      rw [dif_pos ⟨hmem, hcard⟩]
      exact coboundary_mulVec_mk F g (q + 1) q w (a.erase v) ⟨hmem, hcard⟩ j
    simp only [hin, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hcard' : ((a.erase v).erase u).card = q + 1 := by
      rw [Finset.card_erase_of_mem hu, hcard]
      rfl
    have hmem' : (a.erase v).erase u ∈ F :=
      hF _ hmem _ (Finset.erase_subset _ _) (Finset.card_pos.1 (by omega))
    have hc := hg _ hmem' _ hmem a haF (Finset.erase_subset _ _) (Finset.erase_subset _ _)
    simp only [Φ, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hc, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [Finset.sum_congr rfl hstep]
  have hprod : ∑ v ∈ a, ∑ u ∈ a.erase v, Φ v u =
      ∑ p ∈ a ×ˢ a, if p.2 ≠ p.1 then Φ p.1 p.2 else 0 := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.filter_ne', Finset.sum_filter]
  rw [hprod]
  refine Finset.sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
  · rintro ⟨v, u⟩ hp
    obtain ⟨hv, hu⟩ := Finset.mem_product.1 hp
    by_cases hvu : u = v
    · simp [hvu]
    · have hvu' : v ≠ u := fun h => hvu h.symm
      simp only [if_pos hvu, if_pos hvu', ne_eq, Φ]
      rw [Finset.erase_right_comm (a := u) (b := v), ← add_mul,
        neg_one_pow_card_filter_erase_add a hv hu hvu', zero_mul]
  · rintro ⟨v, u⟩ hp hne h
    have : u = v := (Prod.mk.inj h).1
    simp [this] at hne
  · rintro ⟨v, u⟩ hp
    obtain ⟨hv, hu⟩ := Finset.mem_product.1 hp
    exact Finset.mem_product.2 ⟨hu, hv⟩
  · rintro ⟨v, u⟩ hp
    rfl

/-- The coboundary matrix is zero unless the degrees differ by one. -/
theorem coboundary_eq_zero_of_ne (F : Finset (Finset (Fin N)))
    (g : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) R) {p q : ℕ} (h : p ≠ q + 1) :
    coboundary F g p q = 0 := by
  ext a b
  unfold coboundary
  refine Finset.sum_eq_zero fun v hv => ?_
  rw [if_neg]
  intro hb
  have h1 : b.1.1.card = q + 1 := b.1.2.2
  have h2 : (a.1.1.erase v).card = p := by
    rw [Finset.card_erase_of_mem hv, a.1.2.2, Nat.add_sub_cancel]
  rw [hb, h2] at h1
  exact h h1

/-- In degree zero the Laplacian is `dᵀ d`. -/
theorem laplacian_zero (F : Finset (Finset (Fin N)))
    (g : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) R) :
    laplacian F g 0 = (coboundary F g 1 0)ᵀ * coboundary F g 1 0 := by
  unfold laplacian
  rw [coboundary_eq_zero_of_ne F g (p := 0) (q := 0 - 1) (by omega), Matrix.zero_mul, add_zero]

/-- A complex on `N` vertices has no faces of dimension `N` or more. -/
theorem isEmpty_face_of_le (F : Finset (Finset (Fin N))) {q : ℕ} (hq : N ≤ q) :
    IsEmpty (Face F q) := by
  refine ⟨fun s => ?_⟩
  have h := s.2.2
  have h2 := Finset.card_le_univ s.1
  rw [Fintype.card_fin] at h2
  omega

/-- The transition matrices of the local system of rank `r` on the boundary of the polygon with
holonomy `S`: every restriction is the identity, except that from the vertex `0` to the edge
that joins it to the last vertex, which is the matrix `S`. -/
def twistPolygonMatrix (m : ℕ) (S : Matrix (Fin r) (Fin r) R) :
    Finset (Fin (m + 3)) → Finset (Fin (m + 3)) → Matrix (Fin r) (Fin r) R :=
  fun s s' => if s = {0} ∧ s' = {0, Fin.last (m + 2)} then S else 1

/-- The vertex `i` of the polygon and an index `a` of the frame, as an index of the cochains of
degree zero. -/
def polygonVertexIndex (m : ℕ) (p : Fin (m + 3) × Fin r) : Face (polygonFaces m) 0 × Fin r :=
  ((polygonVertex m p.1).1, p.2)

/-- The edge `{i, i + 1}` of the polygon and an index `a` of the frame, as an index of the
cochains of degree one. -/
def polygonEdgeIndex (m : ℕ) (p : Fin (m + 3) × Fin r) : Face (polygonFaces m) 1 × Fin r :=
  ((polygonEdge m p.1).1, p.2)

/-- The map `polygonVertexIndex m` is a bijection from the pairs of a vertex of the polygon and an
index of the frame onto the indices of the cochains of degree zero. -/
theorem polygonVertexIndex_bijective (m : ℕ) :
    Function.Bijective (polygonVertexIndex (r := r) m) := by
  constructor
  · rintro ⟨i, a⟩ ⟨j, b⟩ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    have h3 : polygonVertex m i = polygonVertex m j := Prod.ext h1 (Subsingleton.elim _ _)
    exact Prod.ext ((polygonVertex_bijective m).1 h3) h2
  · rintro ⟨f, a⟩
    obtain ⟨i, hi⟩ := (polygonVertex_bijective m).2 (f, 0)
    have h1 := congrArg Prod.fst hi
    exact ⟨(i, a), Prod.ext h1 rfl⟩

/-- The map `polygonEdgeIndex m` is a bijection from the pairs of an edge of the polygon and an
index of the frame onto the indices of the cochains of degree one. -/
theorem polygonEdgeIndex_bijective (m : ℕ) :
    Function.Bijective (polygonEdgeIndex (r := r) m) := by
  constructor
  · rintro ⟨i, a⟩ ⟨j, b⟩ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    have h3 : polygonEdge m i = polygonEdge m j := Prod.ext h1 (Subsingleton.elim _ _)
    exact Prod.ext ((polygonEdge_bijective m).1 h3) h2
  · rintro ⟨f, a⟩
    obtain ⟨i, hi⟩ := (polygonEdge_bijective m).2 (f, 0)
    have h1 := congrArg Prod.fst hi
    exact ⟨(i, a), Prod.ext h1 rfl⟩

/-- The coboundary of the polygon from the vertices to the edges, for coefficients of rank `r`:
at the edge `{i, i + 1}` it is the value at `i + 1` minus the value at `i`, except at the edge
that joins the last vertex to the vertex `0`, where it is the value at the last vertex minus `S`
applied to the value at `0`. -/
theorem coboundary_polygonFaces_matrix (m : ℕ) (S : Matrix (Fin r) (Fin r) R)
    (i j : Fin (m + 3)) (a b : Fin r) :
    coboundary (polygonFaces m) (twistPolygonMatrix m S) 1 0 (polygonEdgeIndex m (i, a))
        (polygonVertexIndex m (j, b)) =
      (if j = i + 1 then (if i = Fin.last (m + 2) then -S a b
        else (1 : Matrix (Fin r) (Fin r) R) a b) else 0) +
        (if j = i then (if i = Fin.last (m + 2) then (1 : Matrix (Fin r) (Fin r) R) a b
          else -(1 : Matrix (Fin r) (Fin r) R) a b) else 0) := by
  have hne := ne_add_one_polygon m i
  have h1 : ({i, i + 1} : Finset (Fin (m + 3))).erase i = {i + 1} := by
    rw [Finset.erase_insert (by simp [hne])]
  have h2 : ({i, i + 1} : Finset (Fin (m + 3))).erase (i + 1) = {i} := by
    rw [Finset.pair_comm, Finset.erase_insert (by simp [hne.symm])]
  have h0 : (0 : Fin (m + 3)) ≠ Fin.last (m + 2) := by
    intro h
    have := congrArg Fin.val h
    simp at this
  unfold coboundary
  change ∑ v ∈ ({i, i + 1} : Finset (Fin (m + 3))),
    (if ({j} : Finset (Fin (m + 3))) = ({i, i + 1} : Finset (Fin (m + 3))).erase v then
      (-1) ^ (({i, i + 1} : Finset (Fin (m + 3))).filter (· < v)).card *
        twistPolygonMatrix m S {j} {i, i + 1} a b else 0) = _
  rw [Finset.sum_pair hne, h1, h2]
  simp only [Finset.singleton_inj]
  by_cases hi : i = Fin.last (m + 2)
  · subst hi
    rw [Fin.last_add_one]
    have h3 : (({Fin.last (m + 2), 0} : Finset (Fin (m + 3))).filter
        (· < Fin.last (m + 2))).card = 1 := by
      rw [Finset.filter_insert, Finset.filter_singleton,
        if_neg (lt_irrefl _), if_pos (lt_of_le_of_ne (Fin.le_last _) h0)]
      rfl
    have h4 : (({Fin.last (m + 2), 0} : Finset (Fin (m + 3))).filter (· < 0)).card = 0 := by
      rw [Finset.filter_insert, Finset.filter_singleton,
        if_neg (Fin.not_lt_zero _), if_neg (lt_irrefl _)]
      rfl
    have hgA : twistPolygonMatrix m S {0} {Fin.last (m + 2), 0} a b = S a b := by
      rw [Finset.pair_comm]
      simp [twistPolygonMatrix]
    have hgB : twistPolygonMatrix m S {Fin.last (m + 2)} {Fin.last (m + 2), 0} a b =
        (1 : Matrix (Fin r) (Fin r) R) a b := by
      simp [twistPolygonMatrix, h0.symm]
    rw [h3, h4, if_pos rfl, if_pos rfl]
    by_cases hj0 : j = 0
    · subst hj0
      rw [if_pos rfl, if_pos rfl, if_neg h0, if_neg h0, hgA]
      ring
    · by_cases hj1 : j = Fin.last (m + 2)
      · subst hj1
        rw [if_neg hj0, if_neg hj0, if_pos rfl, if_pos rfl, hgB]
        ring
      · rw [if_neg hj0, if_neg hj0, if_neg hj1, if_neg hj1]
  · have hlt : i < i + 1 := Fin.lt_add_one_iff.2 (lt_of_le_of_ne (Fin.le_last _) hi)
    have h3 : (({i, i + 1} : Finset (Fin (m + 3))).filter (· < i)).card = 0 := by
      rw [Finset.filter_insert, Finset.filter_singleton,
        if_neg (lt_irrefl _), if_neg (not_lt.2 hlt.le)]
      rfl
    have h4 : (({i, i + 1} : Finset (Fin (m + 3))).filter (· < i + 1)).card = 1 := by
      rw [Finset.filter_insert, Finset.filter_singleton,
        if_pos hlt, if_neg (lt_irrefl _)]
      rfl
    have hgA : twistPolygonMatrix m S {i + 1} {i, i + 1} a b =
        (1 : Matrix (Fin r) (Fin r) R) a b := by
      have : i + 1 ≠ 0 := fun h => (Fin.not_lt_zero i) (h ▸ hlt)
      simp [twistPolygonMatrix, this]
    have hgB : twistPolygonMatrix m S {i} {i, i + 1} a b =
        (1 : Matrix (Fin r) (Fin r) R) a b := by
      have : ¬(({i} : Finset (Fin (m + 3))) = {0} ∧
          ({i, i + 1} : Finset (Fin (m + 3))) = {0, Fin.last (m + 2)}) := by
        rintro ⟨h5, h6⟩
        rw [Finset.singleton_inj] at h5
        subst h5
        have h7 : (0 : Fin (m + 3)) + 1 ∈ ({0, Fin.last (m + 2)} : Finset (Fin (m + 3))) := by
          rw [← h6]
          simp
        rcases Finset.mem_insert.1 h7 with h8 | h8
        · exact hne h8.symm
        · rw [Finset.mem_singleton] at h8
          have := congrArg Fin.val h8
          simp at this
      simp only [twistPolygonMatrix, if_neg this]
    rw [h3, h4, if_neg hi, if_neg hi]
    by_cases hj0 : j = i + 1
    · subst hj0
      rw [if_pos rfl, if_pos rfl, if_neg hne.symm, if_neg hne.symm, hgA]
      ring
    · by_cases hj1 : j = i
      · subst hj1
        rw [if_neg hj0, if_neg hj0, if_pos rfl, if_pos rfl, hgB]
        ring
      · rw [if_neg hj0, if_neg hj0, if_neg hj1, if_neg hj1]

open scoped Kronecker in
/-- The matrix of the coboundary of the polygon from the vertices to the edges, for coefficients
of rank `r` and holonomy `S`, has determinant `± det (1 - S)`. -/
theorem det_coboundary_polygonFaces_matrix (m : ℕ) (S : Matrix (Fin r) (Fin r) R) :
    ((coboundary (polygonFaces m) (twistPolygonMatrix m S) 1 0).submatrix
      (Equiv.ofBijective _ (polygonEdgeIndex_bijective (r := r) m))
      (Equiv.ofBijective _ (polygonVertexIndex_bijective (r := r) m))).det =
      ((-1) ^ (m + 2)) ^ r * (1 - S).det := by
  set U : Matrix (Fin (m + 2 + 1)) (Fin (m + 2 + 1)) R := Matrix.of fun i j =>
      (if j = i + 1 then (if i = Fin.last (m + 2) then -0 else 1) else 0) +
        (if j = i then (if i = Fin.last (m + 2) then 1 else -1) else 0) with hU
  set W : Matrix (Fin (m + 2 + 1)) (Fin (m + 2 + 1)) R :=
    Matrix.of fun _ j => if j = 0 then 1 else 0 with hW
  have hdetU : U.det = (-1) ^ (m + 2) := by
    have h := det_cyclic (m + 2) (by omega) (0 : R)
    rw [sub_zero, mul_one] at h
    exact h
  have hUW : U * W = Matrix.of fun i j => if i = Fin.last (m + 2) ∧ j = 0 then 1 else 0 := by
    ext i j
    simp only [Matrix.mul_apply, hU, hW, Matrix.of_apply]
    rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    by_cases hi : i = Fin.last (m + 2) <;> by_cases hj : j = 0 <;> simp [hi, hj]
  have hD : (coboundary (polygonFaces m) (twistPolygonMatrix m S) 1 0).submatrix
      (Equiv.ofBijective _ (polygonEdgeIndex_bijective (r := r) m))
      (Equiv.ofBijective _ (polygonVertexIndex_bijective (r := r) m)) =
      (U ⊗ₖ (1 : Matrix (Fin r) (Fin r) R)) * (1 - W ⊗ₖ S) := by
    rw [mul_sub, mul_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hUW]
    ext ⟨i, a⟩ ⟨j, b⟩
    rw [Matrix.submatrix_apply]
    change coboundary (polygonFaces m) (twistPolygonMatrix m S) 1 0 (polygonEdgeIndex m (i, a))
        (polygonVertexIndex m (j, b)) = _
    rw [coboundary_polygonFaces_matrix]
    simp only [Matrix.sub_apply, Matrix.kronecker_apply, hU, Matrix.of_apply]
    by_cases hi : i = Fin.last (m + 2)
    · subst hi
      rw [Fin.last_add_one]
      by_cases hj : j = 0
      · subst hj
        have h0 : (0 : Fin (m + 3)) ≠ Fin.last (m + 2) := by
          intro h
          have := congrArg Fin.val h
          simp at this
        simp [h0]
      · by_cases hj' : j = Fin.last (m + 2) <;> simp [hj, hj']
    · by_cases hj : j = i + 1 <;> by_cases hj' : j = i <;> simp [hi, hj, hj']
  have hX : W ⊗ₖ S =
      (Matrix.of fun (p : Fin (m + 2 + 1) × Fin r) (b : Fin r) =>
        (1 : Matrix (Fin r) (Fin r) R) p.2 b) *
      (Matrix.of fun (a : Fin r) (q : Fin (m + 2 + 1) × Fin r) =>
        if q.1 = 0 then S a q.2 else 0) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.kronecker_apply, hW, Matrix.of_apply, Matrix.mul_apply, Matrix.one_apply]
    by_cases hj : j = 0 <;> simp [hj]
  have hY : (Matrix.of fun (a : Fin r) (q : Fin (m + 2 + 1) × Fin r) =>
        if q.1 = 0 then S a q.2 else 0) *
      (Matrix.of fun (p : Fin (m + 2 + 1) × Fin r) (b : Fin r) =>
        (1 : Matrix (Fin r) (Fin r) R) p.2 b) = S := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply]
    simp
  rw [hD, Matrix.det_mul, Matrix.det_kronecker, Matrix.det_one, one_pow, mul_one, hdetU,
    Fintype.card_fin, hX, Matrix.det_one_sub_mul_comm, hY]


/-- The Laplacian in degree one of the polygon with coefficients of rank `r` and holonomy `S` has
determinant `det (1 - S) ^ 2`, whatever the number of the vertices. -/
theorem det_laplacian_polygonFaces_matrix_one (m : ℕ) (S : Matrix (Fin r) (Fin r) R) :
    (laplacian (polygonFaces m) (twistPolygonMatrix m S) 1).det = (1 - S).det ^ 2 := by
  have : IsEmpty (Face (polygonFaces m) (1 + 1)) := isEmpty_face_polygonFaces m le_rfl
  let e₀ := Equiv.ofBijective _ (polygonVertexIndex_bijective (r := r) m)
  let e₁ := Equiv.ofBijective _ (polygonEdgeIndex_bijective (r := r) m)
  have hΔ : laplacian (polygonFaces m) (twistPolygonMatrix m S) 1 =
      coboundary (polygonFaces m) (twistPolygonMatrix m S) 1 0 *
        (coboundary (polygonFaces m) (twistPolygonMatrix m S) 1 0)ᵀ := by
    have h0 : (coboundary (polygonFaces m) (twistPolygonMatrix m S) (1 + 1) 1)ᵀ *
        coboundary (polygonFaces m) (twistPolygonMatrix m S) (1 + 1) 1 = 0 := by
      ext a b
      simp [Matrix.mul_apply]
    unfold laplacian
    rw [h0, zero_add]
  have hs : (((-1 : R) ^ (m + 2)) ^ r) * ((-1) ^ (m + 2)) ^ r = 1 := by
    rw [← mul_pow, ← pow_add]
    rw [Even.neg_one_pow ⟨m + 2, rfl⟩, one_pow]
  rw [hΔ, ← Matrix.det_submatrix_equiv_self e₁, ← Matrix.submatrix_mul_equiv _ _ e₁ e₀ e₁,
    Matrix.det_mul, ← Matrix.transpose_submatrix, Matrix.det_transpose,
    det_coboundary_polygonFaces_matrix]
  linear_combination (1 - S).det ^ 2 * hs

/-- The Laplacian in degree zero of the polygon with coefficients of rank `r` and holonomy `S`
has determinant `det (1 - S) ^ 2`. -/
theorem det_laplacian_polygonFaces_matrix_zero (m : ℕ) (S : Matrix (Fin r) (Fin r) R) :
    (laplacian (polygonFaces m) (twistPolygonMatrix m S) 0).det = (1 - S).det ^ 2 := by
  let e₀ := Equiv.ofBijective _ (polygonVertexIndex_bijective (r := r) m)
  let e₁ := Equiv.ofBijective _ (polygonEdgeIndex_bijective (r := r) m)
  have hΔ : laplacian (polygonFaces m) (twistPolygonMatrix m S) 0 =
      (coboundary (polygonFaces m) (twistPolygonMatrix m S) 1 0)ᵀ *
        coboundary (polygonFaces m) (twistPolygonMatrix m S) 1 0 := by
    rw [laplacian_zero]
  have hs : (((-1 : R) ^ (m + 2)) ^ r) * ((-1) ^ (m + 2)) ^ r = 1 := by
    rw [← mul_pow, ← pow_add]
    rw [Even.neg_one_pow ⟨m + 2, rfl⟩, one_pow]
  rw [hΔ, ← Matrix.det_submatrix_equiv_self e₀, ← Matrix.submatrix_mul_equiv _ _ e₀ e₁ e₀,
    Matrix.det_mul, ← Matrix.transpose_submatrix, Matrix.det_transpose,
    det_coboundary_polygonFaces_matrix]
  linear_combination (1 - S).det ^ 2 * hs

/-- **The torsion of the circle in any rank.**  The torsion of the circle with a local system of
rank `r` and holonomy `S` is `|det (1 - S)|`, whatever the polygon that triangulates the circle
and whatever the matrix `S`, symmetric or not. -/
theorem value_polygonFaces_matrix (m : ℕ) (S : Matrix (Fin r) (Fin r) ℝ) :
    value (k := 0) (polygonFaces m) (twistPolygonMatrix m S) 0 = |(1 - S).det| := by
  rw [value_zero]
  rw [Finset.prod_eq_single 1]
  · have e1 : exponent 1 = 1 := by decide
    rw [det_laplacian_polygonFaces_matrix_one, e1, Int.cast_one, ← Real.sqrt_eq_rpow,
      Real.sqrt_sq_eq_abs]
  · intro q _ hq
    rcases Nat.lt_or_ge q 2 with h | h
    · have hq0 : q = 0 := by omega
      subst hq0
      have e0 : exponent 0 = 0 := by decide
      rw [e0, Int.cast_zero, zero_div, Real.rpow_zero]
    · have := isEmpty_face_polygonFaces m h
      rw [Matrix.det_isEmpty, Real.one_rpow]
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

/-- The cochain complex of the circle with a local system of holonomy `S` is acyclic, in the
sense that its Laplacians are invertible, exactly when `1` is not an eigenvalue of `S`. -/
theorem det_laplacian_polygonFaces_matrix_ne_zero_iff (m : ℕ) (S : Matrix (Fin r) (Fin r) ℝ) :
    (∀ q, (laplacian (polygonFaces m) (twistPolygonMatrix m S) q).det ≠ 0) ↔
      (1 - S).det ≠ 0 := by
  constructor
  · intro h
    have h1 := h 1
    rw [det_laplacian_polygonFaces_matrix_one] at h1
    exact fun h0 => h1 (by rw [h0]; ring)
  · intro h q
    rcases Nat.lt_or_ge q 2 with hq | hq
    · interval_cases q
      · rw [det_laplacian_polygonFaces_matrix_zero]
        exact pow_ne_zero 2 h
      · rw [det_laplacian_polygonFaces_matrix_one]
        exact pow_ne_zero 2 h
    · have := isEmpty_face_polygonFaces m hq
      rw [Matrix.det_isEmpty]
      exact one_ne_zero

/-- The torsion of the circle with the flat plane bundle whose holonomy is the rotation of angle
`θ` is `2 - 2 cos θ = |e ^ (i θ) - 1| ^ 2`: a value in rank two with a holonomy that is not
symmetric. -/
theorem value_polygonFaces_rotation (m : ℕ) (θ : ℝ) :
    value (k := 0) (polygonFaces m) (twistPolygonMatrix m !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]) 0 =
      2 - 2 * Real.cos θ := by
  rw [value_polygonFaces_matrix]
  have h : (1 - !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] :
      Matrix (Fin 2) (Fin 2) ℝ).det = 2 - 2 * Real.cos θ := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply_ne,
      ne_eq, Fin.zero_eq_one_iff, Nat.succ_ne_self, not_false_eq_true, Fin.one_eq_zero_iff]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [h, abs_of_nonneg]
  nlinarith [Real.cos_le_one θ]


section ChainComplex

variable (F : Finset (Finset (Fin N)))
  (g : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) ℝ)
  (hd : ∀ q, coboundary F g (q + 2) (q + 1) * coboundary F g (q + 1) q = 0)

/-- The chain complex of real coordinate spaces dual to the cochain complex of a local system:
its chain space of degree `q` has one coordinate for each face of dimension `q` and each vector
of the frame, and its differential from degree `q + 1` to degree `q` is the transpose of the
coboundary matrix.  It is defined for transition matrices whose coboundaries compose to zero. -/
noncomputable def chainComplex : ChainComplex (ModuleCat ℝ) ℕ :=
  Torsion.matrixComplex (ι := fun q => Face F q × Fin r) (fun q => (coboundary F g (q + 1) q)ᵀ)
    (fun q => by rw [← Matrix.transpose_mul, hd q, Matrix.transpose_zero])

/-- The standard basis of the chain complex `Gauge.IsReidemeisterTorsion.chainComplex`: one
vector for each face and each vector of the frame, listed in the order given by `e`. -/
noncomputable def chainBasis {K : ℕ → ℕ} (e : ∀ q, Face F q × Fin r ≃ Fin (K q)) (q : ℕ) :
    Module.Basis (Fin (K q)) ℝ ((chainComplex F g hd).X q) :=
  Torsion.matrixBasis (ι := fun q => Face F q × Fin r) (fun q => (coboundary F g (q + 1) q)ᵀ)
    (fun q => by rw [← Matrix.transpose_mul, hd q, Matrix.transpose_zero]) e q

/-- **Acyclic means acyclic.**  The combinatorial Laplacians of the cochain complex of a local
system are invertible exactly when the dual chain complex is acyclic, that is, exact in every
degree (Mathlib's `HomologicalComplex.Acyclic`). -/
theorem acyclic_chainComplex_iff :
    (chainComplex F g hd).Acyclic ↔ ∀ q, (laplacian F g q).det ≠ 0 := by
  refine Torsion.acyclic_matrixComplex_iff_det_ne_zero (ι := fun q => Face F q × Fin r) _ _
    (laplacian F g) ?_ fun q => ?_
  · rw [Matrix.transpose_transpose]
    exact laplacian_zero F g
  · rw [Matrix.transpose_transpose, Matrix.transpose_transpose]
    exact add_comm _ _

/-- **The torsion of Ray and Singer is the torsion of the based complex.**  For an acyclic
cochain complex of a local system, the number `Gauge.IsReidemeisterTorsion.value F g` is the
absolute value of the inverse of the torsion `Torsion.acyclicTorsion` of the dual chain complex
in its standard bases (the torsion of a based chain complex, in the normalisation of Turaev),
whatever the order of the basis vectors. -/
theorem value_eq_inv_abs_acyclicTorsion (hdet : ∀ q, (laplacian F g q).det ≠ 0) {K : ℕ → ℕ}
    (e : ∀ q, Face F q × Fin r ≃ Fin (K q)) :
    value (k := 0) F g 0 = |Torsion.acyclicTorsion (chainComplex F g hd) (chainBasis F g hd e)|⁻¹ := by
  have hK : ∀ i, N < i → K i = 0 := by
    intro i hi
    have := isEmpty_face_of_le F hi.le
    have h := Fintype.card_congr (e i)
    rw [Fintype.card_fin, Fintype.card_eq_zero] at h
    exact h.symm
  have h := Torsion.inv_abs_acyclicTorsion_matrixComplex (ι := fun q => Face F q × Fin r)
    (fun q => (coboundary F g (q + 1) q)ᵀ)
    (fun q => by rw [← Matrix.transpose_mul, hd q, Matrix.transpose_zero]) e N hK (laplacian F g)
    (by rw [Matrix.transpose_transpose]; exact laplacian_zero F g)
    (fun q => by
      rw [Matrix.transpose_transpose, Matrix.transpose_transpose]
      exact add_comm _ _) hdet
  have := isEmpty_face_of_le F (le_refl N)
  rw [Finset.prod_range_succ, Matrix.det_isEmpty, Real.one_rpow, mul_one] at h
  rw [value_zero]
  exact h.symm

include hd in
/-- **The Euler characteristic of an acyclic local system vanishes.**  If the cochain complex of
a local system of positive rank is acyclic, the alternating sum of the numbers of the faces of
each dimension is zero. -/
theorem sum_neg_one_pow_card_face_of_det_ne_zero (hdet : ∀ q, (laplacian F g q).det ≠ 0)
    (hr : r ≠ 0) :
    ∑ q ∈ Finset.range (N + 1), (-1 : ℤ) ^ q * (Fintype.card (Face F q) : ℤ) = 0 := by
  have hac := (acyclic_chainComplex_iff F g hd).2 hdet
  have hfin : ∀ q, Module.finrank ℝ ((chainComplex F g hd).X q) =
      Fintype.card (Face F q) * r := by
    intro q
    change Module.finrank ℝ (Face F q × Fin r → ℝ) = _
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin]
  have h := Torsion.sum_neg_one_pow_finrank_of_acyclic hac
    (fun i => by
      change Module.Finite ℝ (Face F i × Fin r → ℝ)
      infer_instance) N
    (fun i hi => by
      have := isEmpty_face_of_le F hi.le
      change Subsingleton (Face F i × Fin r → ℝ)
      exact ⟨fun a b => funext fun x => isEmptyElim x.1⟩)
  simp only [hfin] at h
  have hr' : (r : ℤ) ≠ 0 := by exact_mod_cast hr
  apply mul_right_cancel₀ hr'
  rw [Finset.sum_mul, zero_mul, ← h]
  refine Finset.sum_congr rfl fun q _ => ?_
  push_cast
  ring

end ChainComplex

end IsReidemeisterTorsion

end Gauge
