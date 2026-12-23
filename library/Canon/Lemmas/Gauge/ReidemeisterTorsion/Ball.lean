/-
The torsion of the full tetrahedron with constant coefficients.
-/
import Canon.Lemmas.Gauge.ReidemeisterTorsion.CircleValue
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Value

/-!
# The torsion of a tetrahedron

The full tetrahedron, a triangulated ball of dimension three, has four vertices, six edges, four
triangles and one face of dimension three.  With constant coefficients of rank one its
cohomology is that of a point: the constant cochains in degree zero.  The Laplacians of the
degrees one, two and three are four times the identity, and for the constant cochain `a` the
torsion `Gauge.IsReidemeisterTorsion.value` is
`(4 a²) ^ (-1 / 2) * (4 ^ 6) ^ (1 / 2) * (4 ^ 4) ^ (-1) * 4 ^ (3 / 2) = 1 / |a|`,
the torsion of a point: here the degrees two and three enter with their weights `-1` and
`3 / 2`.

* `Gauge.IsReidemeisterTorsion.value_of_isEmpty_fin_of_pos`: the torsion when the cohomology is in
  degree zero only.
* `Gauge.IsReidemeisterTorsion.value_tetrahedronFaces`: the torsion of the tetrahedron.
-/

namespace Gauge

open scoped Matrix

namespace IsReidemeisterTorsion

variable {N r : ℕ}

/-- The faces of the full tetrahedron, a triangulated ball of dimension three: all non-empty
sets of its four vertices. -/
def tetrahedronFaces : Finset (Finset (Fin 4)) :=
  {{0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}, {0, 1, 2}, {0, 1, 3},
    {0, 2, 3}, {1, 2, 3}, {0, 1, 2, 3}}

/-- The determinant of the Laplacian with constant real coefficients of rank one is that of the
Laplacian with integer coefficients. -/
theorem det_laplacian_one_intCast (F : Finset (Finset (Fin N))) (q : ℕ) :
    (laplacian F (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) q).det =
      ((laplacian F (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℤ)) q).det : ℝ) := by
  rw [laplacian_one_intCast, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  rfl

/-- The square of a non-negative number to the power `m / 2` is its power `m`. -/
theorem sq_rpow_intCast_div_two {x : ℝ} (hx : 0 ≤ x) (m : ℤ) :
    (x ^ 2) ^ ((m : ℝ) / 2) = x ^ m := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, ← Real.rpow_intCast]
  congr 1
  push_cast
  ring

/-- **Cohomology in degree zero only.**  If the cohomology vanishes in positive degrees, the
torsion is the inverse of the volume of the basis of the cohomology of degree zero times the
product of the powers of the determinants of the Laplacians. -/
theorem value_of_isEmpty_fin_of_pos {k : ℕ → ℕ} (hN : 0 < N) (F : Finset (Finset (Fin N)))
    (g : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) ℝ)
    (Z : ∀ q, Matrix (Face F q × Fin r) (Fin (k q)) ℝ)
    (hk : ∀ q, 0 < q → IsEmpty (Fin (k q))) :
    value F g Z = ((Z 0)ᵀ * Z 0).det ^ (-(1 / 2) : ℝ) *
      ∏ q ∈ Finset.range N, (laplacian F g q).det ^ ((exponent q : ℝ) / 2) := by
  unfold value
  have h0 : 0 ∈ Finset.range N := Finset.mem_range.2 hN
  have e0 : exponent 0 = 0 := by decide
  rw [← Finset.mul_prod_erase _ _ h0,
    ← Finset.mul_prod_erase _ (fun q => (laplacian F g q).det ^ ((exponent q : ℝ) / 2)) h0]
  simp only [e0, Int.cast_zero, zero_div, Real.rpow_zero, one_mul]
  congr 1
  · norm_num
  · refine Finset.prod_congr rfl fun q hq => ?_
    have hq0 : 0 < q := Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hq)
    have := hk q hq0
    have h1 : Z q * (Z q)ᵀ = 0 := by
      ext a b
      simp [Matrix.mul_apply]
    rw [h1, add_zero, Matrix.det_isEmpty (A := (Z q)ᵀ * Z q), Real.one_rpow, mul_one]

/-- The tetrahedron has four vertices. -/
theorem card_face_tetrahedronFaces_zero : Fintype.card (Face tetrahedronFaces 0) = 4 := by
  decide

/-- The tetrahedron has six edges. -/
theorem card_face_tetrahedronFaces_one : Fintype.card (Face tetrahedronFaces 1) = 6 := by
  decide

/-- The tetrahedron has four triangles. -/
theorem card_face_tetrahedronFaces_two : Fintype.card (Face tetrahedronFaces 2) = 4 := by
  decide

/-- The tetrahedron has one face of dimension three. -/
theorem card_face_tetrahedronFaces_three : Fintype.card (Face tetrahedronFaces 3) = 1 := by
  decide

set_option maxRecDepth 100000 in
/-- On the full tetrahedron the Laplacian of degree one is four times the identity. -/
theorem laplacian_tetrahedronFaces_one :
    laplacian tetrahedronFaces (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℤ)) 1 = (4 : ℤ) • 1 := by
  decide

set_option maxRecDepth 100000 in
/-- On the full tetrahedron the Laplacian of degree two is four times the identity. -/
theorem laplacian_tetrahedronFaces_two :
    laplacian tetrahedronFaces (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℤ)) 2 = (4 : ℤ) • 1 := by
  decide

set_option maxRecDepth 100000 in
/-- On the full tetrahedron the Laplacian of degree three is four times the identity. -/
theorem laplacian_tetrahedronFaces_three :
    laplacian tetrahedronFaces (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℤ)) 3 = (4 : ℤ) • 1 := by
  decide

/-- On the full tetrahedron, with constant coefficients of rank one, the Laplacians of the
degrees one, two and three have the determinants `4 ^ 6`, `4 ^ 4` and `4`. -/
theorem det_laplacian_tetrahedronFaces :
    (laplacian tetrahedronFaces (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℤ)) 1).det = 4 ^ 6 ∧
      (laplacian tetrahedronFaces (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℤ)) 2).det = 4 ^ 4 ∧
      (laplacian tetrahedronFaces (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℤ)) 3).det = 4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [laplacian_tetrahedronFaces_one, Matrix.det_smul, Matrix.det_one, Fintype.card_prod,
      card_face_tetrahedronFaces_one]
    norm_num
  · rw [laplacian_tetrahedronFaces_two, Matrix.det_smul, Matrix.det_one, Fintype.card_prod,
      card_face_tetrahedronFaces_two]
    norm_num
  · rw [laplacian_tetrahedronFaces_three, Matrix.det_smul, Matrix.det_one, Fintype.card_prod,
      card_face_tetrahedronFaces_three]
    norm_num

/-- **The torsion of a tetrahedron.**  With constant coefficients of rank one and the constant
cochain `a` as the basis of the cohomology of degree zero, the torsion of the full tetrahedron is
`(4 a²) ^ (-1 / 2) * (4 ^ 6) ^ (1 / 2) * (4 ^ 4) ^ (-1) * 4 ^ (3 / 2) = 1 / |a|`. -/
theorem value_tetrahedronFaces (a : ℝ) :
    value (k := fun q => if q = 0 then 1 else 0) tetrahedronFaces
      (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ => Matrix.of fun _ _ => a) = |a|⁻¹ := by
  have hk : ∀ q, 0 < q → IsEmpty (Fin (if q = 0 then 1 else 0)) := by
    intro q hq
    rw [if_neg hq.ne']
    infer_instance
  have hv : Unique (Fin (if (0 : ℕ) = 0 then 1 else 0)) := ⟨⟨⟨0, by decide⟩⟩, by decide⟩
  have e1 : exponent 1 = 1 := by decide
  have e2 : exponent 2 = -2 := by decide
  have e3 : exponent 3 = 3 := by decide
  have d1 : (laplacian tetrahedronFaces (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1).det =
      (64 : ℝ) ^ 2 := by
    rw [det_laplacian_one_intCast, laplacian_tetrahedronFaces_one, Matrix.det_smul,
      Matrix.det_one, Fintype.card_prod, card_face_tetrahedronFaces_one]
    norm_num
  have d2 : (laplacian tetrahedronFaces (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) 2).det =
      (16 : ℝ) ^ 2 := by
    rw [det_laplacian_one_intCast, laplacian_tetrahedronFaces_two, Matrix.det_smul,
      Matrix.det_one, Fintype.card_prod, card_face_tetrahedronFaces_two]
    norm_num
  have d3 : (laplacian tetrahedronFaces (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) 3).det =
      (2 : ℝ) ^ 2 := by
    rw [det_laplacian_one_intCast, laplacian_tetrahedronFaces_three, Matrix.det_smul,
      Matrix.det_one, Fintype.card_prod, card_face_tetrahedronFaces_three]
    norm_num
  have hG : ((Matrix.of fun _ _ => a : Matrix (Face tetrahedronFaces 0 × Fin 1)
      (Fin (if (0 : ℕ) = 0 then 1 else 0)) ℝ)ᵀ * (Matrix.of fun _ _ => a)).det =
        (2 * |a|) ^ 2 := by
    rw [Matrix.det_unique, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.of_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, card_face_tetrahedronFaces_zero, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_pow, sq_abs]
    push_cast
    ring
  rw [value_of_isEmpty_fin_of_pos (by norm_num) _ _ _ hk, hG]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, d1, d2, d3]
  have e0 : exponent 0 = 0 := by decide
  rw [sq_rpow_intCast_div_two (by norm_num), sq_rpow_intCast_div_two (by norm_num),
    sq_rpow_intCast_div_two (by norm_num), e0, e1, e2, e3]
  have hG' : ((2 * |a|) ^ 2) ^ (-(1 / 2) : ℝ) = (2 * |a|)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_neg_one]
    congr 1
    norm_num
  rw [hG']
  simp only [Int.cast_zero, zero_div, Real.rpow_zero]
  norm_num
  ring

end IsReidemeisterTorsion

end Gauge
