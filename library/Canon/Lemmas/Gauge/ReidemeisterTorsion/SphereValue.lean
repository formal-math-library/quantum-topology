/-
The torsion of the sphere of dimension three, triangulated by the boundary of a simplex.
-/
import Canon.Lemmas.Gauge.ReidemeisterTorsion.CircleValue

/-!
# The torsion of the triangulated sphere of dimension three

The boundary of the simplex of dimension four is a triangulated sphere of dimension three, with
`5` vertices, `10` edges, `10` triangles and `5` tetrahedra.  With constant coefficients of rank
`r` its Laplacians of the degrees one and two are `5` times the identity, and its harmonic
cochains are the constant cochains in degree zero and, in degree three, the multiples of the
cochain with the value `(-1) ^ v` on the tetrahedron opposite the vertex `v`.

## Main results

* `Gauge.IsReidemeisterTorsion.value_sphereCochains`: in the harmonic cochains with the
  matrices of coefficients `a` in degree zero and `b` in degree three, where `b` is the value on
  the fundamental cycle, the torsion is `|det b| / |det a|`.
* `Gauge.IsReidemeisterTorsion.coboundary_mul_sphereCochains`: these cochains are cocycles,
  orthogonal to the coboundaries.
* `Gauge.IsReidemeisterTorsion.det_sphereCochains_ne_zero`: the determinants in the torsion do
  not vanish.
-/

namespace Gauge

open scoped Matrix Kronecker

namespace IsReidemeisterTorsion

variable {r : ℕ}

/-- The faces of the boundary of the simplex of dimension four, a triangulated sphere of
dimension three: the non-empty proper sets of the five vertices. -/
def sphereFaces : Finset (Finset (Fin 5)) :=
  Finset.univ.filter fun s => s.Nonempty ∧ s ≠ Finset.univ

/-- The sign of a set of vertices of the simplex of dimension four: `1` if the sum of its
vertices is even and `-1` if it is odd.  The tetrahedron opposite the vertex `v` has the sign
`(-1) ^ v`, its coefficient in the boundary of the simplex. -/
def sphereSign (R : Type*) [CommRing R] (s : Finset (Fin 5)) : R :=
  (-1) ^ ∑ i ∈ s, (i : ℕ)

/-- The sign of a set of vertices, read over the real numbers. -/
theorem sphereSign_intCast (s : Finset (Fin 5)) : ((sphereSign ℤ s : ℤ) : ℝ) = sphereSign ℝ s := by
  simp [sphereSign]

/-- The square of the sign of a set of vertices is `1`. -/
theorem sphereSign_mul_self (s : Finset (Fin 5)) : sphereSign ℝ s * sphereSign ℝ s = 1 := by
  unfold sphereSign
  rw [← pow_add, ← two_mul, pow_mul]
  simp

/-- The ranks of the cohomology of the sphere of dimension three with constant coefficients of
rank `r`: `r` in the degrees zero and three, and zero in the other degrees. -/
abbrev sphereBetti (r : ℕ) : ℕ → ℕ
  | 0 => r
  | 1 => 0
  | 2 => 0
  | 3 => r
  | _ + 4 => 0

/-- The matrices of the harmonic cochains of the triangulated sphere of dimension three with
constant coefficients of rank `r`: in degree zero the constant cochains with the coefficients
`a i j`, and in degree three the cochains with the coefficients `(-1) ^ v / 5 * b i j` at the
tetrahedron opposite the vertex `v`, whose values on the fundamental cycle, the sum of the
tetrahedra with the signs `(-1) ^ v`, are the `b i j`; no cochain in the other degrees. -/
noncomputable def sphereCochains (F : Finset (Finset (Fin 5))) (a b : Matrix (Fin r) (Fin r) ℝ) :
    ∀ q, Matrix (Face F q × Fin r) (Fin (sphereBetti r q)) ℝ
  | 0 => fun p j => a p.2 j
  | 1 => 0
  | 2 => 0
  | 3 => fun p j => sphereSign ℝ p.1.1 / 5 * b p.2 j
  | _ + 4 => 0

/-- The matrices `a` and `b / 5`, in the degrees zero and three, as a family of square matrices
of the sizes `sphereBetti r q`, with the identity matrix in the other degrees. -/
noncomputable def sphereBasisChange (a b : Matrix (Fin r) (Fin r) ℝ) :
    ∀ q, Matrix (Fin (sphereBetti r q)) (Fin (sphereBetti r q)) ℝ
  | 0 => a
  | 1 => 1
  | 2 => 1
  | 3 => (5 : ℝ)⁻¹ • b
  | _ + 4 => 1

/-- The cochains with the coefficients `a` and `b` are the standard ones, with the coefficients
`1` and `5`, multiplied by `a` and `b / 5`. -/
theorem sphereCochains_eq_mul (F : Finset (Finset (Fin 5))) (a b : Matrix (Fin r) (Fin r) ℝ) :
    sphereCochains F a b =
      fun q => sphereCochains F 1 ((5 : ℝ) • 1) q * sphereBasisChange a b q := by
  funext q
  match q with
  | 0 =>
    ext p j
    change a p.2 j = ∑ l : Fin r, (1 : Matrix (Fin r) (Fin r) ℝ) p.2 l * a l j
    simp [Matrix.one_apply]
  | 1 =>
    ext p j
    exact Fin.elim0 j
  | 2 =>
    ext p j
    exact Fin.elim0 j
  | 3 =>
    ext p j
    change sphereSign ℝ p.1.1 / 5 * b p.2 j =
      ∑ l : Fin r, sphereSign ℝ p.1.1 / 5 * ((5 : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ)) p.2 l *
        ((5 : ℝ)⁻¹ • b) l j
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [Finset.sum_eq_single p.2]
    · rw [if_pos rfl]
      ring
    · intro l _ hl
      rw [if_neg (Ne.symm hl)]
      ring
    · intro h
      exact absurd (Finset.mem_univ _) h
  | q + 4 =>
    ext p j
    exact Fin.elim0 j

set_option maxRecDepth 100000 in
/-- The triangulated sphere of dimension three has `5` vertices, `10` edges, `10` triangles and
`5` tetrahedra, and no face of dimension four. -/
theorem card_face_sphereFaces :
    Fintype.card (Face sphereFaces 0) = 5 ∧ Fintype.card (Face sphereFaces 1) = 10 ∧
      Fintype.card (Face sphereFaces 2) = 10 ∧ Fintype.card (Face sphereFaces 3) = 5 ∧
      Fintype.card (Face sphereFaces 4) = 0 := by
  decide

set_option maxRecDepth 100000 in
/-- On the triangulated sphere of dimension three, with constant coefficients of rank one, the
Laplacians of the degrees one and two are `5` times the identity. -/
theorem laplacian_sphereFaces_eq_smul :
    laplacian sphereFaces (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℤ)) 1 = (5 : ℤ) • 1 ∧
      laplacian sphereFaces (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℤ)) 2 = (5 : ℤ) • 1 := by
  decide

/-- The triangulated sphere of dimension three has no face of dimension four or more. -/
theorem isEmpty_face_sphereFaces (q : ℕ) : IsEmpty (Face sphereFaces (q + 4)) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exact Fintype.card_eq_zero_iff.1 card_face_sphereFaces.2.2.2.2
  · exact isEmpty_face_of_le sphereFaces (by omega)

set_option maxRecDepth 100000 in
/-- On the triangulated sphere of dimension three the Laplacian of degree zero with constant
coefficients kills the constant cochain. -/
theorem laplacian_sphereFaces_zero_mulVec :
    ((laplacian sphereFaces (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0).submatrix
        (Equiv.prodUnique (Face sphereFaces 0) (Fin 1)).symm
        (Equiv.prodUnique (Face sphereFaces 0) (Fin 1)).symm).mulVec (fun _ => 1) = 0 := by
  have h : ∀ f : Face sphereFaces 0, ∑ f' : Face sphereFaces 0,
      laplacian sphereFaces (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℤ)) 0 (f, 0) (f', 0) = 0 := by
    decide
  rw [laplacian_one_submatrix_eq]
  funext f
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, mul_one, Pi.zero_apply]
  exact_mod_cast h f

set_option maxRecDepth 100000 in
/-- On the triangulated sphere of dimension three the Laplacian of degree three with constant
coefficients kills the cochain of the signs of the tetrahedra. -/
theorem laplacian_sphereFaces_three_mulVec :
    ((laplacian sphereFaces (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) 3).submatrix
        (Equiv.prodUnique (Face sphereFaces 3) (Fin 1)).symm
        (Equiv.prodUnique (Face sphereFaces 3) (Fin 1)).symm).mulVec
      (fun f => sphereSign ℝ f.1) = 0 := by
  have h : ∀ f : Face sphereFaces 3, ∑ f' : Face sphereFaces 3,
      laplacian sphereFaces (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℤ)) 3 (f, 0) (f', 0) *
        sphereSign ℤ f'.1 = 0 := by
    decide
  rw [laplacian_one_submatrix_eq]
  funext f
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, ← sphereSign_intCast]
  exact_mod_cast h f

set_option maxRecDepth 100000 in
/-- On the triangulated sphere of dimension three with constant coefficients of rank one, the
Laplacian of degree zero plus the projection on the constant cochain, scaled by `5`, is `5`
times the identity, of determinant `5 ^ 5`. -/
theorem det_laplacian_sphereFaces_zero_add :
    ((laplacian sphereFaces (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0).submatrix
        (Equiv.prodUnique (Face sphereFaces 0) (Fin 1)).symm
        (Equiv.prodUnique (Face sphereFaces 0) (Fin 1)).symm +
      Matrix.of fun _ _ => (1 : ℝ) * 1).det = 5 ^ 5 := by
  have h : (Matrix.of fun f f' : Face sphereFaces 0 =>
      laplacian sphereFaces (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℤ)) 0 (f, 0) (f', 0) +
        1 * 1) = (5 : ℤ) • 1 := by
    decide
  rw [laplacian_one_submatrix_eq]
  have h2 : (Matrix.of fun f f' : Face sphereFaces 0 =>
      ((laplacian sphereFaces (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℤ)) 0 (f, 0) (f', 0) :
        ℤ) : ℝ)) +
      Matrix.of (fun _ _ => (1 : ℝ) * 1) =
      (Matrix.of fun f f' : Face sphereFaces 0 =>
      laplacian sphereFaces (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℤ)) 0 (f, 0) (f', 0) +
        1 * 1).map (Int.cast : ℤ → ℝ) := by
    ext f f'
    simp
  rw [h2, ← Int.cast_det, h, Matrix.det_smul, Matrix.det_one, card_face_sphereFaces.1]
  norm_num

set_option maxRecDepth 100000 in
/-- On the triangulated sphere of dimension three with constant coefficients of rank one, the
Laplacian of degree three plus the projection on the cochain of the signs of the tetrahedra,
scaled by `5`, is `5` times the identity, of determinant `5 ^ 5`. -/
theorem det_laplacian_sphereFaces_three_add :
    ((laplacian sphereFaces (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) 3).submatrix
        (Equiv.prodUnique (Face sphereFaces 3) (Fin 1)).symm
        (Equiv.prodUnique (Face sphereFaces 3) (Fin 1)).symm +
      Matrix.of fun f f' : Face sphereFaces 3 => sphereSign ℝ f.1 * sphereSign ℝ f'.1).det =
        5 ^ 5 := by
  have h : (Matrix.of fun f f' : Face sphereFaces 3 =>
      laplacian sphereFaces (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℤ)) 3 (f, 0) (f', 0) +
        sphereSign ℤ f.1 * sphereSign ℤ f'.1) = (5 : ℤ) • 1 := by
    decide
  rw [laplacian_one_submatrix_eq]
  have h2 : (Matrix.of fun f f' : Face sphereFaces 3 =>
      ((laplacian sphereFaces (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℤ)) 3 (f, 0) (f', 0) :
        ℤ) : ℝ)) +
      Matrix.of (fun f f' : Face sphereFaces 3 => sphereSign ℝ f.1 * sphereSign ℝ f'.1) =
      (Matrix.of fun f f' : Face sphereFaces 3 =>
      laplacian sphereFaces (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℤ)) 3 (f, 0) (f', 0) +
        sphereSign ℤ f.1 * sphereSign ℤ f'.1).map (Int.cast : ℤ → ℝ) := by
    ext f f'
    simp [← sphereSign_intCast]
  rw [h2, ← Int.cast_det, h, Matrix.det_smul, Matrix.det_one, card_face_sphereFaces.2.2.2.1]
  norm_num

/-- On the triangulated sphere of dimension three with constant coefficients of rank `r` the
Laplacians of the degrees one and two have the determinant `(5 ^ 10) ^ r`. -/
theorem det_laplacian_sphereFaces :
    (laplacian sphereFaces (fun _ _ => (1 : Matrix (Fin r) (Fin r) ℝ)) 1).det = (5 ^ 10) ^ r ∧
      (laplacian sphereFaces (fun _ _ => (1 : Matrix (Fin r) (Fin r) ℝ)) 2).det =
        (5 ^ 10) ^ r := by
  obtain ⟨-, c1, c2, -, -⟩ := card_face_sphereFaces
  have h1 : (laplacian sphereFaces (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1).det =
      5 ^ 10 := by
    rw [laplacian_one_intCast, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
      laplacian_sphereFaces_eq_smul.1, Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_prod, c1, Fintype.card_fin]
    norm_num
  have h2 : (laplacian sphereFaces (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) 2).det =
      5 ^ 10 := by
    rw [laplacian_one_intCast, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
      laplacian_sphereFaces_eq_smul.2, Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_prod, c2, Fintype.card_fin]
    norm_num
  constructor
  · rw [laplacian_one_eq_kronecker, Matrix.det_kronecker, Matrix.det_submatrix_equiv_self, h1,
      Matrix.det_one, one_pow, mul_one, Fintype.card_fin]
  · rw [laplacian_one_eq_kronecker, Matrix.det_kronecker, Matrix.det_submatrix_equiv_self, h2,
      Matrix.det_one, one_pow, mul_one, Fintype.card_fin]

/-- The standard harmonic cochains of degree zero. -/
theorem sphereCochains_std_zero :
    sphereCochains (r := r) sphereFaces 1 ((5 : ℝ) • 1) 0 = scalarColumns r (fun _ => 1) := by
  ext p j
  change (1 : Matrix (Fin r) (Fin r) ℝ) p.2 j = if p.2 = j then 1 else 0
  rw [Matrix.one_apply]

/-- The standard harmonic cochains of degree three. -/
theorem sphereCochains_std_three :
    sphereCochains (r := r) sphereFaces 1 ((5 : ℝ) • 1) 3 =
      scalarColumns r (fun f => sphereSign ℝ f.1) := by
  ext p j
  change sphereSign ℝ p.1.1 / 5 * ((5 : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ)) p.2 j =
    if p.2 = j then sphereSign ℝ p.1.1 else 0
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> ring

/-- The Laplacians kill the standard harmonic cochains. -/
theorem laplacian_mul_sphereCochains_std (q : ℕ) :
    laplacian sphereFaces (fun _ _ => (1 : Matrix (Fin r) (Fin r) ℝ)) q *
      sphereCochains (r := r) sphereFaces 1 ((5 : ℝ) • 1) q = 0 := by
  match q with
  | 0 =>
    rw [sphereCochains_std_zero, laplacian_one_eq_kronecker]
    exact kronecker_one_mul_scalarColumns _ _ laplacian_sphereFaces_zero_mulVec
  | 1 =>
    ext p j
    exact Fin.elim0 j
  | 2 =>
    ext p j
    exact Fin.elim0 j
  | 3 =>
    rw [sphereCochains_std_three, laplacian_one_eq_kronecker]
    exact kronecker_one_mul_scalarColumns _ _ laplacian_sphereFaces_three_mulVec
  | q + 4 =>
    ext p j
    exact Fin.elim0 j

/-- The Gram determinants of the standard harmonic cochains of the degrees zero and three are
`5 ^ r`. -/
theorem det_transpose_mul_sphereCochains_std :
    ((sphereCochains (r := r) sphereFaces 1 ((5 : ℝ) • 1) 0)ᵀ *
        sphereCochains sphereFaces 1 ((5 : ℝ) • 1) 0).det = 5 ^ r ∧
      ((sphereCochains (r := r) sphereFaces 1 ((5 : ℝ) • 1) 3)ᵀ *
        sphereCochains sphereFaces 1 ((5 : ℝ) • 1) 3).det = 5 ^ r := by
  constructor
  · rw [sphereCochains_std_zero, scalarColumns_transpose_mul]
    have h : ∑ f : Face sphereFaces 0, (1 : ℝ) * 1 = 5 := by
      rw [Finset.sum_const, Finset.card_univ, card_face_sphereFaces.1]
      norm_num
    rw [h, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
  · rw [sphereCochains_std_three, scalarColumns_transpose_mul]
    have h : ∑ f : Face sphereFaces 3, sphereSign ℝ f.1 * sphereSign ℝ f.1 = 5 := by
      simp only [sphereSign_mul_self]
      rw [Finset.sum_const, Finset.card_univ, card_face_sphereFaces.2.2.2.1]
      norm_num
    rw [h, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]

/-- For the standard harmonic cochains of the degrees zero and three,
`det (Δ_q + Z_q Z_qᵀ) = (5 ^ 5) ^ r`. -/
theorem det_laplacian_add_sphereCochains_std :
    (laplacian sphereFaces (fun _ _ => (1 : Matrix (Fin r) (Fin r) ℝ)) 0 +
        sphereCochains sphereFaces 1 ((5 : ℝ) • 1) 0 *
          (sphereCochains sphereFaces 1 ((5 : ℝ) • 1) 0)ᵀ).det = (5 ^ 5) ^ r ∧
      (laplacian sphereFaces (fun _ _ => (1 : Matrix (Fin r) (Fin r) ℝ)) 3 +
        sphereCochains sphereFaces 1 ((5 : ℝ) • 1) 3 *
          (sphereCochains sphereFaces 1 ((5 : ℝ) • 1) 3)ᵀ).det = (5 ^ 5) ^ r := by
  constructor
  · rw [sphereCochains_std_zero, laplacian_one_eq_kronecker, det_kronecker_one_add_scalarColumns,
      det_laplacian_sphereFaces_zero_add]
  · rw [sphereCochains_std_three, laplacian_one_eq_kronecker,
      det_kronecker_one_add_scalarColumns, det_laplacian_sphereFaces_three_add]

/-- In the degrees one and two there are no harmonic cochains: `Z_q Z_qᵀ` is zero and the Gram
determinant is `1`. -/
theorem sphereCochains_mul_transpose_eq_zero (F : Finset (Finset (Fin 5)))
    (a b : Matrix (Fin r) (Fin r) ℝ) :
    sphereCochains F a b 1 * (sphereCochains F a b 1)ᵀ = 0 ∧
      sphereCochains F a b 2 * (sphereCochains F a b 2)ᵀ = 0 := by
  constructor
  · ext x y
    simp [Matrix.mul_apply]
  · ext x y
    simp [Matrix.mul_apply]

/-- For the standard harmonic cochains the determinants `det (Δ_q + Z_q Z_qᵀ)` do not vanish:
the standard harmonic cochains span the kernels of the Laplacians. -/
theorem det_laplacian_add_sphereCochains_std_ne_zero (q : ℕ) :
    (laplacian sphereFaces (fun _ _ => (1 : Matrix (Fin r) (Fin r) ℝ)) q +
      sphereCochains sphereFaces 1 ((5 : ℝ) • 1) q *
        (sphereCochains sphereFaces 1 ((5 : ℝ) • 1) q)ᵀ).det ≠ 0 := by
  match q with
  | 0 =>
    rw [det_laplacian_add_sphereCochains_std.1]
    positivity
  | 1 =>
    rw [(sphereCochains_mul_transpose_eq_zero _ _ _).1, add_zero, det_laplacian_sphereFaces.1]
    positivity
  | 2 =>
    rw [(sphereCochains_mul_transpose_eq_zero _ _ _).2, add_zero, det_laplacian_sphereFaces.2]
    positivity
  | 3 =>
    rw [det_laplacian_add_sphereCochains_std.2]
    positivity
  | q + 4 =>
    have := isEmpty_face_sphereFaces q
    rw [Matrix.det_isEmpty]
    exact one_ne_zero

/-- The Gram determinants of the standard harmonic cochains do not vanish. -/
theorem det_transpose_mul_sphereCochains_std_ne_zero (q : ℕ) :
    ((sphereCochains (r := r) sphereFaces 1 ((5 : ℝ) • 1) q)ᵀ *
      sphereCochains sphereFaces 1 ((5 : ℝ) • 1) q).det ≠ 0 := by
  match q with
  | 0 =>
    rw [det_transpose_mul_sphereCochains_std.1]
    positivity
  | 1 =>
    rw [@Matrix.det_isEmpty _ _ _ _ _ (show IsEmpty (Fin 0) from inferInstance) _]
    exact one_ne_zero
  | 2 =>
    rw [@Matrix.det_isEmpty _ _ _ _ _ (show IsEmpty (Fin 0) from inferInstance) _]
    exact one_ne_zero
  | 3 =>
    rw [det_transpose_mul_sphereCochains_std.2]
    positivity
  | q + 4 =>
    rw [@Matrix.det_isEmpty _ _ _ _ _ (show IsEmpty (Fin 0) from inferInstance) _]
    exact one_ne_zero

/-- The torsion of the triangulated sphere of dimension three with constant coefficients of
rank `r`, for the standard harmonic cochains, is `5 ^ r`. -/
theorem value_sphereCochains_std :
    value sphereFaces (fun _ _ => (1 : Matrix (Fin r) (Fin r) ℝ))
      (sphereCochains sphereFaces 1 ((5 : ℝ) • 1)) = 5 ^ r := by
  have e0 : exponent 0 = 0 := by decide
  have e1 : exponent 1 = 1 := by decide
  have e2 : exponent 2 = -2 := by decide
  have e3 : exponent 3 = 3 := by decide
  have : IsEmpty (Face sphereFaces 4) := isEmpty_face_sphereFaces 0
  have g1 : ((sphereCochains (r := r) sphereFaces 1 ((5 : ℝ) • 1) 1)ᵀ *
      sphereCochains sphereFaces 1 ((5 : ℝ) • 1) 1).det = 1 :=
    @Matrix.det_isEmpty _ _ _ _ _ (show IsEmpty (Fin 0) from inferInstance) _
  have g2 : ((sphereCochains (r := r) sphereFaces 1 ((5 : ℝ) • 1) 2)ᵀ *
      sphereCochains sphereFaces 1 ((5 : ℝ) • 1) 2).det = 1 :=
    @Matrix.det_isEmpty _ _ _ _ _ (show IsEmpty (Fin 0) from inferInstance) _
  have g4 : ((sphereCochains (r := r) sphereFaces 1 ((5 : ℝ) • 1) 4)ᵀ *
      sphereCochains sphereFaces 1 ((5 : ℝ) • 1) 4).det = 1 :=
    @Matrix.det_isEmpty _ _ _ _ _ (show IsEmpty (Fin 0) from inferInstance) _
  have d4 : (laplacian sphereFaces (fun _ _ => (1 : Matrix (Fin r) (Fin r) ℝ)) 4 +
      sphereCochains sphereFaces 1 ((5 : ℝ) • 1) 4 *
        (sphereCochains sphereFaces 1 ((5 : ℝ) • 1) 4)ᵀ).det = 1 :=
    Matrix.det_isEmpty
  unfold value
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_succ, Finset.prod_range_one,
    (sphereCochains_mul_transpose_eq_zero _ _ _).1, (sphereCochains_mul_transpose_eq_zero _ _ _).2,
    add_zero, add_zero, det_laplacian_sphereFaces.1, det_laplacian_sphereFaces.2,
    det_laplacian_add_sphereCochains_std.1, det_laplacian_add_sphereCochains_std.2,
    det_transpose_mul_sphereCochains_std.1, det_transpose_mul_sphereCochains_std.2, g1, g2, g4,
    d4, e0, e1, e2, e3]
  have hx : (0 : ℝ) < 5 ^ r := by positivity
  have h5 : ((5 : ℝ) ^ 5) ^ r = (5 ^ r) ^ (5 : ℝ) := by
    rw [Real.rpow_ofNat, ← pow_mul, mul_comm, pow_mul]
  have h10 : ((5 : ℝ) ^ 10) ^ r = (5 ^ r) ^ (10 : ℝ) := by
    rw [Real.rpow_ofNat, ← pow_mul, mul_comm, pow_mul]
  rw [h5, h10, ← Real.rpow_mul hx.le, ← Real.rpow_mul hx.le, ← Real.rpow_mul hx.le,
    ← Real.rpow_mul hx.le]
  simp only [Int.cast_zero, zero_div, mul_zero, Real.rpow_zero, one_mul, Int.cast_one,
    Real.one_rpow, mul_one]
  simp only [← Real.rpow_add hx]
  conv_rhs => rw [← Real.rpow_one (5 ^ r)]
  congr 1
  norm_num

/-- **The torsion of the triangulated sphere of dimension three with constant coefficients.**
For the harmonic cochains with invertible matrices of coefficients `a` in degree zero and `b` in
degree three, the torsion is `|det b| / |det a|`.  The set `F` of faces is given up to equality,
so that the statement applies to the faces of a triangulation. -/
theorem value_sphereCochains {F : Finset (Finset (Fin 5))} (hF : F = sphereFaces)
    (a b : Matrix (Fin r) (Fin r) ℝ) (ha : a.det ≠ 0) (hb : b.det ≠ 0) :
    value F (fun _ _ => (1 : Matrix (Fin r) (Fin r) ℝ)) (sphereCochains F a b) =
      |b.det| / |a.det| := by
  subst hF
  have h5 : ((5 : ℝ)⁻¹ • b).det = (5 ^ r)⁻¹ * b.det := by
    rw [Matrix.det_smul, Fintype.card_fin, inv_pow]
  have hP : ∀ q, (sphereBasisChange a b q).det ≠ 0 := by
    intro q
    match q with
    | 0 => exact ha
    | 1 =>
      change (1 : Matrix (Fin 0) (Fin 0) ℝ).det ≠ 0
      rw [Matrix.det_one]
      exact one_ne_zero
    | 2 =>
      change (1 : Matrix (Fin 0) (Fin 0) ℝ).det ≠ 0
      rw [Matrix.det_one]
      exact one_ne_zero
    | 3 =>
      change ((5 : ℝ)⁻¹ • b).det ≠ 0
      rw [h5]
      exact mul_ne_zero (inv_ne_zero (by positivity)) hb
    | q + 4 =>
      change (1 : Matrix (Fin 0) (Fin 0) ℝ).det ≠ 0
      rw [Matrix.det_one]
      exact one_ne_zero
  rw [sphereCochains_eq_mul, value_mul _ _ _ _ laplacian_mul_sphereCochains_std
    det_transpose_mul_sphereCochains_std_ne_zero hP, value_sphereCochains_std,
    Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_succ, Finset.prod_range_one]
  change 5 ^ r * (|a.det| ^ ((-1 : ℤ) ^ (0 + 1)) *
    |(1 : Matrix (Fin 0) (Fin 0) ℝ).det| ^ ((-1 : ℤ) ^ (1 + 1)) *
    |(1 : Matrix (Fin 0) (Fin 0) ℝ).det| ^ ((-1 : ℤ) ^ (2 + 1)) *
    |((5 : ℝ)⁻¹ • b).det| ^ ((-1 : ℤ) ^ (3 + 1)) *
    |(1 : Matrix (Fin 0) (Fin 0) ℝ).det| ^ ((-1 : ℤ) ^ (4 + 1))) = _
  rw [Matrix.det_one, h5, abs_mul, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < 5 ^ r)]
  have h1 : |a.det| ≠ 0 := abs_ne_zero.2 ha
  norm_num
  field_simp

/-- For the harmonic cochains with invertible matrices of coefficients `a` and `b`, the
determinants in the torsion do not vanish: the cochains are independent and span the kernels of
the Laplacians. -/
theorem det_sphereCochains_ne_zero {F : Finset (Finset (Fin 5))} (hF : F = sphereFaces)
    (a b : Matrix (Fin r) (Fin r) ℝ) (ha : a.det ≠ 0) (hb : b.det ≠ 0) (q : ℕ) :
    (laplacian F (fun _ _ => (1 : Matrix (Fin r) (Fin r) ℝ)) q +
        sphereCochains F a b q * (sphereCochains F a b q)ᵀ).det ≠ 0 ∧
      ((sphereCochains F a b q)ᵀ * sphereCochains F a b q).det ≠ 0 := by
  subst hF
  have hP : (sphereBasisChange a b q).det ≠ 0 := by
    match q with
    | 0 => exact ha
    | 1 =>
      change (1 : Matrix (Fin 0) (Fin 0) ℝ).det ≠ 0
      rw [Matrix.det_one]
      exact one_ne_zero
    | 2 =>
      change (1 : Matrix (Fin 0) (Fin 0) ℝ).det ≠ 0
      rw [Matrix.det_one]
      exact one_ne_zero
    | 3 =>
      change ((5 : ℝ)⁻¹ • b).det ≠ 0
      rw [Matrix.det_smul]
      exact mul_ne_zero (by positivity) hb
    | q + 4 =>
      change (1 : Matrix (Fin 0) (Fin 0) ℝ).det ≠ 0
      rw [Matrix.det_one]
      exact one_ne_zero
  have e : sphereCochains sphereFaces a b q =
      sphereCochains sphereFaces 1 ((5 : ℝ) • 1) q * sphereBasisChange a b q :=
    congrFun (sphereCochains_eq_mul sphereFaces a b) q
  rw [e]
  refine ⟨?_, ?_⟩
  · rw [det_add_mul_mul_transpose _ _ _ (laplacian_mul_sphereCochains_std q)
      (det_transpose_mul_sphereCochains_std_ne_zero q)]
    exact mul_ne_zero (det_laplacian_add_sphereCochains_std_ne_zero q) (pow_ne_zero 2 hP)
  · rw [Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (sphereCochains sphereFaces 1 ((5 : ℝ) • 1) q)ᵀ, Matrix.det_mul,
      Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero hP (mul_ne_zero (det_transpose_mul_sphereCochains_std_ne_zero q) hP)

/-- A matrix of real cochains on which the Laplacian vanishes consists of cocycles that are
orthogonal to the coboundaries: every coboundary matrix out of its degree and the transpose of
every coboundary matrix into its degree vanish on it. -/
theorem coboundary_mul_eq_zero_of_laplacian_mul_eq_zero {N k : ℕ} (F : Finset (Finset (Fin N)))
    (g : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) ℝ) (q : ℕ)
    (Z : Matrix (Face F q × Fin r) (Fin k) ℝ) (hZ : laplacian F g q * Z = 0) (p : ℕ) :
    coboundary F g p q * Z = 0 ∧ (coboundary F g q p)ᵀ * Z = 0 := by
  have key : ∀ j, coboundary F g (q + 1) q *ᵥ (fun x => Z x j) = 0 ∧
      (coboundary F g q (q - 1))ᵀ *ᵥ (fun x => Z x j) = 0 := by
    intro j
    refine Torsion.mulVec_eq_zero_of_laplacian_mulVec_eq_zero _ _ _ ?_
    funext x
    exact congrFun (congrFun hZ x) j
  constructor
  · by_cases hp : p = q + 1
    · subst hp
      ext x j
      exact congrFun (key j).1 x
    · rw [coboundary_eq_zero_of_ne _ _ hp, Matrix.zero_mul]
  · by_cases hp : q = p + 1
    · subst hp
      ext x j
      exact congrFun (key j).2 x
    · rw [coboundary_eq_zero_of_ne _ _ hp, Matrix.transpose_zero, Matrix.zero_mul]

/-- The cochains `sphereCochains` are harmonic: they are cocycles, orthogonal to the
coboundaries. -/
theorem coboundary_mul_sphereCochains {F : Finset (Finset (Fin 5))} (hF : F = sphereFaces)
    (a b : Matrix (Fin r) (Fin r) ℝ) (p q : ℕ) :
    coboundary F (fun _ _ => (1 : Matrix (Fin r) (Fin r) ℝ)) p q * sphereCochains F a b q = 0 ∧
      (coboundary F (fun _ _ => (1 : Matrix (Fin r) (Fin r) ℝ)) q p)ᵀ * sphereCochains F a b q =
        0 := by
  subst hF
  refine coboundary_mul_eq_zero_of_laplacian_mul_eq_zero _ _ q _ ?_ p
  rw [congrFun (sphereCochains_eq_mul sphereFaces a b) q, ← Matrix.mul_assoc,
    laplacian_mul_sphereCochains_std, Matrix.zero_mul]

end IsReidemeisterTorsion

end Gauge
