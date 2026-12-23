/-
The torsion of the triangulated circle with constant coefficients.
-/
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Harmonic
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Value

/-!
# The torsion of the triangulated circle with constant coefficients

On the boundary of a triangle, with constant coefficients of rank `r`, the cohomology has rank
`r` in the degrees zero and one.  The harmonic cochains of degree zero are the constant ones,
with a matrix `a` of coefficients; those of degree one take a matrix `c` on the edges `{0, 1}`
and `{1, 2}` and `-c` on the edge `{0, 2}`.  The torsion `Gauge.IsReidemeisterTorsion.value` of
these bases is `3 ^ r * |det c| / |det a|`: it is `|det b| / |det a|` for the cocycles of degree
one whose values around the circle add up to the columns of `b`.
-/

namespace Gauge

open scoped Matrix Kronecker

namespace IsReidemeisterTorsion

variable {N r : ℕ} {R : Type*} [CommRing R]

/-- With constant coefficients of rank `r` the coboundary is the Kronecker product of the
coboundary with coefficients of rank one and the identity matrix of size `r`. -/
theorem coboundary_one_eq_kronecker (F : Finset (Finset (Fin N))) (p q : ℕ) :
    coboundary F (fun _ _ => (1 : Matrix (Fin r) (Fin r) R)) p q =
      ((coboundary F (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) R)) p q).submatrix
          (Equiv.prodUnique (Face F p) (Fin 1)).symm
          (Equiv.prodUnique (Face F q) (Fin 1)).symm) ⊗ₖ
        (1 : Matrix (Fin r) (Fin r) R) := by
  ext x y
  obtain ⟨a, i⟩ := x
  obtain ⟨b, j⟩ := y
  rw [Matrix.kronecker_apply, Matrix.submatrix_apply]
  unfold coboundary
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : b.1 = a.1.erase v
  · rw [if_pos h, if_pos (by exact h)]
    change (-1) ^ (a.1.filter (· < v)).card * (1 : Matrix (Fin r) (Fin r) R) i j =
      (-1) ^ (a.1.filter (· < v)).card * (1 : Matrix (Fin 1) (Fin 1) R) 0 0 *
        (1 : Matrix (Fin r) (Fin r) R) i j
    rw [Matrix.one_apply_eq, mul_one]
  · rw [if_neg h, if_neg (by exact h), zero_mul]

/-- With constant coefficients of rank `r` the Laplacian is the Kronecker product of the
Laplacian with coefficients of rank one and the identity matrix of size `r`. -/
theorem laplacian_one_eq_kronecker (F : Finset (Finset (Fin N))) (q : ℕ) :
    laplacian F (fun _ _ => (1 : Matrix (Fin r) (Fin r) R)) q =
      ((laplacian F (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) R)) q).submatrix
          (Equiv.prodUnique (Face F q) (Fin 1)).symm
          (Equiv.prodUnique (Face F q) (Fin 1)).symm) ⊗ₖ
        (1 : Matrix (Fin r) (Fin r) R) := by
  unfold laplacian
  rw [coboundary_one_eq_kronecker F (q + 1) q, coboundary_one_eq_kronecker F q (q - 1)]
  simp only [← Matrix.kroneckerMap_transpose, Matrix.transpose_one, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, ← Matrix.add_kronecker, Matrix.transpose_submatrix,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_add]
  rfl

/-- The Laplacian with constant real coefficients of rank one is the Laplacian with integer
coefficients, read over the real numbers. -/
theorem laplacian_one_intCast (F : Finset (Finset (Fin N))) (q : ℕ) :
    laplacian F (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) q =
      (laplacian F (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℤ)) q).map (Int.castRingHom ℝ) := by
  rw [← laplacian_map]
  simp

section Columns

variable {Φ : Type*}

/-- The matrix of the cochains with constant coefficients of rank `r` obtained from a cochain
`z` with coefficients of rank one, one for each vector of the standard basis: the entry at a
face `f` with the coefficient index `i`, in the column `j`, is `z f` if `i = j` and zero
otherwise. -/
def scalarColumns (r : ℕ) (z : Φ → ℝ) : Matrix (Φ × Fin r) (Fin r) ℝ :=
  Matrix.of fun p j => if p.2 = j then z p.1 else 0

/-- The matrix `Z Zᵀ` of the cochains `scalarColumns r z` is the Kronecker product of the matrix
with the entries `z f * z f'` and the identity matrix of size `r`. -/
theorem scalarColumns_mul_transpose (z : Φ → ℝ) :
    scalarColumns r z * (scalarColumns r z)ᵀ =
      (Matrix.of fun f f' => z f * z f') ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ) := by
  ext x y
  obtain ⟨f, i⟩ := x
  obtain ⟨f', i'⟩ := y
  simp only [scalarColumns, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.kronecker_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single i]
  · by_cases h : i = i'
    · simp [h]
    · simp [h, Ne.symm h]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

/-- The Gram matrix `Zᵀ Z` of the cochains `scalarColumns r z` is the identity matrix of size `r`
times the sum of the squares of the values of `z`. -/
theorem scalarColumns_transpose_mul [Fintype Φ] (z : Φ → ℝ) :
    (scalarColumns r z)ᵀ * scalarColumns r z =
      (∑ f, z f * z f) • (1 : Matrix (Fin r) (Fin r) ℝ) := by
  ext j j'
  simp only [scalarColumns, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.smul_apply, Matrix.one_apply, Fintype.sum_prod_type, smul_eq_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_eq_single j]
  · by_cases h : j = j'
    · simp [h]
    · simp [h]
  · intro i _ hi
    simp [hi]
  · simp

/-- If a matrix `L` kills the cochain `z`, its Kronecker product with the identity matrix of size
`r` kills the cochains `scalarColumns r z`. -/
theorem kronecker_one_mul_scalarColumns {Ψ : Type*} [Fintype Φ] (L : Matrix Ψ Φ ℝ)
    (z : Φ → ℝ) (h : L.mulVec z = 0) :
    (L ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ)) * scalarColumns r z = 0 := by
  ext x j
  obtain ⟨f, i⟩ := x
  simp only [scalarColumns, Matrix.mul_apply, Matrix.kronecker_apply, Matrix.of_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Matrix.zero_apply]
  have h1 : ∀ f' : Φ, ∑ i' : Fin r, L f f' * (if i = i' then 1 else 0) *
      (if i' = j then z f' else 0) = if i = j then L f f' * z f' else 0 := by
    intro f'
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · simp [hij]
      · simp [hij]
    · intro i' _ hi'
      simp [Ne.symm hi']
    · simp
  simp only [h1]
  by_cases hij : i = j
  · simp only [hij, if_true]
    exact congrFun h f
  · simp [hij]

/-- The determinant of `L ⊗ 1 + Z Zᵀ`, for the cochains `Z = scalarColumns r z`, is the `r`-th
power of the determinant of the matrix with the entries `L f f' + z f * z f'`. -/
theorem det_kronecker_one_add_scalarColumns [Fintype Φ] [DecidableEq Φ] (L : Matrix Φ Φ ℝ)
    (z : Φ → ℝ) :
    (L ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ) + scalarColumns r z * (scalarColumns r z)ᵀ).det =
      (L + Matrix.of fun f f' => z f * z f').det ^ r := by
  rw [scalarColumns_mul_transpose, ← Matrix.add_kronecker, Matrix.det_kronecker]
  simp

end Columns

/-- The ranks of the cohomology of the circle with constant coefficients of rank `r`: `r` in the
degrees zero and one, and zero above. -/
abbrev circleBetti (r : ℕ) : ℕ → ℕ
  | 0 => r
  | 1 => r
  | _ + 2 => 0

/-- The matrices of the harmonic cochains of the triangulated circle with constant coefficients
of rank `r`: in degree zero the constant cochains with the coefficients `a i j`, in degree one the
cochains with the coefficients `c i j` at the edges `{0, 1}` and `{1, 2}` and `-c i j` at the
edge `{0, 2}`, and no cochain above.  The sign at the edge `{0, 2}` is that of its orientation
from `0` to `2`, against the way round the circle through `0`, `1`, `2`. -/
def circleCochains (F : Finset (Finset (Fin 3))) (a c : Matrix (Fin r) (Fin r) ℝ) :
    ∀ q, Matrix (Face F q × Fin r) (Fin (circleBetti r q)) ℝ
  | 0 => fun p j => a p.2 j
  | 1 => fun p j => (if p.1.1 = {0, 2} then -1 else 1) * c p.2 j
  | _ + 2 => 0

/-- The matrices `a` and `c`, in the degrees zero and one, as a family of square matrices of the
sizes `circleBetti r q`, with the identity matrix above. -/
def circleBasisChange (a c : Matrix (Fin r) (Fin r) ℝ) :
    ∀ q, Matrix (Fin (circleBetti r q)) (Fin (circleBetti r q)) ℝ
  | 0 => a
  | 1 => c
  | _ + 2 => 1

/-- The cochains with the coefficients `a` and `c` are the standard ones, with the identity
matrices as coefficients, multiplied by `a` and `c`. -/
theorem circleCochains_eq_mul (F : Finset (Finset (Fin 3))) (a c : Matrix (Fin r) (Fin r) ℝ) :
    circleCochains F a c = fun q => circleCochains F 1 1 q * circleBasisChange a c q := by
  funext q
  match q with
  | 0 =>
    ext p j
    change a p.2 j = ∑ l : Fin r, (1 : Matrix (Fin r) (Fin r) ℝ) p.2 l * a l j
    simp [Matrix.one_apply]
  | 1 =>
    ext p j
    change (if p.1.1 = {0, 2} then -1 else 1) * c p.2 j =
      ∑ l : Fin r,
        (if p.1.1 = {0, 2} then -1 else 1) * (1 : Matrix (Fin r) (Fin r) ℝ) p.2 l * c l j
    simp [Matrix.one_apply]
  | q + 2 =>
    ext p j
    exact Fin.elim0 j

/-- A sum over the faces of dimension `q` is a sum over the sets of `q + 1` vertices that are
faces. -/
theorem sum_face {N : ℕ} (F : Finset (Finset (Fin N))) (q : ℕ) (φ : Face F q → ℝ) :
    ∑ f, φ f = ∑ s ∈ F.filter (fun s => s.card = q + 1),
      if hs : s ∈ F ∧ s.card = q + 1 then φ ⟨s, hs⟩ else 0 := by
  rw [Finset.sum_subtype (F.filter fun s => s.card = q + 1)
    (p := fun s => s ∈ F ∧ s.card = q + 1) (fun s => Finset.mem_filter)
    (fun s => if hs : s ∈ F ∧ s.card = q + 1 then φ ⟨s, hs⟩ else 0)]
  exact Finset.sum_congr rfl fun f _ => by rw [dif_pos f.2]; rfl

/-- A sum over the vertices of the triangulated circle. -/
theorem sum_face_circleFaces_zero (φ : Face circleFaces 0 → ℝ)
    (h0 : ({0} : Finset (Fin 3)) ∈ circleFaces ∧ ({0} : Finset (Fin 3)).card = 0 + 1)
    (h1 : ({1} : Finset (Fin 3)) ∈ circleFaces ∧ ({1} : Finset (Fin 3)).card = 0 + 1)
    (h2 : ({2} : Finset (Fin 3)) ∈ circleFaces ∧ ({2} : Finset (Fin 3)).card = 0 + 1) :
    ∑ f, φ f = φ ⟨{0}, h0⟩ + φ ⟨{1}, h1⟩ + φ ⟨{2}, h2⟩ := by
  have h : circleFaces.filter (fun s => s.card = 0 + 1) = {{0}, {1}, {2}} := by decide
  rw [sum_face, h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, dif_pos h0, dif_pos h1, dif_pos h2]
  ring

/-- A sum over the edges of the triangulated circle. -/
theorem sum_face_circleFaces_one (φ : Face circleFaces 1 → ℝ)
    (h01 : ({0, 1} : Finset (Fin 3)) ∈ circleFaces ∧ ({0, 1} : Finset (Fin 3)).card = 1 + 1)
    (h12 : ({1, 2} : Finset (Fin 3)) ∈ circleFaces ∧ ({1, 2} : Finset (Fin 3)).card = 1 + 1)
    (h02 : ({0, 2} : Finset (Fin 3)) ∈ circleFaces ∧ ({0, 2} : Finset (Fin 3)).card = 1 + 1) :
    ∑ f, φ f = φ ⟨{0, 1}, h01⟩ + φ ⟨{1, 2}, h12⟩ + φ ⟨{0, 2}, h02⟩ := by
  have h : circleFaces.filter (fun s => s.card = 1 + 1) = {{0, 1}, {1, 2}, {0, 2}} := by decide
  rw [sum_face, h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, dif_pos h01, dif_pos h12, dif_pos h02]
  ring

/-- The sign of an edge of the triangulated circle: `-1` for the edge `{0, 2}`, which is oriented
against the way round the circle through `0`, `1`, `2`, and `1` for the two other edges. -/
def circleSign (R : Type*) [CommRing R] (f : Face circleFaces 1) : R :=
  if f.1 = {0, 2} then -1 else 1

/-- The sign of an edge, read over the real numbers. -/
theorem circleSign_intCast (f : Face circleFaces 1) :
    ((circleSign ℤ f : ℤ) : ℝ) = circleSign ℝ f := by
  unfold circleSign
  split_ifs <;> simp

/-- The square of the sign of an edge is `1`. -/
theorem circleSign_mul_self (f : Face circleFaces 1) : circleSign ℝ f * circleSign ℝ f = 1 := by
  unfold circleSign
  split_ifs <;> simp

/-- The Laplacian with constant real coefficients of rank one, as a matrix indexed by the faces:
its entries are those of the Laplacian with integer coefficients. -/
theorem laplacian_one_submatrix_eq (F : Finset (Finset (Fin N))) (q : ℕ) :
    (laplacian F (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) q).submatrix
        (Equiv.prodUnique (Face F q) (Fin 1)).symm (Equiv.prodUnique (Face F q) (Fin 1)).symm =
      Matrix.of fun f f' =>
        ((laplacian F (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℤ)) q (f, 0) (f', 0) : ℤ) : ℝ) := by
  rw [laplacian_one_intCast]
  rfl

/-- On the triangulated circle the Laplacian of degree zero with constant coefficients kills the
constant cochain. -/
theorem laplacian_circleFaces_zero_mulVec :
    ((laplacian circleFaces (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0).submatrix
        (Equiv.prodUnique (Face circleFaces 0) (Fin 1)).symm
        (Equiv.prodUnique (Face circleFaces 0) (Fin 1)).symm).mulVec (fun _ => 1) = 0 := by
  have h : ∀ f : Face circleFaces 0, ∑ f' : Face circleFaces 0,
      laplacian circleFaces (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℤ)) 0 (f, 0) (f', 0) = 0 := by
    decide
  rw [laplacian_one_submatrix_eq]
  funext f
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, mul_one, Pi.zero_apply]
  exact_mod_cast h f

/-- On the triangulated circle the Laplacian of degree one with constant coefficients kills the
cochain of the signs of the edges. -/
theorem laplacian_circleFaces_one_mulVec :
    ((laplacian circleFaces (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1).submatrix
        (Equiv.prodUnique (Face circleFaces 1) (Fin 1)).symm
        (Equiv.prodUnique (Face circleFaces 1) (Fin 1)).symm).mulVec (circleSign ℝ) = 0 := by
  have h : ∀ f : Face circleFaces 1, ∑ f' : Face circleFaces 1,
      laplacian circleFaces (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℤ)) 1 (f, 0) (f', 0) *
        circleSign ℤ f' = 0 := by
    decide
  rw [laplacian_one_submatrix_eq]
  funext f
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, ← circleSign_intCast]
  exact_mod_cast h f

/-- On the triangulated circle with constant coefficients of rank one, the Laplacian of degree one
plus the projection on the cochain of the signs of the edges, scaled by `3`, has the determinant
`27`: the eigenvalues are `3`, `3` and `3`. -/
theorem det_laplacian_circleFaces_one_add :
    ((laplacian circleFaces (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1).submatrix
        (Equiv.prodUnique (Face circleFaces 1) (Fin 1)).symm
        (Equiv.prodUnique (Face circleFaces 1) (Fin 1)).symm +
      Matrix.of fun f f' => circleSign ℝ f * circleSign ℝ f').det = 27 := by
  have h : (Matrix.of fun f f' : Face circleFaces 1 =>
      laplacian circleFaces (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℤ)) 1 (f, 0) (f', 0) +
        circleSign ℤ f * circleSign ℤ f').det = 27 := by
    decide
  rw [laplacian_one_submatrix_eq]
  have h2 : (Matrix.of fun f f' : Face circleFaces 1 =>
      ((laplacian circleFaces (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℤ)) 1 (f, 0) (f', 0) :
        ℤ) : ℝ)) +
      Matrix.of (fun f f' => circleSign ℝ f * circleSign ℝ f') =
      (Matrix.of fun f f' : Face circleFaces 1 =>
      laplacian circleFaces (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℤ)) 1 (f, 0) (f', 0) +
        circleSign ℤ f * circleSign ℤ f').map (Int.cast : ℤ → ℝ) := by
    ext f f'
    simp [← circleSign_intCast]
  rw [h2, ← Int.cast_det, h]
  norm_num

/-- On the triangulated circle with constant coefficients of rank one, the Laplacian of degree
zero plus the projection on the constant cochain, scaled by `3`, has the determinant `27`: it is
three times the identity. -/
theorem det_laplacian_circleFaces_zero_add :
    ((laplacian circleFaces (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0).submatrix
        (Equiv.prodUnique (Face circleFaces 0) (Fin 1)).symm
        (Equiv.prodUnique (Face circleFaces 0) (Fin 1)).symm +
      Matrix.of fun _ _ => (1 : ℝ) * 1).det = 27 := by
  have h : (Matrix.of fun f f' : Face circleFaces 0 =>
      laplacian circleFaces (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℤ)) 0 (f, 0) (f', 0) +
        1 * 1).det = 27 := by
    decide
  rw [laplacian_one_submatrix_eq]
  have h2 : (Matrix.of fun f f' : Face circleFaces 0 =>
      ((laplacian circleFaces (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℤ)) 0 (f, 0) (f', 0) :
        ℤ) : ℝ)) +
      Matrix.of (fun _ _ => (1 : ℝ) * 1) =
      (Matrix.of fun f f' : Face circleFaces 0 =>
      laplacian circleFaces (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℤ)) 0 (f, 0) (f', 0) +
        1 * 1).map (Int.cast : ℤ → ℝ) := by
    ext f f'
    simp
  rw [h2, ← Int.cast_det, h]
  norm_num

/-- The standard harmonic cochains of degree zero. -/
theorem circleCochains_one_zero :
    circleCochains (r := r) circleFaces 1 1 0 = scalarColumns r (fun _ => 1) := by
  ext p j
  change (1 : Matrix (Fin r) (Fin r) ℝ) p.2 j = if p.2 = j then 1 else 0
  rw [Matrix.one_apply]

/-- The standard harmonic cochains of degree one. -/
theorem circleCochains_one_one :
    circleCochains (r := r) circleFaces 1 1 1 = scalarColumns r (circleSign ℝ) := by
  ext p j
  change (if p.1.1 = {0, 2} then -1 else 1) * (1 : Matrix (Fin r) (Fin r) ℝ) p.2 j =
    if p.2 = j then (if p.1.1 = {0, 2} then -1 else 1) else 0
  rw [Matrix.one_apply]
  split_ifs <;> simp

/-- The Laplacians kill the standard harmonic cochains. -/
theorem laplacian_mul_circleCochains_one (q : ℕ) :
    laplacian circleFaces (fun _ _ => (1 : Matrix (Fin r) (Fin r) ℝ)) q *
      circleCochains (r := r) circleFaces 1 1 q = 0 := by
  match q with
  | 0 =>
    rw [circleCochains_one_zero, laplacian_one_eq_kronecker]
    exact kronecker_one_mul_scalarColumns _ _ laplacian_circleFaces_zero_mulVec
  | 1 =>
    rw [circleCochains_one_one, laplacian_one_eq_kronecker]
    exact kronecker_one_mul_scalarColumns _ _ laplacian_circleFaces_one_mulVec
  | q + 2 =>
    ext p j
    exact Fin.elim0 j

/-- The Gram determinant of the standard harmonic cochains of degree zero is `3 ^ r`. -/
theorem det_transpose_mul_circleCochains_one_zero :
    ((circleCochains (r := r) circleFaces 1 1 0)ᵀ * circleCochains circleFaces 1 1 0).det =
      3 ^ r := by
  rw [circleCochains_one_zero, scalarColumns_transpose_mul]
  have h : ∑ f : Face circleFaces 0, (1 : ℝ) * 1 = 3 := by
    rw [Finset.sum_const, Finset.card_univ, card_face_circleFaces_zero]
    norm_num
  rw [h, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]

/-- The Gram determinant of the standard harmonic cochains of degree one is `3 ^ r`. -/
theorem det_transpose_mul_circleCochains_one_one :
    ((circleCochains (r := r) circleFaces 1 1 1)ᵀ * circleCochains circleFaces 1 1 1).det =
      3 ^ r := by
  rw [circleCochains_one_one, scalarColumns_transpose_mul]
  have h : ∑ f : Face circleFaces 1, circleSign ℝ f * circleSign ℝ f = 3 := by
    simp only [circleSign_mul_self]
    rw [Finset.sum_const, Finset.card_univ, card_face_circleFaces_one]
    norm_num
  rw [h, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]

/-- For the standard harmonic cochains of degree one, `det (Δ₁ + Z₁ Z₁ᵀ) = 27 ^ r`. -/
theorem det_laplacian_add_circleCochains_one_one :
    (laplacian circleFaces (fun _ _ => (1 : Matrix (Fin r) (Fin r) ℝ)) 1 +
      circleCochains circleFaces 1 1 1 * (circleCochains circleFaces 1 1 1)ᵀ).det = 27 ^ r := by
  rw [circleCochains_one_one, laplacian_one_eq_kronecker, det_kronecker_one_add_scalarColumns,
    det_laplacian_circleFaces_one_add]

/-- For the standard harmonic cochains of degree zero, `det (Δ₀ + Z₀ Z₀ᵀ) = 27 ^ r`. -/
theorem det_laplacian_add_circleCochains_one_zero :
    (laplacian circleFaces (fun _ _ => (1 : Matrix (Fin r) (Fin r) ℝ)) 0 +
      circleCochains circleFaces 1 1 0 * (circleCochains circleFaces 1 1 0)ᵀ).det = 27 ^ r := by
  rw [circleCochains_one_zero, laplacian_one_eq_kronecker, det_kronecker_one_add_scalarColumns,
    det_laplacian_circleFaces_zero_add]

/-- For the standard harmonic cochains the determinants `det (Δ_q + Z_q Z_qᵀ)` do not vanish:
the standard harmonic cochains span the kernels of the Laplacians. -/
theorem det_laplacian_add_circleCochains_one_ne_zero (q : ℕ) :
    (laplacian circleFaces (fun _ _ => (1 : Matrix (Fin r) (Fin r) ℝ)) q +
      circleCochains circleFaces 1 1 q * (circleCochains circleFaces 1 1 q)ᵀ).det ≠ 0 := by
  match q with
  | 0 =>
    rw [det_laplacian_add_circleCochains_one_zero]
    positivity
  | 1 =>
    rw [det_laplacian_add_circleCochains_one_one]
    positivity
  | q + 2 =>
    have : IsEmpty (Face circleFaces (q + 2)) := by
      rcases Nat.eq_zero_or_pos q with rfl | hq
      · exact Fintype.card_eq_zero_iff.1 card_face_circleFaces_two
      · exact isEmpty_face_of_le circleFaces (by omega)
    rw [Matrix.det_isEmpty]
    exact one_ne_zero

/-- The torsion of the triangulated circle with constant coefficients of rank `r`, for the
standard harmonic cochains, is `3 ^ r`. -/
theorem value_circleCochains_one :
    value circleFaces (fun _ _ => (1 : Matrix (Fin r) (Fin r) ℝ))
      (circleCochains circleFaces 1 1) = 3 ^ r := by
  have e0 : exponent 0 = 0 := by decide
  have e1 : exponent 1 = 1 := by decide
  have : IsEmpty (Face circleFaces 2) := Fintype.card_eq_zero_iff.1 card_face_circleFaces_two
  have h2 : ((circleCochains (r := r) circleFaces 1 1 2)ᵀ *
      circleCochains circleFaces 1 1 2).det = 1 :=
    @Matrix.det_isEmpty _ _ _ _ _ (show IsEmpty (Fin 0) from inferInstance) _
  have h3 : (laplacian circleFaces (fun _ _ => (1 : Matrix (Fin r) (Fin r) ℝ)) 2 +
      circleCochains circleFaces 1 1 2 * (circleCochains circleFaces 1 1 2)ᵀ).det = 1 :=
    Matrix.det_isEmpty
  unfold value
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one,
    det_transpose_mul_circleCochains_one_zero, det_transpose_mul_circleCochains_one_one,
    det_laplacian_add_circleCochains_one_one, h2, h3, e0, e1]
  have hx : (0 : ℝ) < 3 ^ r := by positivity
  have h27 : (27 : ℝ) ^ r = (3 ^ r) ^ (3 : ℝ) := by
    rw [Real.rpow_ofNat, ← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [h27, ← Real.rpow_mul hx.le]
  simp only [Int.cast_zero, zero_div, Real.rpow_zero, one_mul, Int.cast_one, Real.one_rpow,
    mul_one]
  have h4 : ((-1 : ℝ) ^ (0 + 1) - 0) / 2 = -(1 / 2) := by norm_num
  have h5 : ((-1 : ℝ) ^ (1 + 1) - 1) / 2 = 0 := by norm_num
  have h6 : (-(1 / 2) : ℝ) + 3 * (1 / 2) = 1 := by norm_num
  rw [h4, h5, Real.rpow_zero, mul_one, ← Real.rpow_add hx, h6, Real.rpow_one]

/-- The Gram determinants of the standard harmonic cochains do not vanish. -/
theorem det_transpose_mul_circleCochains_one_ne_zero (q : ℕ) :
    ((circleCochains (r := r) circleFaces 1 1 q)ᵀ * circleCochains circleFaces 1 1 q).det ≠
      0 := by
  match q with
  | 0 =>
    rw [det_transpose_mul_circleCochains_one_zero]
    positivity
  | 1 =>
    rw [det_transpose_mul_circleCochains_one_one]
    positivity
  | q + 2 =>
    rw [@Matrix.det_isEmpty _ _ _ _ _ (show IsEmpty (Fin 0) from inferInstance) _]
    exact one_ne_zero

/-- **The torsion of the triangulated circle with constant coefficients.**  For the harmonic
cochains with invertible matrices of coefficients `a` in degree zero and `c` in degree one, the
torsion is `3 ^ r * |det c| / |det a|`.  The set `F` of faces is given up to equality, so that
the statement applies to the faces of a triangulation. -/
theorem value_circleCochains {F : Finset (Finset (Fin 3))} (hF : F = circleFaces)
    (a c : Matrix (Fin r) (Fin r) ℝ) (ha : a.det ≠ 0) (hc : c.det ≠ 0) :
    value F (fun _ _ => (1 : Matrix (Fin r) (Fin r) ℝ)) (circleCochains F a c) =
      3 ^ r * |c.det| / |a.det| := by
  subst hF
  have hP : ∀ q, (circleBasisChange a c q).det ≠ 0 := by
    intro q
    match q with
    | 0 => exact ha
    | 1 => exact hc
    | q + 2 =>
      change (1 : Matrix (Fin 0) (Fin 0) ℝ).det ≠ 0
      rw [Matrix.det_one]
      exact one_ne_zero
  rw [circleCochains_eq_mul, value_mul _ _ _ _ laplacian_mul_circleCochains_one
    det_transpose_mul_circleCochains_one_ne_zero hP, value_circleCochains_one,
    Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
  change 3 ^ r * (|a.det| ^ ((-1 : ℤ) ^ (0 + 1)) * |c.det| ^ ((-1 : ℤ) ^ (1 + 1)) *
    |(1 : Matrix (Fin 0) (Fin 0) ℝ).det| ^ ((-1 : ℤ) ^ (2 + 1))) = _
  rw [Matrix.det_one]
  have h1 : |a.det| ≠ 0 := abs_ne_zero.2 ha
  norm_num
  field_simp

/-- For the harmonic cochains with invertible matrices of coefficients `a` and `c`, the
determinants in the torsion do not vanish: the cochains are independent and span the kernels of
the Laplacians. -/
theorem det_circleCochains_ne_zero {F : Finset (Finset (Fin 3))} (hF : F = circleFaces)
    (a c : Matrix (Fin r) (Fin r) ℝ) (ha : a.det ≠ 0) (hc : c.det ≠ 0) (q : ℕ) :
    (laplacian F (fun _ _ => (1 : Matrix (Fin r) (Fin r) ℝ)) q +
        circleCochains F a c q * (circleCochains F a c q)ᵀ).det ≠ 0 ∧
      ((circleCochains F a c q)ᵀ * circleCochains F a c q).det ≠ 0 := by
  subst hF
  have hP : (circleBasisChange a c q).det ≠ 0 := by
    match q with
    | 0 => exact ha
    | 1 => exact hc
    | q + 2 =>
      change (1 : Matrix (Fin 0) (Fin 0) ℝ).det ≠ 0
      rw [Matrix.det_one]
      exact one_ne_zero
  have e : circleCochains circleFaces a c q =
      circleCochains circleFaces 1 1 q * circleBasisChange a c q :=
    congrFun (circleCochains_eq_mul circleFaces a c) q
  rw [e]
  refine ⟨?_, ?_⟩
  · rw [det_add_mul_mul_transpose _ _ _ (laplacian_mul_circleCochains_one q)
      (det_transpose_mul_circleCochains_one_ne_zero q)]
    exact mul_ne_zero (det_laplacian_add_circleCochains_one_ne_zero q) (pow_ne_zero 2 hP)
  · rw [Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (circleCochains circleFaces 1 1 q)ᵀ, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose]
    exact mul_ne_zero hP (mul_ne_zero (det_transpose_mul_circleCochains_one_ne_zero q) hP)

/-- If the Gram determinant of the harmonic cochains of degree zero does not vanish, the matrix
`a` of their coefficients is invertible. -/
theorem det_ne_zero_of_circleCochains_zero {F : Finset (Finset (Fin 3))} (hF : F = circleFaces)
    (a c : Matrix (Fin r) (Fin r) ℝ)
    (h : ((circleCochains F a c 0)ᵀ * circleCochains F a c 0).det ≠ 0) : a.det ≠ 0 := by
  subst hF
  have e : circleCochains circleFaces a c 0 = circleCochains circleFaces 1 1 0 * a :=
    congrFun (circleCochains_eq_mul circleFaces a c) 0
  rw [e, Matrix.transpose_mul, Matrix.mul_assoc, Matrix.det_mul, Matrix.det_transpose] at h
  exact left_ne_zero_of_mul h

/-- If the Gram determinant of the harmonic cochains of degree one does not vanish, the matrix
`c` of their coefficients is invertible. -/
theorem det_ne_zero_of_circleCochains_one {F : Finset (Finset (Fin 3))} (hF : F = circleFaces)
    (a c : Matrix (Fin r) (Fin r) ℝ)
    (h : ((circleCochains F a c 1)ᵀ * circleCochains F a c 1).det ≠ 0) : c.det ≠ 0 := by
  subst hF
  have e : circleCochains circleFaces a c 1 = circleCochains circleFaces 1 1 1 * c :=
    congrFun (circleCochains_eq_mul circleFaces a c) 1
  rw [e, Matrix.transpose_mul, Matrix.mul_assoc, Matrix.det_mul, Matrix.det_transpose] at h
  exact left_ne_zero_of_mul h

/-- A family of matrices of cochains with the entries of `circleCochains F a c` in the degrees
zero and one is `circleCochains F a c`. -/
theorem eq_circleCochains {F : Finset (Finset (Fin 3))}
    (Z : ∀ q, Matrix (Face F q × Fin r) (Fin (circleBetti r q)) ℝ) (a c : Matrix (Fin r) (Fin r) ℝ)
    (h0 : ∀ (s : Finset (Fin 3)) (hs : s ∈ F ∧ s.card = 0 + 1) (i j : Fin r),
      Z 0 (⟨s, hs⟩, i) j = a i j)
    (h1 : ∀ (s : Finset (Fin 3)) (hs : s ∈ F ∧ s.card = 1 + 1) (i j : Fin r),
      Z 1 (⟨s, hs⟩, i) j = (if s = {0, 2} then -1 else 1) * c i j) :
    Z = circleCochains F a c := by
  funext q
  match q with
  | 0 =>
    ext p j
    exact h0 p.1.1 p.1.2 p.2 j
  | 1 =>
    ext p j
    exact h1 p.1.1 p.1.2 p.2 j
  | q + 2 =>
    ext p j
    exact Fin.elim0 j

/-- The coboundary with constant real coefficients of rank one is the coboundary with integer
coefficients, read over the real numbers. -/
theorem coboundary_one_intCast (F : Finset (Finset (Fin N))) (p q : ℕ) :
    coboundary F (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) p q =
      (coboundary F (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℤ)) p q).map (Int.castRingHom ℝ) := by
  rw [← coboundary_map]
  simp

/-- The entries of `dᵀ Z` for constant coefficients of rank `r`: a sum over the faces, with the
coefficients of the coboundary with integer coefficients of rank one. -/
theorem transpose_coboundary_one_mul_apply (F : Finset (Finset (Fin N))) (p q : ℕ) {k : ℕ}
    (Z : Matrix (Face F p × Fin r) (Fin k) ℝ) (v : Face F q) (i : Fin r) (j : Fin k) :
    ((coboundary F (fun _ _ => (1 : Matrix (Fin r) (Fin r) ℝ)) p q)ᵀ * Z) (v, i) j =
      ∑ f : Face F p,
        ((coboundary F (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℤ)) p q (f, 0) (v, 0) : ℤ) : ℝ) *
          Z (f, i) j := by
  rw [coboundary_one_eq_kronecker, coboundary_one_intCast]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.kronecker_apply,
    Matrix.submatrix_apply, Fintype.sum_prod_type, Matrix.one_apply]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl, mul_one]
    rfl
  · intro i' _ hi'
    rw [if_neg hi', mul_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- The coefficients of the coboundary of the triangulated circle with constant integer
coefficients of rank one: at the edge `{i, j}` with `i < j` the coboundary of a cochain `f` is
`f j - f i`. -/
theorem coboundary_circleFaces_one_zero
    (h01 : ({0, 1} : Finset (Fin 3)) ∈ circleFaces ∧ ({0, 1} : Finset (Fin 3)).card = 1 + 1)
    (h12 : ({1, 2} : Finset (Fin 3)) ∈ circleFaces ∧ ({1, 2} : Finset (Fin 3)).card = 1 + 1)
    (h02 : ({0, 2} : Finset (Fin 3)) ∈ circleFaces ∧ ({0, 2} : Finset (Fin 3)).card = 1 + 1)
    (h0 : ({0} : Finset (Fin 3)) ∈ circleFaces ∧ ({0} : Finset (Fin 3)).card = 0 + 1)
    (h1 : ({1} : Finset (Fin 3)) ∈ circleFaces ∧ ({1} : Finset (Fin 3)).card = 0 + 1) :
    coboundary circleFaces (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℤ)) 1 0
        (⟨{0, 1}, h01⟩, 0) (⟨{0}, h0⟩, 0) = -1 ∧
      coboundary circleFaces (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℤ)) 1 0
        (⟨{1, 2}, h12⟩, 0) (⟨{0}, h0⟩, 0) = 0 ∧
      coboundary circleFaces (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℤ)) 1 0
        (⟨{0, 2}, h02⟩, 0) (⟨{0}, h0⟩, 0) = -1 ∧
      coboundary circleFaces (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℤ)) 1 0
        (⟨{0, 1}, h01⟩, 0) (⟨{1}, h1⟩, 0) = 1 ∧
      coboundary circleFaces (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℤ)) 1 0
        (⟨{1, 2}, h12⟩, 0) (⟨{1}, h1⟩, 0) = -1 ∧
      coboundary circleFaces (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℤ)) 1 0
        (⟨{0, 2}, h02⟩, 0) (⟨{1}, h1⟩, 0) = 0 := by
  revert h01 h12 h02 h0 h1
  decide

/-- **The harmonic cochains of degree one.**  On the triangulated circle with constant
coefficients, a cochain of degree one that is orthogonal to the coboundaries has the same
coefficients at the edges `{0, 1}` and `{1, 2}`, and the opposite ones at the edge `{0, 2}`. -/
theorem eq_of_transpose_coboundary_mul_eq_zero {F : Finset (Finset (Fin 3))}
    (hF : F = circleFaces) {k : ℕ} (Z : Matrix (Face F 1 × Fin r) (Fin k) ℝ)
    (h : (coboundary F (fun _ _ => (1 : Matrix (Fin r) (Fin r) ℝ)) 1 0)ᵀ * Z = 0)
    (h01 : ({0, 1} : Finset (Fin 3)) ∈ F ∧ ({0, 1} : Finset (Fin 3)).card = 1 + 1)
    (h12 : ({1, 2} : Finset (Fin 3)) ∈ F ∧ ({1, 2} : Finset (Fin 3)).card = 1 + 1)
    (h02 : ({0, 2} : Finset (Fin 3)) ∈ F ∧ ({0, 2} : Finset (Fin 3)).card = 1 + 1)
    (i : Fin r) (j : Fin k) :
    Z (⟨{1, 2}, h12⟩, i) j = Z (⟨{0, 1}, h01⟩, i) j ∧
      Z (⟨{0, 2}, h02⟩, i) j = -Z (⟨{0, 1}, h01⟩, i) j := by
  subst hF
  have h0 : ({0} : Finset (Fin 3)) ∈ circleFaces ∧ ({0} : Finset (Fin 3)).card = 0 + 1 := by
    decide
  have h1 : ({1} : Finset (Fin 3)) ∈ circleFaces ∧ ({1} : Finset (Fin 3)).card = 0 + 1 := by
    decide
  have a0 : ∑ f : Face circleFaces 1, ((coboundary circleFaces
      (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℤ)) 1 0 (f, 0)
        ((⟨{0}, h0⟩ : Face circleFaces 0), 0) : ℤ) : ℝ) * Z (f, i) j = 0 :=
    (transpose_coboundary_one_mul_apply circleFaces 1 0 Z _ i j).symm.trans
      (congrFun (congrFun h _) j)
  have a1 : ∑ f : Face circleFaces 1, ((coboundary circleFaces
      (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℤ)) 1 0 (f, 0)
        ((⟨{1}, h1⟩ : Face circleFaces 0), 0) : ℤ) : ℝ) * Z (f, i) j = 0 :=
    (transpose_coboundary_one_mul_apply circleFaces 1 0 Z _ i j).symm.trans
      (congrFun (congrFun h _) j)
  rw [sum_face_circleFaces_one _ h01 h12 h02] at a0 a1
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := coboundary_circleFaces_one_zero h01 h12 h02 h0 h1
  rw [e1, e2, e3] at a0
  rw [e4, e5, e6] at a1
  simp only [Int.cast_neg, Int.cast_one, Int.cast_zero] at a0 a1
  constructor <;> linarith

/-- The coboundary with constant real coefficients of rank one, as a matrix indexed by the faces:
its entries are those of the coboundary with integer coefficients. -/
theorem coboundary_one_submatrix_eq (F : Finset (Finset (Fin N))) (p q : ℕ) :
    (coboundary F (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) p q).submatrix
        (Equiv.prodUnique (Face F p) (Fin 1)).symm (Equiv.prodUnique (Face F q) (Fin 1)).symm =
      Matrix.of fun f f' =>
        ((coboundary F (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℤ)) p q (f, 0) (f', 0) : ℤ) :
          ℝ) := by
  rw [coboundary_one_intCast]
  rfl

/-- On the triangulated circle the coboundary with constant coefficients kills the constant
cochain. -/
theorem coboundary_circleFaces_mulVec :
    ((coboundary circleFaces (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 0).submatrix
        (Equiv.prodUnique (Face circleFaces 1) (Fin 1)).symm
        (Equiv.prodUnique (Face circleFaces 0) (Fin 1)).symm).mulVec (fun _ => 1) = 0 := by
  have h : ∀ f : Face circleFaces 1, ∑ v : Face circleFaces 0,
      coboundary circleFaces (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℤ)) 1 0 (f, 0) (v, 0) = 0 := by
    decide
  rw [coboundary_one_submatrix_eq]
  funext f
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, mul_one, Pi.zero_apply]
  exact_mod_cast h f

/-- On the triangulated circle the cochain of the signs of the edges is orthogonal to the
coboundaries. -/
theorem transpose_coboundary_circleFaces_mulVec :
    ((coboundary circleFaces (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 0).submatrix
        (Equiv.prodUnique (Face circleFaces 1) (Fin 1)).symm
        (Equiv.prodUnique (Face circleFaces 0) (Fin 1)).symm)ᵀ.mulVec (circleSign ℝ) = 0 := by
  have h : ∀ v : Face circleFaces 0, ∑ f : Face circleFaces 1,
      coboundary circleFaces (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℤ)) 1 0 (f, 0) (v, 0) *
        circleSign ℤ f = 0 := by
    decide
  rw [coboundary_one_submatrix_eq]
  funext v
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, Pi.zero_apply,
    ← circleSign_intCast]
  exact_mod_cast h v

/-- The standard harmonic cochains are cocycles. -/
theorem coboundary_mul_circleCochains_one (p q : ℕ) :
    coboundary circleFaces (fun _ _ => (1 : Matrix (Fin r) (Fin r) ℝ)) p q *
      circleCochains (r := r) circleFaces 1 1 q = 0 := by
  match q with
  | 0 =>
    by_cases hp : p = 1
    · subst hp
      rw [circleCochains_one_zero, coboundary_one_eq_kronecker]
      exact kronecker_one_mul_scalarColumns _ _ coboundary_circleFaces_mulVec
    · rw [coboundary_eq_zero_of_ne _ _ hp, Matrix.zero_mul]
  | 1 =>
    by_cases hp : p = 2
    · subst hp
      have : IsEmpty (Face circleFaces 2) := Fintype.card_eq_zero_iff.1 card_face_circleFaces_two
      ext x
      exact (IsEmpty.false x.1).elim
    · rw [coboundary_eq_zero_of_ne _ _ hp, Matrix.zero_mul]
  | q + 2 =>
    ext x j
    exact Fin.elim0 j

/-- The standard harmonic cochains are orthogonal to the coboundaries. -/
theorem transpose_coboundary_mul_circleCochains_one (p q : ℕ) :
    (coboundary circleFaces (fun _ _ => (1 : Matrix (Fin r) (Fin r) ℝ)) q p)ᵀ *
      circleCochains (r := r) circleFaces 1 1 q = 0 := by
  match q with
  | 0 =>
    rw [coboundary_eq_zero_of_ne _ _ (by omega : 0 ≠ p + 1), Matrix.transpose_zero,
      Matrix.zero_mul]
  | 1 =>
    by_cases hp : p = 0
    · subst hp
      rw [circleCochains_one_one, coboundary_one_eq_kronecker, ← Matrix.kroneckerMap_transpose,
        Matrix.transpose_one]
      exact kronecker_one_mul_scalarColumns _ _ transpose_coboundary_circleFaces_mulVec
    · rw [coboundary_eq_zero_of_ne _ _ (by omega : 1 ≠ p + 1), Matrix.transpose_zero,
        Matrix.zero_mul]
  | q + 2 =>
    ext x j
    exact Fin.elim0 j

/-- The cochains `circleCochains` are cocycles. -/
theorem coboundary_mul_circleCochains {F : Finset (Finset (Fin 3))} (hF : F = circleFaces)
    (a c : Matrix (Fin r) (Fin r) ℝ) (p q : ℕ) :
    coboundary F (fun _ _ => (1 : Matrix (Fin r) (Fin r) ℝ)) p q * circleCochains F a c q = 0 := by
  subst hF
  have e : circleCochains circleFaces a c q =
      circleCochains circleFaces 1 1 q * circleBasisChange a c q :=
    congrFun (circleCochains_eq_mul circleFaces a c) q
  rw [e, ← Matrix.mul_assoc, coboundary_mul_circleCochains_one, Matrix.zero_mul]

/-- The cochains `circleCochains` are orthogonal to the coboundaries. -/
theorem transpose_coboundary_mul_circleCochains {F : Finset (Finset (Fin 3))}
    (hF : F = circleFaces) (a c : Matrix (Fin r) (Fin r) ℝ) (p q : ℕ) :
    (coboundary F (fun _ _ => (1 : Matrix (Fin r) (Fin r) ℝ)) q p)ᵀ * circleCochains F a c q =
      0 := by
  subst hF
  have e : circleCochains circleFaces a c q =
      circleCochains circleFaces 1 1 q * circleBasisChange a c q :=
    congrFun (circleCochains_eq_mul circleFaces a c) q
  rw [e, ← Matrix.mul_assoc, transpose_coboundary_mul_circleCochains_one, Matrix.zero_mul]

end IsReidemeisterTorsion

end Gauge
