/-
The torsion of a local system on a finite simplicial complex with cohomology.
-/
import Canon.Gauge.ReidemeisterTorsion
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef

/-!
# The torsion of a local system with cohomology

Lemmas on the number `Gauge.IsReidemeisterTorsion.value` when the matrices `Z q` of harmonic
cocycles have columns: it is positive, it is multiplied by the product of the
`|det P_q| ^ ((-1) ^ (q + 1))` under a change of the bases by matrices `P q`, and its values for
a complex of dimension zero and for the triangulated circle with constant coefficients.
-/

namespace Gauge

open scoped Matrix

namespace IsReidemeisterTorsion

variable {N r : ℕ}

/-- If the columns of `Z` are in the kernel of `D` and are linearly independent, the determinant
of `D + Z P (Z P)ᵀ` is that of `D + Z Zᵀ` times the square of the determinant of `P`. -/
theorem det_add_mul_mul_transpose {m : Type*} [Fintype m] [DecidableEq m] {k : ℕ}
    (D : Matrix m m ℝ) (Z : Matrix m (Fin k) ℝ) (P : Matrix (Fin k) (Fin k) ℝ) (hD : D * Z = 0)
    (hZ : (Zᵀ * Z).det ≠ 0) :
    (D + Z * P * (Z * P)ᵀ).det = (D + Z * Zᵀ).det * P.det ^ 2 := by
  have hG : IsUnit (Zᵀ * Z).det := isUnit_iff_ne_zero.2 hZ
  have h1 : (Zᵀ * Z) * ((Zᵀ * Z)⁻¹ * (P * Pᵀ - 1)) = P * Pᵀ - 1 := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hG, Matrix.one_mul]
  have h2 : (D + Z * Zᵀ) * (1 + Z * ((Zᵀ * Z)⁻¹ * (P * Pᵀ - 1) * Zᵀ)) =
      D + Z * P * (Z * P)ᵀ := by
    have h3 : Z * Zᵀ * (Z * ((Zᵀ * Z)⁻¹ * (P * Pᵀ - 1) * Zᵀ)) =
        Z * ((Zᵀ * Z) * ((Zᵀ * Z)⁻¹ * (P * Pᵀ - 1))) * Zᵀ := by
      simp only [Matrix.mul_assoc]
    have h4 : D * (Z * ((Zᵀ * Z)⁻¹ * (P * Pᵀ - 1) * Zᵀ)) = 0 := by
      rw [← Matrix.mul_assoc, hD, Matrix.zero_mul]
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, h4, h3, h1, Matrix.transpose_mul]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
    abel
  have h5 : (1 + Z * ((Zᵀ * Z)⁻¹ * (P * Pᵀ - 1) * Zᵀ)).det = P.det ^ 2 := by
    rw [Matrix.det_one_add_mul_comm, Matrix.mul_assoc, Matrix.det_one_add_mul_comm, h1,
      add_sub_cancel, Matrix.det_mul, Matrix.det_transpose, sq]
  rw [← h2, Matrix.det_mul, h5]

/-- The matrices `Δ_q + Z_q Z_qᵀ` are positive semidefinite. -/
theorem posSemidef_laplacian_add {k : ℕ} (F : Finset (Finset (Fin N)))
    (g : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) ℝ) (q : ℕ)
    (Z : Matrix (Face F q × Fin r) (Fin k) ℝ) : (laplacian F g q + Z * Zᵀ).PosSemidef := by
  have h {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : (A * Aᵀ).PosSemidef := by
    have h := Matrix.posSemidef_self_mul_conjTranspose A
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have h₁ := h (coboundary F g (q + 1) q)ᵀ
  rw [Matrix.transpose_transpose] at h₁
  exact (h₁.add (h (coboundary F g q (q - 1)))).add (h Z)

/-- The Gram matrices `Zᵀ Z` are positive semidefinite. -/
theorem posSemidef_transpose_mul_self {m : Type*} [Fintype m] {k : ℕ} (Z : Matrix m (Fin k) ℝ) :
    (Zᵀ * Z).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self Z
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact h

/-- The torsion is a positive real number when the determinants in it do not vanish. -/
theorem value_pos_of_det_ne_zero {k : ℕ → ℕ} (F : Finset (Finset (Fin N)))
    (g : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) ℝ)
    (Z : ∀ q, Matrix (Face F q × Fin r) (Fin (k q)) ℝ)
    (h : ∀ q, (laplacian F g q + Z q * (Z q)ᵀ).det ≠ 0 ∧ ((Z q)ᵀ * Z q).det ≠ 0) :
    0 < value F g Z :=
  Finset.prod_pos fun q _ => mul_pos
    (Real.rpow_pos_of_pos
      (lt_of_le_of_ne (posSemidef_laplacian_add F g q (Z q)).det_nonneg (h q).1.symm) _)
    (Real.rpow_pos_of_pos
      (lt_of_le_of_ne (posSemidef_transpose_mul_self (Z q)).det_nonneg (h q).2.symm) _)

/-- **The change of the bases of the cohomology.**  If the columns of the matrices `Z q` are
harmonic and linearly independent, replacing them by their combinations `Z q * P q` with
invertible matrices `P q` multiplies the torsion by the product of the
`|det (P q)| ^ ((-1) ^ (q + 1))`: it is divided by `|det (P q)|` in the even degrees and
multiplied by it in the odd degrees. -/
theorem value_mul {k : ℕ → ℕ} (F : Finset (Finset (Fin N)))
    (g : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) ℝ)
    (Z : ∀ q, Matrix (Face F q × Fin r) (Fin (k q)) ℝ)
    (P : ∀ q, Matrix (Fin (k q)) (Fin (k q)) ℝ) (hZ : ∀ q, laplacian F g q * Z q = 0)
    (hG : ∀ q, ((Z q)ᵀ * Z q).det ≠ 0) (hP : ∀ q, (P q).det ≠ 0) :
    value F g (fun q => Z q * P q) =
      value F g Z * ∏ q ∈ Finset.range N, |(P q).det| ^ ((-1 : ℤ) ^ (q + 1)) := by
  unfold value
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q _ => ?_
  have hd2 : 0 < (P q).det ^ 2 := by
    have := hP q
    positivity
  have hD : 0 ≤ (laplacian F g q + Z q * (Z q)ᵀ).det :=
    (posSemidef_laplacian_add F g q (Z q)).det_nonneg
  have hΓ : 0 ≤ ((Z q)ᵀ * Z q).det := (posSemidef_transpose_mul_self (Z q)).det_nonneg
  have e1 : (laplacian F g q + Z q * P q * (Z q * P q)ᵀ).det =
      (laplacian F g q + Z q * (Z q)ᵀ).det * (P q).det ^ 2 :=
    det_add_mul_mul_transpose _ _ _ (hZ q) (hG q)
  have e2 : ((Z q * P q)ᵀ * (Z q * P q)).det = ((Z q)ᵀ * Z q).det * (P q).det ^ 2 := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Z q)ᵀ, Matrix.det_mul,
      Matrix.det_mul, Matrix.det_transpose]
    ring
  have e3 : ((P q).det ^ 2) ^ ((exponent q : ℝ) / 2) *
      ((P q).det ^ 2) ^ (((-1 : ℝ) ^ (q + 1) - exponent q) / 2) =
        |(P q).det| ^ ((-1 : ℤ) ^ (q + 1)) := by
    rw [← Real.rpow_add hd2, ← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _),
      ← Real.rpow_intCast]
    congr 1
    push_cast
    ring
  rw [e1, e2, Real.mul_rpow hD hd2.le, Real.mul_rpow hΓ hd2.le, ← e3]
  ring

/-- **A complex of dimension zero.**  If the complex has no faces of positive dimension and the
cohomology vanishes in positive degrees, the torsion is the inverse of the volume of the basis
of the cohomology of degree zero: `det (Z₀ᵀ Z₀) ^ (-1 / 2)`. -/
theorem value_of_isEmpty_face {k : ℕ → ℕ} (hN : 0 < N) (F : Finset (Finset (Fin N)))
    (g : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) ℝ)
    (Z : ∀ q, Matrix (Face F q × Fin r) (Fin (k q)) ℝ) (hF : ∀ q, 0 < q → IsEmpty (Face F q))
    (hk : ∀ q, 0 < q → IsEmpty (Fin (k q))) :
    value F g Z = ((Z 0)ᵀ * Z 0).det ^ (-(1 / 2) : ℝ) := by
  unfold value
  rw [Finset.prod_eq_single 0]
  · have e0 : exponent 0 = 0 := by decide
    rw [e0, Int.cast_zero, zero_div, Real.rpow_zero, one_mul]
    norm_num
  · intro q _ hq
    have := hF q (Nat.pos_of_ne_zero hq)
    have := hk q (Nat.pos_of_ne_zero hq)
    rw [Matrix.det_isEmpty, Matrix.det_isEmpty, Real.one_rpow, Real.one_rpow, one_mul]
  · intro h
    exact absurd (Finset.mem_range.2 hN) h

/-- A complex with at most one vertex has no coboundaries. -/
theorem coboundary_eq_zero_of_le_one {R : Type*} [CommRing R] (hN : N ≤ 1)
    (F : Finset (Finset (Fin N)))
    (g : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) R) (p q : ℕ) :
    coboundary F g p q = 0 := by
  ext a b
  unfold coboundary
  refine Finset.sum_eq_zero fun v hv => ?_
  rw [if_neg]
  intro hb
  have h1 : b.1.1.card = q + 1 := b.1.2.2
  have h2 : a.1.1.card ≤ 1 := by
    have := Finset.card_le_univ a.1.1
    rw [Fintype.card_fin] at this
    exact this.trans hN
  rw [hb, Finset.card_erase_of_mem hv] at h1
  omega

/-- A complex with at most one vertex has zero Laplacians. -/
theorem laplacian_eq_zero_of_le_one {R : Type*} [CommRing R] (hN : N ≤ 1)
    (F : Finset (Finset (Fin N)))
    (g : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) R) (q : ℕ) :
    laplacian F g q = 0 := by
  unfold laplacian
  rw [coboundary_eq_zero_of_le_one hN, coboundary_eq_zero_of_le_one hN, Matrix.mul_zero,
    Matrix.zero_mul, add_zero]

/-- If `C W = 1` and `W C = 1`, the matrices `C Cᵀ` and `Cᵀ C` are invertible. -/
theorem det_ne_zero_of_mul_eq_one {m : Type*} [Fintype m] [DecidableEq m] {k : ℕ}
    {C : Matrix m (Fin k) ℝ} {W : Matrix (Fin k) m ℝ} (h1 : C * W = 1) (h2 : W * C = 1) :
    (C * Cᵀ).det ≠ 0 ∧ (Cᵀ * C).det ≠ 0 := by
  have e1 : C * Cᵀ * (Wᵀ * W) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Cᵀ, ← Matrix.transpose_mul, h2, Matrix.transpose_one,
      Matrix.one_mul, h1]
  have e2 : Cᵀ * C * (W * Wᵀ) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc C, h1, Matrix.one_mul, ← Matrix.transpose_mul, h2,
      Matrix.transpose_one]
  constructor
  · intro h0
    have := congrArg Matrix.det e1
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  · intro h0
    have := congrArg Matrix.det e2
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this

end IsReidemeisterTorsion

end Gauge
