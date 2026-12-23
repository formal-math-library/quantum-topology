import Canon.Lemmas.Inertia.Basic

/-!
# The inertia of a nondegenerate symmetric matrix

A real symmetric matrix with nonzero determinant has no zero eigenvalue, so its positive and
negative inertia add up to its size.
-/

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The positive and the negative inertia of a real symmetric matrix with nonzero determinant
add up to the size of the matrix: no eigenvalue is zero. -/
theorem posInertia_add_negInertia_eq_card_of_det_ne_zero {B : Matrix n n ℝ} (hB : B.IsHermitian)
    (hdet : B.det ≠ 0) : B.posInertia + B.negInertia = Fintype.card n := by
  have hne : ∀ i, hB.eigenvalues i ≠ 0 := fun i h0 => hdet (by
    rw [hB.det_eq_prod_eigenvalues]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0]))
  rw [posInertia_eq_card_of_isHermitian hB, negInertia_eq_card_of_isHermitian hB,
    Fintype.card_subtype, Fintype.card_subtype, ← Finset.card_union_of_disjoint, ← Finset.card_univ]
  · congr 1
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact (lt_or_gt_of_ne (hne i)).symm
  · exact Finset.disjoint_filter.2 fun i _ h1 h2 => lt_asymm h1 h2

/-- The positive and the negative inertia of a symmetric integer matrix with nonzero determinant,
read over the reals, add up to the size of the matrix. -/
theorem posInertia_add_negInertia_map_intCast_of_det_ne_zero {A : Matrix n n ℤ} (hA : A.IsSymm)
    (hdet : A.det ≠ 0) :
    (A.map (Int.cast : ℤ → ℝ)).posInertia + (A.map (Int.cast : ℤ → ℝ)).negInertia =
      Fintype.card n := by
  have hB : (A.map (Int.cast : ℤ → ℝ)).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, ← transpose_map, hA.eq]
  refine posInertia_add_negInertia_eq_card_of_det_ne_zero hB ?_
  have h := (Int.castRingHom ℝ).map_det A
  rw [show (Int.castRingHom ℝ).mapMatrix A = A.map (Int.cast : ℤ → ℝ) from rfl] at h
  rw [← h, eq_intCast]
  exact_mod_cast hdet

end Matrix
