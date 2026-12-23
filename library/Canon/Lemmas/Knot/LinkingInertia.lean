/-
The numbers of positive and of negative eigenvalues of the linking matrix of a framed link.
-/
import Canon.Kirby.HandleSlide
import Canon.Lemmas.Inertia.Basic
import Canon.Lemmas.Inertia.Reindex
import Canon.Lemmas.Kirby.SlideLinking
import Canon.Lemmas.Knot.LinkingDeterminant

/-!
# Inertia of the linking matrix

The numbers `σ₊` and `σ₋` of positive and of negative eigenvalues of the linking matrix of a
framed link in the 3-sphere do not change under an isotopy of framed links (which may permute
and reverse components) nor under a handle slide: in both cases the linking matrix changes by a
congruence with an integer matrix of determinant `±1`, and Sylvester's law of inertia applies.

## Main results

* `Matrix.posInertia_map_intCast_mul_mul_transpose`,
  `Matrix.negInertia_map_intCast_mul_mul_transpose`: Sylvester's law for a symmetric integer
  matrix and a congruence by an integer matrix with determinant not zero.
* `Knot.IntFramedLink.IsotopicB.posInertia_linkingMatrix_eq`,
  `Knot.IntFramedLink.IsotopicB.negInertia_linkingMatrix_eq`: invariance under isotopy.
* `Kirby.IsHandleSlide.posInertia_linkingMatrix_eq`,
  `Kirby.IsHandleSlide.negInertia_linkingMatrix_eq`: invariance under handle slides.
-/

open scoped Manifold ContDiff Matrix

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- A symmetric integer matrix is a symmetric real matrix. -/
theorem IsSymm.isHermitian_map_intCast {A : Matrix ι ι ℤ} (hA : A.IsSymm) :
    (A.map (Int.cast : ℤ → ℝ)).IsHermitian := by
  ext a b
  simp only [conjTranspose_apply, map_apply, star_trivial]
  rw [hA.apply]

omit [DecidableEq ι] in
/-- The real matrix of a congruence of integer matrices. -/
theorem map_intCast_mul_mul_transpose (A M : Matrix ι ι ℤ) :
    (M * A * Mᵀ).map (Int.cast : ℤ → ℝ) =
      ((M.map (Int.cast : ℤ → ℝ))ᵀ)ᵀ * A.map (Int.cast : ℤ → ℝ) *
        (M.map (Int.cast : ℤ → ℝ))ᵀ := by
  rw [transpose_transpose]
  have h := Matrix.map_mul (L := M * A) (M := Mᵀ) (f := Int.castRingHom ℝ)
  have h' := Matrix.map_mul (L := M) (M := A) (f := Int.castRingHom ℝ)
  rw [h'] at h
  exact h

/-- The determinant of the real matrix of an integer matrix with determinant not zero is a
unit. -/
theorem isUnit_det_transpose_map_intCast {M : Matrix ι ι ℤ} (hM : M.det ≠ 0) :
    IsUnit ((M.map (Int.cast : ℤ → ℝ))ᵀ).det := by
  rw [det_transpose]
  have h := (Int.castRingHom ℝ).map_det M
  have h' : (M.map (Int.cast : ℤ → ℝ)).det = ((M.det : ℤ) : ℝ) := h.symm
  rw [h']
  exact isUnit_iff_ne_zero.2 (Int.cast_ne_zero.2 hM)

/-- **Sylvester's law of inertia for integer matrices**, positive index: a symmetric integer
matrix `A` and the matrix `M A Mᵀ`, for an integer matrix `M` with determinant not zero, have
the same number of positive eigenvalues. -/
theorem posInertia_map_intCast_mul_mul_transpose {A : Matrix ι ι ℤ} (hA : A.IsSymm)
    (M : Matrix ι ι ℤ) (hM : M.det ≠ 0) :
    ((M * A * Mᵀ).map (Int.cast : ℤ → ℝ)).posInertia =
      (A.map (Int.cast : ℤ → ℝ)).posInertia := by
  rw [map_intCast_mul_mul_transpose]
  exact hA.isHermitian_map_intCast.posInertia_congr _ (isUnit_det_transpose_map_intCast hM)

/-- **Sylvester's law of inertia for integer matrices**, negative index. -/
theorem negInertia_map_intCast_mul_mul_transpose {A : Matrix ι ι ℤ} (hA : A.IsSymm)
    (M : Matrix ι ι ℤ) (hM : M.det ≠ 0) :
    ((M * A * Mᵀ).map (Int.cast : ℤ → ℝ)).negInertia =
      (A.map (Int.cast : ℤ → ℝ)).negInertia := by
  rw [map_intCast_mul_mul_transpose]
  exact hA.isHermitian_map_intCast.negInertia_congr _ (isUnit_det_transpose_map_intCast hM)

end Matrix

namespace Knot

namespace IntFramedLink

variable {m n : ℕ}

/-- The congruence of the linking matrices of isotopic framed links. -/
theorem IsotopicB.exists_linkingMatrix_eq_mul_mul_transpose
    {L : IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : L.IsotopicB L') :
    ∃ (e : Fin n ≃ Fin m) (M : Matrix (Fin n) (Fin n) ℤ), IsUnit M.det ∧
      L'.toLink.linkingMatrix L'.framing =
        M * (L.toLink.linkingMatrix L.framing).submatrix e e * Mᵀ := by
  obtain ⟨e, d, hdd, hM⟩ := h.exists_linkingMatrix_eq
  refine ⟨e, Matrix.diagonal d, ?_, ?_⟩
  · rw [Matrix.det_diagonal, IsUnit.prod_univ_iff]
    exact fun a => IsUnit.of_mul_eq_one _ (hdd a)
  · rw [Matrix.diagonal_transpose]
    exact hM

/-- **The number of positive eigenvalues of the linking matrix is an invariant of framed links
up to isotopy**, which may permute the components and reverse some of them. -/
theorem IsotopicB.posInertia_linkingMatrix_eq
    {L : IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : L.IsotopicB L') :
    ((L'.toLink.linkingMatrix L'.framing).map (Int.cast : ℤ → ℝ)).posInertia =
      ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia := by
  obtain ⟨e, M, hM, hL⟩ := h.exists_linkingMatrix_eq_mul_mul_transpose
  rw [hL, Matrix.posInertia_map_intCast_mul_mul_transpose
    (Matrix.IsSymm.submatrix (Knot.Link.linkingMatrix_isSymm _ _) e) M hM.ne_zero]
  exact Matrix.posInertia_map_intCast_eq_of_equiv e _ _ fun a b => rfl

/-- **The number of negative eigenvalues of the linking matrix is an invariant of framed links
up to isotopy**, which may permute the components and reverse some of them. -/
theorem IsotopicB.negInertia_linkingMatrix_eq
    {L : IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : L.IsotopicB L') :
    ((L'.toLink.linkingMatrix L'.framing).map (Int.cast : ℤ → ℝ)).negInertia =
      ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia := by
  obtain ⟨e, M, hM, hL⟩ := h.exists_linkingMatrix_eq_mul_mul_transpose
  rw [hL, Matrix.negInertia_map_intCast_mul_mul_transpose
    (Matrix.IsSymm.submatrix (Knot.Link.linkingMatrix_isSymm _ _) e) M hM.ne_zero]
  exact Matrix.negInertia_map_intCast_eq_of_equiv e _ _ fun a b => rfl

end IntFramedLink

end Knot

namespace Kirby

variable {m n : ℕ}
  {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The congruence of the linking matrices before and after a handle slide: up to the matching
of the components, the second is `M A Mᵀ` for an integer matrix `M` with determinant `±1`. -/
theorem IsHandleSlide.exists_linkingMatrix_eq_mul_mul_transpose (h : IsHandleSlide L L') :
    ∃ (e : Fin m ≃ Fin n) (M : Matrix (Fin m) (Fin m) ℤ), IsUnit M.det ∧
      (L'.toLink.linkingMatrix L'.framing).submatrix e e =
        M * L.toLink.linkingMatrix L.framing * Mᵀ := by
  obtain ⟨e, i, j, hij, hkeep, ε, T, b, hfr, hbk, -, ⟨⟨hb, hbi, -, hb₁, hb₂⟩, -, hsub, h₁, h₂, -⟩,
    hc₁, hc₂, hfr'⟩ := h
  obtain ⟨s, t, hs, ht, hii, hij', hik⟩ :=
    exists_sign_slide e hij hkeep ε T hfr hbk hb hbi hb₁ hb₂ hsub h₁ h₂ hc₁ hc₂ hfr'
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have htt : t * t = 1 := by rcases ht with rfl | rfl <;> norm_num
  obtain ⟨h0, h1, h2⟩ := submatrix_linkingMatrix_of_sign_slide e hij hkeep hii hij' hik
  refine ⟨e, Matrix.transvection i j t * Matrix.diagonal (Function.update 1 i s), ?_,
    Matrix.eq_mul_mul_transpose_of_slide (Knot.Link.linkingMatrix_isSymm _ _)
      (Matrix.IsSymm.submatrix (Knot.Link.linkingMatrix_isSymm _ _) e) hij hss htt h0 h1 h2⟩
  rw [Matrix.det_mul, Matrix.det_transvection_of_ne i j hij, one_mul, Matrix.det_diagonal]
  rw [IsUnit.prod_univ_iff]
  intro k
  by_cases hk : k = i
  · rw [hk, Function.update_self]
    exact IsUnit.of_mul_eq_one _ hss
  · rw [Function.update_of_ne hk]
    exact isUnit_one

/-- **A handle slide does not change the number of positive eigenvalues of the linking
matrix.** -/
theorem IsHandleSlide.posInertia_linkingMatrix_eq (h : IsHandleSlide L L') :
    ((L'.toLink.linkingMatrix L'.framing).map (Int.cast : ℤ → ℝ)).posInertia =
      ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia := by
  obtain ⟨e, M, hM, hL⟩ := h.exists_linkingMatrix_eq_mul_mul_transpose
  rw [← Matrix.posInertia_map_intCast_mul_mul_transpose (Knot.Link.linkingMatrix_isSymm _ _) M
      hM.ne_zero,
    ← hL]
  exact (Matrix.posInertia_map_intCast_eq_of_equiv e _ _ fun a b => rfl).symm

/-- **A handle slide does not change the number of negative eigenvalues of the linking
matrix.** -/
theorem IsHandleSlide.negInertia_linkingMatrix_eq (h : IsHandleSlide L L') :
    ((L'.toLink.linkingMatrix L'.framing).map (Int.cast : ℤ → ℝ)).negInertia =
      ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia := by
  obtain ⟨e, M, hM, hL⟩ := h.exists_linkingMatrix_eq_mul_mul_transpose
  rw [← Matrix.negInertia_map_intCast_mul_mul_transpose (Knot.Link.linkingMatrix_isSymm _ _) M
      hM.ne_zero,
    ← hL]
  exact (Matrix.negInertia_map_intCast_eq_of_equiv e _ _ fun a b => rfl).symm

end Kirby
