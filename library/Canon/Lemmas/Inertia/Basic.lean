/-
Basic lemmas on the inertia of real square matrices: eigenvalue counts for symmetric matrices,
the variational characterisation and Sylvester's law of inertia.
-/
import Canon.LinearAlgebra.Matrix.Inertia
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Lemmas on the inertia of real matrices

* `Matrix.posInertia_eq_card_of_isHermitian`: for a symmetric matrix the positive inertia is the
  number of positive eigenvalues of Mathlib's spectral decomposition.
* `Matrix.IsHermitian.finrank_le_posInertia`, `Matrix.IsHermitian.exists_finrank_eq_posInertia`:
  the positive inertia of a symmetric matrix is the largest dimension of a subspace on which its
  quadratic form is positive definite.
* `Matrix.IsHermitian.posInertia_congr`: Sylvester's law of inertia.
* `Matrix.posInertia_negInertia_of_card_two_of_det_neg`, `Matrix.det_of_two`: a symmetric matrix
  of size two with negative determinant has one positive and one negative eigenvalue.
-/

open scoped InnerProductSpace

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For a symmetric real matrix, the positive inertia is the number of positive eigenvalues. -/
theorem posInertia_eq_card_of_isHermitian {B : Matrix n n ℝ} (hB : B.IsHermitian) :
    B.posInertia = Fintype.card {i // 0 < hB.eigenvalues i} := by
  unfold posInertia
  rw [hB.roots_charpoly_eq_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, CompTriple.comp_eq]
  rw [Multiset.filter_map, Multiset.card_map, Fintype.card_subtype]
  rfl

/-- For a symmetric real matrix, the negative inertia is the number of negative eigenvalues. -/
theorem negInertia_eq_card_of_isHermitian {B : Matrix n n ℝ} (hB : B.IsHermitian) :
    B.negInertia = Fintype.card {i // hB.eigenvalues i < 0} := by
  unfold negInertia
  rw [hB.roots_charpoly_eq_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, CompTriple.comp_eq]
  rw [Multiset.filter_map, Multiset.card_map, Fintype.card_subtype]
  rfl

/-- The characteristic polynomial of `-B` is `(-1) ^ n * χ_B(-X)`. -/
theorem charpoly_neg_eq (B : Matrix n n ℝ) :
    (-B).charpoly = (-1) ^ Fintype.card n * B.charpoly.comp (-Polynomial.X) := by
  have h1 : B.charpoly.comp (-Polynomial.X)
      = ((charmatrix B).map (Polynomial.compRingHom (-Polynomial.X))).det :=
    RingHom.map_det (Polynomial.compRingHom (-Polynomial.X)) (charmatrix B)
  have h2 : (charmatrix B).map (Polynomial.compRingHom (-Polynomial.X)) = -charmatrix (-B) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Polynomial.compRingHom]
      ring
    · simp [hij, Polynomial.compRingHom]
  rw [h1, h2, det_neg, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp [charpoly]

/-- The negative inertia of `B` is the positive inertia of `-B`. -/
theorem negInertia_eq_posInertia_neg (B : Matrix n n ℝ) : B.negInertia = (-B).posInertia := by
  unfold negInertia posInertia
  rw [charpoly_neg_eq]
  have hu : ((-1 : Polynomial ℝ) ^ Fintype.card n) = Polynomial.C ((-1 : ℝ) ^ Fintype.card n) := by
    simp
  rw [hu, Polynomial.roots_C_mul _ (pow_ne_zero _ (by norm_num)), Polynomial.roots_comp_neg_X,
    Multiset.filter_map, Multiset.card_map]
  congr 1
  refine Multiset.filter_congr fun x _ => ?_
  simp

/-- The positive inertia of `B` is the negative inertia of `-B`. -/
theorem posInertia_eq_negInertia_neg (B : Matrix n n ℝ) : B.posInertia = (-B).negInertia := by
  rw [negInertia_eq_posInertia_neg, neg_neg]

/-- The signature changes sign when the matrix does. -/
theorem signature_neg (B : Matrix n n ℝ) : (-B).signature = -B.signature := by
  unfold signature
  rw [← negInertia_eq_posInertia_neg, ← posInertia_eq_negInertia_neg]
  ring

/-- The positive inertia of a diagonal matrix is the number of its positive diagonal entries. -/
theorem posInertia_diagonal (d : n → ℝ) :
    (diagonal d).posInertia = Fintype.card {i // 0 < d i} := by
  unfold posInertia
  rw [charpoly_diagonal, Polynomial.roots_prod _ _
    (Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _)]
  simp only [Polynomial.roots_X_sub_C]
  rw [Fintype.card_subtype, Multiset.bind_singleton, Multiset.filter_map, Multiset.card_map]
  rfl

/-- The negative inertia of a diagonal matrix is the number of its negative diagonal entries. -/
theorem negInertia_diagonal (d : n → ℝ) :
    (diagonal d).negInertia = Fintype.card {i // d i < 0} := by
  unfold negInertia
  rw [charpoly_diagonal, Polynomial.roots_prod _ _
    (Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _)]
  simp only [Polynomial.roots_X_sub_C]
  rw [Fintype.card_subtype, Multiset.bind_singleton, Multiset.filter_map, Multiset.card_map]
  rfl

/-- Positive and negative inertia together are at most the size of the matrix. -/
theorem posInertia_add_negInertia_le (B : Matrix n n ℝ) :
    B.posInertia + B.negInertia ≤ Fintype.card n := by
  unfold posInertia negInertia
  have h := Polynomial.card_roots' B.charpoly
  rw [charpoly_natDegree_eq_dim] at h
  have hdisj : (B.charpoly.roots.filter fun x => 0 < x) + (B.charpoly.roots.filter fun x => x < 0)
      ≤ B.charpoly.roots := by
    rw [Multiset.le_iff_count]
    intro a
    rw [Multiset.count_add, Multiset.count_filter, Multiset.count_filter]
    by_cases h1 : 0 < a
    · have h2 : ¬ a < 0 := not_lt.2 h1.le
      simp [h1, h2]
    · simp only [h1, if_false, zero_add]
      split_ifs <;> simp
  calc _ = Multiset.card ((B.charpoly.roots.filter fun x => 0 < x)
            + (B.charpoly.roots.filter fun x => x < 0)) := by rw [Multiset.card_add]
    _ ≤ Multiset.card B.charpoly.roots := Multiset.card_le_card hdisj
    _ ≤ _ := h

/-- The quadratic form of a symmetric matrix in an orthonormal basis of eigenvectors. -/
theorem IsHermitian.dotProduct_mulVec_eq_sum {B : Matrix n n ℝ} (hB : B.IsHermitian)
    (v : EuclideanSpace ℝ n) :
    v.ofLp ⬝ᵥ B *ᵥ v.ofLp = ∑ i, hB.eigenvalues i * ⟪hB.eigenvectorBasis i, v⟫_ℝ ^ 2 := by
  have hsymm : (Matrix.toEuclideanLin B).IsSymmetric := isSymmetric_toEuclideanLin_iff.2 hB
  have h1 : v.ofLp ⬝ᵥ B *ᵥ v.ofLp = ⟪v, Matrix.toEuclideanLin B v⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply]
    simp [dotProduct_comm]
  rw [h1, ← OrthonormalBasis.sum_inner_mul_inner hB.eigenvectorBasis]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hsymm]
  have : Matrix.toEuclideanLin B (hB.eigenvectorBasis i)
      = hB.eigenvalues i • hB.eigenvectorBasis i := by
    rw [Matrix.toLpLin_apply, hB.mulVec_eigenvectorBasis i]
    rfl
  rw [this, inner_smul_left, real_inner_comm v]
  simp only [conj_trivial]
  ring

/-- A subspace of Euclidean space on which the quadratic form of a symmetric matrix is positive
definite has dimension at most the positive inertia. -/
theorem IsHermitian.finrank_le_posInertia_aux {B : Matrix n n ℝ} (hB : B.IsHermitian)
    (W : Submodule ℝ (EuclideanSpace ℝ n))
    (hW : ∀ v ∈ W, v ≠ 0 → 0 < v.ofLp ⬝ᵥ B *ᵥ v.ofLp) :
    Module.finrank ℝ W ≤ B.posInertia := by
  classical
  rw [posInertia_eq_card_of_isHermitian hB]
  set b := hB.eigenvectorBasis
  let π : EuclideanSpace ℝ n →ₗ[ℝ] ({i // 0 < hB.eigenvalues i} → ℝ) :=
    LinearMap.pi fun i => (innerₛₗ ℝ (b i.1))
  have hker : ∀ v ∈ LinearMap.ker π, v ∈ W → v = 0 := by
    intro v hv hvW
    by_contra hne
    have hpos := hW v hvW hne
    rw [hB.dotProduct_mulVec_eq_sum] at hpos
    have hle : ∑ i, hB.eigenvalues i * ⟪b i, v⟫_ℝ ^ 2 ≤ 0 := by
      refine Finset.sum_nonpos fun i _ => ?_
      by_cases hi : 0 < hB.eigenvalues i
      · have : π v ⟨i, hi⟩ = 0 := by rw [LinearMap.mem_ker.1 hv]; rfl
        have h0 : ⟪b i, v⟫_ℝ = 0 := this
        rw [h0]; simp
      · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hi) (sq_nonneg _)
    exact absurd hpos (not_lt.2 hle)
  have hdisj : W ⊓ LinearMap.ker π = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro v ⟨hvW, hvk⟩
    exact hker v hvk hvW
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq W (LinearMap.ker π)
  rw [hdisj, finrank_bot, add_zero] at h1
  have h2 := LinearMap.finrank_range_add_finrank_ker π
  have h3 : Module.finrank ℝ (LinearMap.range π) ≤ Fintype.card {i // 0 < hB.eigenvalues i} := by
    calc Module.finrank ℝ (LinearMap.range π)
        ≤ Module.finrank ℝ ({i // 0 < hB.eigenvalues i} → ℝ) := Submodule.finrank_le _
      _ = _ := by simp
  have h4 : Module.finrank ℝ ↥(W ⊔ LinearMap.ker π) ≤ Module.finrank ℝ (EuclideanSpace ℝ n) :=
    Submodule.finrank_le _
  omega

/-- There is a subspace of Euclidean space, of dimension the positive inertia, on which the
quadratic form of a symmetric matrix is positive definite. -/
theorem IsHermitian.exists_finrank_eq_posInertia_aux {B : Matrix n n ℝ} (hB : B.IsHermitian) :
    ∃ W : Submodule ℝ (EuclideanSpace ℝ n), Module.finrank ℝ W = B.posInertia ∧
      ∀ v ∈ W, v ≠ 0 → 0 < v.ofLp ⬝ᵥ B *ᵥ v.ofLp := by
  classical
  rw [posInertia_eq_card_of_isHermitian hB]
  set b := hB.eigenvectorBasis
  refine ⟨Submodule.span ℝ (Set.range fun i : {i // 0 < hB.eigenvalues i} => b i.1), ?_, ?_⟩
  · have hli : LinearIndependent ℝ fun i : {i // 0 < hB.eigenvalues i} => b i.1 := by
      have := b.toBasis.linearIndependent.comp (Subtype.val : {i // 0 < hB.eigenvalues i} → n)
        Subtype.val_injective
      simpa [Function.comp_def] using this
    exact finrank_span_eq_card hli
  · intro v hv hne
    have horth : ∀ j, ¬ 0 < hB.eigenvalues j → ⟪b j, v⟫_ℝ = 0 := by
      intro j hj
      refine Submodule.span_induction (p := fun v _ => ⟪b j, v⟫_ℝ = 0) ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨i, rfl⟩
        have hij : j ≠ i.1 := fun h => hj (h ▸ i.2)
        simpa using b.orthonormal.2 hij
      · simp
      · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
      · intro c x _ hx; rw [inner_smul_right, hx, mul_zero]
    rw [hB.dotProduct_mulVec_eq_sum]
    have hnonneg : ∀ i, 0 ≤ hB.eigenvalues i * ⟪b i, v⟫_ℝ ^ 2 := by
      intro i
      by_cases hi : 0 < hB.eigenvalues i
      · exact mul_nonneg hi.le (sq_nonneg _)
      · rw [horth i hi]; simp
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hnonneg i) ?_
    intro h0
    have hz : ∀ i, hB.eigenvalues i * ⟪b i, v⟫_ℝ ^ 2 = 0 := by
      intro i
      exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hnonneg i).1 h0.symm i (Finset.mem_univ i)
    apply hne
    rw [← b.sum_repr' v]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : 0 < hB.eigenvalues i
    · have := hz i
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hi.ne'
      · rw [pow_eq_zero_iff two_ne_zero] at h; rw [h, zero_smul]
    · rw [horth i hi, zero_smul]

/-- A subspace of `ℝⁿ` on which the quadratic form `v ↦ vᵀ B v` of a symmetric matrix is positive
definite has dimension at most the positive inertia of `B`. -/
theorem IsHermitian.finrank_le_posInertia {B : Matrix n n ℝ} (hB : B.IsHermitian)
    (W : Submodule ℝ (n → ℝ)) (hW : ∀ v ∈ W, v ≠ 0 → 0 < v ⬝ᵥ B *ᵥ v) :
    Module.finrank ℝ W ≤ B.posInertia := by
  let e : EuclideanSpace ℝ n ≃ₗ[ℝ] (n → ℝ) := WithLp.linearEquiv 2 ℝ (n → ℝ)
  have h := hB.finrank_le_posInertia_aux (W.map (e.symm : (n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ n)) ?_
  · rwa [LinearEquiv.finrank_map_eq] at h
  · rintro _ ⟨v, hv, rfl⟩ hne
    have hv0 : v ≠ 0 := by rintro rfl; exact hne (map_zero _)
    exact hW v hv hv0

/-- There is a subspace of `ℝⁿ`, of dimension the positive inertia of the symmetric matrix `B`,
on which the quadratic form `v ↦ vᵀ B v` is positive definite. -/
theorem IsHermitian.exists_finrank_eq_posInertia {B : Matrix n n ℝ} (hB : B.IsHermitian) :
    ∃ W : Submodule ℝ (n → ℝ), Module.finrank ℝ W = B.posInertia ∧
      ∀ v ∈ W, v ≠ 0 → 0 < v ⬝ᵥ B *ᵥ v := by
  let e : EuclideanSpace ℝ n ≃ₗ[ℝ] (n → ℝ) := WithLp.linearEquiv 2 ℝ (n → ℝ)
  obtain ⟨W, hdim, hW⟩ := hB.exists_finrank_eq_posInertia_aux
  refine ⟨W.map (e : EuclideanSpace ℝ n →ₗ[ℝ] (n → ℝ)), ?_, ?_⟩
  · rw [LinearEquiv.finrank_map_eq, hdim]
  · rintro _ ⟨v, hv, rfl⟩ hne
    have hv0 : v ≠ 0 := by rintro rfl; exact hne (map_zero _)
    exact hW v hv hv0

/-- One half of Sylvester's law of inertia: congruence by an invertible matrix does not lower
the positive inertia of a symmetric matrix. -/
theorem IsHermitian.posInertia_le_congr {B : Matrix n n ℝ} (hB : B.IsHermitian)
    (P : Matrix n n ℝ) (hP : IsUnit P.det) (hB' : (Pᵀ * B * P).IsHermitian) :
    (Pᵀ * B * P).posInertia ≤ B.posInertia := by
  obtain ⟨W, hdim, hW⟩ := hB'.exists_finrank_eq_posInertia
  have hinj : Function.Injective (Matrix.mulVecLin P) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hv' : P *ᵥ v = 0 := hv
    have := congrArg (fun w => P⁻¹ *ᵥ w) hv'
    simpa [mulVec_mulVec, Matrix.nonsing_inv_mul _ hP] using this
  have h := hB.finrank_le_posInertia (W.map (Matrix.mulVecLin P)) ?_
  · rw [← hdim]
    rwa [← (Submodule.equivMapOfInjective (Matrix.mulVecLin P) hinj W).finrank_eq] at h
  · rintro _ ⟨v, hv, rfl⟩ hne
    have hv0 : v ≠ 0 := by rintro rfl; exact hne (map_zero _)
    have := hW v hv hv0
    simp only [Matrix.mulVecLin_apply]
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at this
    exact this

/-- **Sylvester's law of inertia** for the positive index: for a symmetric real matrix `B` and an
invertible matrix `P`, the matrices `Pᵀ B P` and `B` have the same number of positive
eigenvalues. -/
theorem IsHermitian.posInertia_congr {B : Matrix n n ℝ} (hB : B.IsHermitian)
    (P : Matrix n n ℝ) (hP : IsUnit P.det) :
    (Pᵀ * B * P).posInertia = B.posInertia := by
  have hB' : (Pᵀ * B * P).IsHermitian := by
    have h := isHermitian_conjTranspose_mul_mul P hB
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  refine le_antisymm (hB.posInertia_le_congr P hP hB') ?_
  have hP' : IsUnit (P⁻¹).det := Matrix.isUnit_nonsing_inv_det P hP
  have hback : (P⁻¹)ᵀ * (Pᵀ * B * P) * P⁻¹ = B := by
    rw [transpose_nonsing_inv]
    have h1 : (Pᵀ)⁻¹ * Pᵀ = 1 := Matrix.nonsing_inv_mul _ (by rwa [det_transpose])
    have h2 : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv _ hP
    calc (Pᵀ)⁻¹ * (Pᵀ * B * P) * P⁻¹ = ((Pᵀ)⁻¹ * Pᵀ) * B * (P * P⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = B := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
  have h := hB'.posInertia_le_congr P⁻¹ hP' (by rw [hback]; exact hB)
  rwa [hback] at h

/-- **Sylvester's law of inertia** for the negative index. -/
theorem IsHermitian.negInertia_congr {B : Matrix n n ℝ} (hB : B.IsHermitian)
    (P : Matrix n n ℝ) (hP : IsUnit P.det) :
    (Pᵀ * B * P).negInertia = B.negInertia := by
  rw [negInertia_eq_posInertia_neg, negInertia_eq_posInertia_neg B]
  have hneg : (-B).IsHermitian := hB.neg
  have := hneg.posInertia_congr P hP
  rwa [Matrix.mul_neg, Matrix.neg_mul] at this

/-- **Sylvester's law of inertia** for the signature. -/
theorem IsHermitian.signature_congr {B : Matrix n n ℝ} (hB : B.IsHermitian)
    (P : Matrix n n ℝ) (hP : IsUnit P.det) :
    (Pᵀ * B * P).signature = B.signature := by
  unfold signature
  rw [hB.posInertia_congr P hP, hB.negInertia_congr P hP]

/-- A symmetric real matrix of size two with negative determinant has one positive and one
negative eigenvalue. -/
theorem posInertia_negInertia_of_card_two_of_det_neg {B : Matrix n n ℝ} (hB : B.IsHermitian)
    (hn : Fintype.card n = 2) (hd : B.det < 0) : B.posInertia = 1 ∧ B.negInertia = 1 := by
  obtain ⟨a, b, hab, hu⟩ := Finset.card_eq_two.1 (Finset.card_univ.trans hn)
  have hdet : B.det = hB.eigenvalues a * hB.eigenvalues b := by
    rw [hB.det_eq_prod_eigenvalues, hu, Finset.prod_pair hab]
    simp
  rw [hdet] at hd
  rw [posInertia_eq_card_of_isHermitian hB, negInertia_eq_card_of_isHermitian hB,
    Fintype.card_subtype, Fintype.card_subtype, hu]
  rcases mul_neg_iff.1 hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [Finset.filter_insert, Finset.filter_singleton, Finset.filter_insert,
      Finset.filter_singleton, if_pos h1, if_neg (not_lt.2 h2.le), if_neg (not_lt.2 h1.le),
      if_pos h2]
    simp
  · rw [Finset.filter_insert, Finset.filter_singleton, Finset.filter_insert,
      Finset.filter_singleton, if_neg (not_lt.2 h1.le), if_pos h2, if_pos h1,
      if_neg (not_lt.2 h2.le)]
    simp

/-- The determinant of a matrix indexed by a type with the two elements `a ≠ b`. -/
theorem det_of_two {R : Type*} [CommRing R] (B : Matrix n n R) {a b : n} (hab : a ≠ b)
    (hall : ∀ c, c = a ∨ c = b) : B.det = B a a * B b b - B a b * B b a := by
  have hbij : Function.Bijective (![a, b] : Fin 2 → n) := by
    constructor
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro c
      rcases hall c with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have h := Matrix.det_submatrix_equiv_self (Equiv.ofBijective _ hbij) B
  rw [← h, Matrix.det_fin_two]
  simp

end Matrix
