/-
The signature under a change of rank one and under bordering.
-/
import Canon.Lemmas.Inertia.Nondegenerate

/-!
# The signature under a change of rank one and under bordering

* `Matrix.signature_le_of_sub_eq_vecMulVec`: adding `a u uᵀ`, `a ≥ 0`, to a symmetric matrix
  with nonzero determinant raises the signature by `0` to `2`, if the result still has nonzero
  determinant.
* `Matrix.abs_signature_fromBlocks_sub_le`: bordering a symmetric matrix with nonzero determinant
  by one row and column changes the signature by at most `1`.
* `Matrix.exists_signature_eq_card_sub`: for a symmetric matrix with nonzero determinant the
  sign of the determinant is `(-1) ^ k`, where the signature is the size minus `2 k`.
-/

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A matrix whose quadratic form is at least that of `B` has at least the positive inertia of
`B`. -/
theorem IsHermitian.posInertia_mono {B C : Matrix n n ℝ} (hB : B.IsHermitian)
    (hC : C.IsHermitian) (h : ∀ v, v ⬝ᵥ B *ᵥ v ≤ v ⬝ᵥ C *ᵥ v) :
    B.posInertia ≤ C.posInertia := by
  obtain ⟨W, hdim, hW⟩ := hB.exists_finrank_eq_posInertia
  rw [← hdim]
  exact hC.finrank_le_posInertia W fun v hv hne => (hW v hv hne).trans_le (h v)

/-- A matrix whose quadratic form is at most that of `B` on a hyperplane has at most one unit of
positive inertia more than `B`. -/
theorem IsHermitian.posInertia_le_succ {B C : Matrix n n ℝ} (hB : B.IsHermitian)
    (hC : C.IsHermitian) (u : n → ℝ) (h : ∀ v, u ⬝ᵥ v = 0 → v ⬝ᵥ C *ᵥ v ≤ v ⬝ᵥ B *ᵥ v) :
    C.posInertia ≤ B.posInertia + 1 := by
  obtain ⟨W, hdim, hW⟩ := hC.exists_finrank_eq_posInertia
  let f : (n → ℝ) →ₗ[ℝ] ℝ := dotProductBilin ℝ ℝ u
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq W (LinearMap.ker f)
  have h2 := (W ⊔ LinearMap.ker f).finrank_le
  have h3 := LinearMap.finrank_range_add_finrank_ker f
  have h4 := (LinearMap.range f).finrank_le
  rw [Module.finrank_self] at h4
  have h5 := hB.finrank_le_posInertia (W ⊓ LinearMap.ker f) fun v hv hne =>
    (hW v hv.1 hne).trans_le (h v hv.2)
  omega

/-- Adding `a u uᵀ` with `a ≥ 0` to a symmetric matrix, both determinants being nonzero, raises
the signature by at most `2` and does not lower it. -/
theorem signature_le_of_sub_eq_vecMulVec {B C : Matrix n n ℝ} (hB : B.IsHermitian)
    (hC : C.IsHermitian) (hBdet : B.det ≠ 0) (hCdet : C.det ≠ 0) {a : ℝ} (ha : 0 ≤ a)
    (u : n → ℝ) (h : C - B = a • vecMulVec u u) :
    B.signature ≤ C.signature ∧ C.signature ≤ B.signature + 2 := by
  have hq : ∀ v, v ⬝ᵥ C *ᵥ v = v ⬝ᵥ B *ᵥ v + a * (u ⬝ᵥ v) ^ 2 := by
    intro v
    rw [eq_add_of_sub_eq h, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul,
      vecMulVec_mulVec, dotProduct_smul, dotProduct_comm v u]
    simp only [smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    ring
  have h1 := hB.posInertia_mono hC fun v => by
    rw [hq]
    exact le_add_of_nonneg_right (mul_nonneg ha (sq_nonneg _))
  have h2 := hB.posInertia_le_succ hC u fun v hv => by simp [hq, hv]
  have h3 := posInertia_add_negInertia_eq_card_of_det_ne_zero hB hBdet
  have h4 := posInertia_add_negInertia_eq_card_of_det_ne_zero hC hCdet
  unfold signature
  omega

/-- The positive inertia of a principal block is at most that of the whole symmetric matrix. -/
theorem posInertia_le_fromBlocks {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix n n ℝ}
    (hA : A.IsHermitian) {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    (hM : (fromBlocks A B C D).IsHermitian) :
    A.posInertia ≤ (fromBlocks A B C D).posInertia := by
  obtain ⟨W, hdim, hW⟩ := hA.exists_finrank_eq_posInertia
  let ι : (n → ℝ) →ₗ[ℝ] (n ⊕ m → ℝ) :=
    { toFun := fun v => Sum.elim v 0
      map_add' := fun v w => by ext (i | i) <;> simp
      map_smul' := fun c v => by ext (i | i) <;> simp }
  have hinj : Function.Injective ι := fun v w h => funext fun i => congrFun h (Sum.inl i)
  have h := hM.finrank_le_posInertia (W.map ι) ?_
  · rwa [← (Submodule.equivMapOfInjective ι hinj W).finrank_eq, hdim] at h
  · rintro _ ⟨v, hv, rfl⟩ hne
    have hv0 : v ≠ 0 := by rintro rfl; exact hne (map_zero _)
    show 0 < Sum.elim v 0 ⬝ᵥ fromBlocks A B C D *ᵥ Sum.elim v 0
    simpa [fromBlocks_mulVec] using hW v hv hv0

/-- Bordering a symmetric matrix with nonzero determinant by one row and column changes its
signature by at most `1`. -/
theorem abs_signature_fromBlocks_sub_le {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (hdet : A.det ≠ 0) {B : Matrix n (Fin 1) ℝ} {C : Matrix (Fin 1) n ℝ}
    {D : Matrix (Fin 1) (Fin 1) ℝ} (hM : (fromBlocks A B C D).IsHermitian) :
    |(fromBlocks A B C D).signature - A.signature| ≤ 1 := by
  have h1 := posInertia_le_fromBlocks hA hM
  have hM' : (fromBlocks (-A) (-B) (-C) (-D)).IsHermitian := by
    rw [← fromBlocks_neg]
    exact hM.neg
  have h2 := posInertia_le_fromBlocks hA.neg hM'
  rw [← fromBlocks_neg, ← negInertia_eq_posInertia_neg, ← negInertia_eq_posInertia_neg] at h2
  have h3 := posInertia_add_negInertia_le (fromBlocks A B C D)
  have h4 := posInertia_add_negInertia_eq_card_of_det_ne_zero hA hdet
  rw [Fintype.card_sum, Fintype.card_fin] at h3
  unfold signature
  rw [abs_le]
  omega

/-- For a symmetric matrix with nonzero determinant there is `k` with signature `card - 2 k`
and determinant of sign `(-1) ^ k`. -/
theorem exists_signature_eq_card_sub {B : Matrix n n ℝ} (hB : B.IsHermitian)
    (hdet : B.det ≠ 0) :
    ∃ k : ℕ, B.signature = Fintype.card n - 2 * k ∧ 0 < (-1 : ℝ) ^ k * B.det := by
  refine ⟨B.negInertia, ?_, ?_⟩
  · have h := posInertia_add_negInertia_eq_card_of_det_ne_zero hB hdet
    unfold signature
    omega
  · classical
    have hne : ∀ i, hB.eigenvalues i ≠ 0 := fun i h0 => hdet (by
      rw [hB.det_eq_prod_eigenvalues]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0]))
    rw [negInertia_eq_card_of_isHermitian hB, Fintype.card_subtype, ← Finset.prod_const,
      Finset.prod_filter, hB.det_eq_prod_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_pos fun i _ => ?_
    split_ifs with hi
    · simpa using hi
    · simpa using lt_of_le_of_ne (not_lt.1 hi) (hne i).symm

end Matrix
