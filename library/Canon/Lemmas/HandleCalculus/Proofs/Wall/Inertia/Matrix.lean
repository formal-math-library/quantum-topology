/-
The numbers of squares of an integral form with a basis.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Inertia.Squares
import Canon.Lemmas.Inertia.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.RingTheory.Localization.Integer

/-!
# The squares of an integral matrix

A symmetric integral matrix becomes diagonal in rationally independent integral coordinates.  So the
numbers of positive and negative squares of an integral form with a finite basis are the numbers of
positive and negative eigenvalues of its matrix.

## Main results

* `HandleCalculus.Wall.hasSquares_of_linearEquiv`
-/

open Matrix Module

namespace HandleCalculus.Wall

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A symmetric integral matrix becomes diagonal in integral coordinates that are rationally
independent. -/
theorem exists_transpose_mul_mul_eq_diagonal {A : Matrix ι ι ℤ} (hA : A.IsSymm) :
    ∃ (Z : Matrix ι ι ℤ) (d : ι → ℤ), Z.det ≠ 0 ∧ Zᵀ * A * Z = diagonal d := by
  let B : LinearMap.BilinForm ℚ (ι → ℚ) := Matrix.toBilin' (A.map (Int.cast : ℤ → ℚ))
  have hB : LinearMap.IsSymm B := ⟨fun x y => by
    simp only [B, Matrix.toBilin'_apply', RingHom.id_apply]
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm, ← transpose_map, hA.eq]⟩
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis hB
  let e := b.indexEquiv (Pi.basisFun ℚ ι)
  let c : Basis ι ℚ (ι → ℚ) := b.reindex e
  have hc : ∀ i j, i ≠ j → B (c i) (c j) = 0 := fun i j h => by
    simpa [c] using hb (fun h' => h (e.symm.injective h'))
  obtain ⟨N, hN⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun p : ι × ι => c p.2 p.1
  choose z hz using hN
  let Z : Matrix ι ι ℤ := Matrix.of fun i j => z (i, j)
  have hZ : Z.map (Int.castRingHom ℚ) = ((N : ℤ) : ℚ) • (Pi.basisFun ℚ ι).toMatrix c := by
    ext i j
    exact (hz (i, j)).trans (zsmul_eq_mul _ _)
  have hN0 : ((N : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero N.2)
  have hZA : ∀ i j, (((Zᵀ * A * Z) i j : ℤ) : ℚ) = ((N : ℤ) : ℚ) ^ 2 * B (c i) (c j) :=
    fun i j => by
      have h : ∀ i k, ((Z k i : ℤ) : ℚ) = ((N : ℤ) : ℚ) * c i k := fun i k =>
        (hz (k, i)).trans (zsmul_eq_mul _ _)
      simp only [B, Matrix.toBilin'_apply, Matrix.mul_apply, Matrix.transpose_apply, Int.cast_sum,
        Int.cast_mul, h, Matrix.map_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      ring
  refine ⟨Z, fun i => (Zᵀ * A * Z) i i, fun h => ?_, ?_⟩
  · have h1 := congrArg Matrix.det hZ
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h, map_zero, det_smul] at h1
    exact mul_ne_zero (pow_ne_zero _ hN0) (Matrix.isUnit_det_of_right_inverse
      ((Pi.basisFun ℚ ι).toMatrix_mul_toMatrix_flip c)).ne_zero h1.symm
  · ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · rw [diagonal_apply_ne _ hij]
      have := hZA i j
      rw [hc i j hij, mul_zero] at this
      exact_mod_cast this

variable {V : Type*} [AddCommGroup V] [Module ℤ V] {A : Matrix ι ι ℤ} (e : V ≃ₗ[ℤ] (ι → ℤ))
  {Q : LinearMap.BilinForm ℤ V}

/-- One half of `hasSquares_of_linearEquiv`. -/
private theorem isGreatest_posInertia (hA : A.IsSymm) (hQ : ∀ x y, Q x y = e x ⬝ᵥ A *ᵥ e y) :
    IsGreatest {n | ∃ v : Fin n → V, IsPositiveFamily Q v}
      (A.map (Int.cast : ℤ → ℝ)).posInertia := by
  obtain rfl : ‹Module ℤ V› = AddCommGroup.toIntModule V := Subsingleton.elim _ _
  obtain ⟨Z, d, hZ, hd⟩ := exists_transpose_mul_mul_eq_diagonal hA
  have hp : (A.map (Int.cast : ℤ → ℝ)).posInertia = Fintype.card {i // 0 < d i} := by
    have hA' : (A.map (Int.cast : ℤ → ℝ)).IsHermitian := by
      rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, ← transpose_map, hA.eq]
    have hdet : IsUnit (Z.map (Int.cast : ℤ → ℝ)).det := by
      rw [← Int.cast_det]
      exact (Int.cast_ne_zero.2 hZ).isUnit
    rw [← hA'.posInertia_congr _ hdet]
    have h := congrArg (fun M : Matrix ι ι ℤ => M.map (Int.castRingHom ℝ)) hd
    simp only [Matrix.map_mul, transpose_map] at h
    refine (congrArg posInertia h).trans ?_
    rw [diagonal_map (map_zero _), posInertia_diagonal]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => Int.cast_pos)
  have hZa : ∀ a : ι → ℤ, Zᵀ *ᵥ (A *ᵥ (Z *ᵥ a)) = fun i => d i * a i := fun a => by
    rw [mulVec_mulVec, mulVec_mulVec, hd]
    exact funext fun i => mulVec_diagonal _ _ i
  have hQZ : ∀ x a, e x = Z *ᵥ a → Q x x = ∑ i, d i * a i * a i := fun x a h => by
    rw [hQ, h, ← vecMul_transpose, ← dotProduct_mulVec, vecMul_transpose, hZa, dotProduct_comm]
    rfl
  rw [hp]
  constructor
  · let f := (Fintype.equivFin {i // 0 < d i}).symm
    refine ⟨fun k => e.symm (Z *ᵥ Pi.single (f k : ι) 1), fun c hc => ?_⟩
    let a : ι → ℤ := ∑ k, c k • Pi.single (f k : ι) 1
    have ha : ∀ k, a (f k) = c k := fun k => by
      simp [a, Finset.sum_apply, Pi.single_apply, Subtype.ext_iff.symm]
    have ha' : ∀ i, ¬ 0 < d i → a i = 0 := fun i hi => by
      simp only [a, Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [if_neg, smul_zero]
      rintro rfl
      exact hi (f k).2
    rw [hQZ _ a (by
      rw [Fintype.linearCombination_apply, map_sum, mulVec_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_smul, e.apply_symm_apply, mulVec_smul])]
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hc
    refine Finset.sum_pos' (fun i _ => ?_) ⟨f k, Finset.mem_univ _, ?_⟩
    · by_cases hi : 0 < d i
      · rw [mul_assoc]
        exact mul_nonneg hi.le (mul_self_nonneg _)
      · simp [ha' i hi]
    · rw [ha, mul_assoc]
      exact mul_pos (f k).2 (mul_self_pos.2 hk)
  · rintro n ⟨v, hv⟩
    let L : (Fin n → ℤ) →ₗ[ℤ] ({i // 0 < d i} → ℤ) := (LinearMap.funLeft ℤ ℤ Subtype.val).comp
      ((Zᵀ * A).mulVecLin.comp (e.toLinearMap.comp (Fintype.linearCombination ℤ v)))
    have hL : Function.Injective L := (injective_iff_map_eq_zero L).2 fun c hc => by
      by_contra h0
      have hpos := hv c h0
      set x := Fintype.linearCombination ℤ v c
      have hx : ∀ i, 0 < d i → (Zᵀ *ᵥ (A *ᵥ e x)) i = 0 := fun i hi => by
        rw [mulVec_mulVec]
        exact congrFun hc ⟨i, hi⟩
      let a := Z.adjugate *ᵥ e x
      have ha : e (Z.det • x) = Z *ᵥ a := by
        rw [mulVec_mulVec, mul_adjugate, map_smul, smul_mulVec, one_mulVec]
      have h1 := hQZ _ a ha
      have h2 : ∀ i, 0 < d i → d i * a i = 0 := fun i hi => by
        have h := congrFun (hZa a) i
        rw [← ha, map_smul, mulVec_smul, mulVec_smul, Pi.smul_apply, hx i hi, smul_zero] at h
        exact h.symm
      have h3 : ∑ i, d i * a i * a i ≤ 0 := Finset.sum_nonpos fun i _ => by
        by_cases hi : 0 < d i
        · rw [h2 i hi, zero_mul]
        · rw [mul_assoc]
          exact mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hi) (mul_self_nonneg _)
      rw [← h1, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
        ← mul_assoc] at h3
      exact h3.not_gt (mul_pos (mul_self_pos.2 hZ) hpos)
    simpa using LinearMap.finrank_le_finrank_of_injective hL

/-- **The squares of an integral form are those of its matrix.** -/
theorem hasSquares_of_linearEquiv (hA : A.IsSymm) (hQ : ∀ x y, Q x y = e x ⬝ᵥ A *ᵥ e y) :
    HasSquares Q (A.map (Int.cast : ℤ → ℝ)).posInertia
      (A.map (Int.cast : ℤ → ℝ)).negInertia := by
  refine ⟨isGreatest_posInertia e hA hQ, ?_⟩
  have h := isGreatest_posInertia e (A := -A) (Q := -Q) (by rw [IsSymm, transpose_neg, hA.eq])
    fun x y => by simp [hQ, neg_mulVec]
  rwa [show (-A).map (Int.cast : ℤ → ℝ) = -A.map (Int.cast : ℤ → ℝ) by ext; simp,
    ← negInertia_eq_posInertia_neg] at h

end HandleCalculus.Wall
