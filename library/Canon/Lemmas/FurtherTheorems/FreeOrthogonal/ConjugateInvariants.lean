import Canon.Lemmas.QuantumGroup.FreeOrthogonal.Intertwiner
import Canon.LinearAlgebra.Matrix.FinKronecker
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Invariant vectors of a tensor product with the conjugate corepresentation

For an irreducible unitary corepresentation `v` and an invertible complex matrix `F` such that
`w = F v̄ F⁻¹` is unitary, the invariant vectors of `v ⊗ w` are the multiples of `∑ i, e_i ⊗ F e_i`,
and those of `w ⊗ v` the multiples of `∑ i, e_i ⊗ F̄⁻¹ e_i`.

## Main definitions

* `FurtherTheorems.CompactQuantumGroup.conjugateMat F v`: the matrix `F v̄ F⁻¹`.

## Main results

* `FurtherTheorems.CompactQuantumGroup.mem_intertwiners_conjugateMat_right`: the vectors of `v ⊗ w`.
* `FurtherTheorems.CompactQuantumGroup.mem_intertwiners_conjugateMat_left`: the vectors of `w ⊗ v`.
-/

open Matrix FreeOrth

noncomputable section

namespace FurtherTheorems.CompactQuantumGroup

variable {A : Type*} [CStarAlgebra A] {n m : ℕ}

/-- The matrix `F v̄ F⁻¹`, where `v̄` has the adjoints of the entries of `v` as entries. -/
def conjugateMat (F : GL (Fin n) ℂ) (v : Matrix (Fin n) (Fin n) A) : Matrix (Fin n) (Fin n) A :=
  scalarMat A (F : Matrix (Fin n) (Fin n) ℂ) * v.map star *
    scalarMat A ((F⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)

theorem transpose_conjugateMat (F : GL (Fin n) ℂ) (v : Matrix (Fin n) (Fin n) A) :
    (conjugateMat F v)ᵀ = scalarMat A ((F⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)ᵀ * star v *
      scalarMat A (F : Matrix (Fin n) (Fin n) ℂ)ᵀ := by
  ext i j
  simp only [conjugateMat, transpose_apply, mul_apply, scalarMat_apply, map_apply, star_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [mul_assoc, ← Algebra.commutes, mul_assoc, Algebra.commutes, mul_assoc]

theorem mem_intertwiners_one_finKron (v : Matrix (Fin n) (Fin n) A) (w : Matrix (Fin m) (Fin m) A)
    (t : Matrix (Fin (n * m)) (Fin 1) ℂ) :
    t ∈ intertwiners (1 : Matrix (Fin 1) (Fin 1) A) (finKron v w) ↔
      v * scalarMat A (Matrix.of fun i k => t (finProdFinEquiv (i, k)) 0) * wᵀ =
        scalarMat A (Matrix.of fun i k => t (finProdFinEquiv (i, k)) 0) := by
  have h : ∀ i k, (finKron v w * scalarMat A t) (finProdFinEquiv (i, k)) 0 =
      (v * scalarMat A (Matrix.of fun i k => t (finProdFinEquiv (i, k)) 0) * wᵀ) i k := by
    intro i k
    rw [mul_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [mul_apply, Finset.sum_mul, transpose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [finKron_apply, scalarMat_apply, scalarMat_apply, of_apply, mul_assoc, mul_assoc,
      Algebra.commutes]
  rw [mem_intertwiners, Matrix.mul_one, ← Matrix.ext_iff, ← Matrix.ext_iff]
  constructor
  · intro e i k
    rw [← h, ← e]
    rfl
  · intro e q l
    obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective q
    rw [Subsingleton.elim l 0, h, e]
    rfl

variable {v : Matrix (Fin n) (Fin n) A} (F : GL (Fin n) ℂ)

/-- **The invariant vectors of `v ⊗ F v̄ F⁻¹`**, for `v` irreducible, are the multiples of
`∑ i, e_i ⊗ F e_i`. -/
theorem mem_intertwiners_conjugateMat_right (hv : v ∈ unitary (Matrix (Fin n) (Fin n) A))
    (h : ∀ T ∈ intertwiners v v, ∃ c : ℂ, T = c • 1) (t : Matrix (Fin (n * n)) (Fin 1) ℂ) :
    t ∈ intertwiners (1 : Matrix (Fin 1) (Fin 1) A) (finKron v (conjugateMat F v)) ↔
      ∃ c : ℂ, ∀ i k, t (finProdFinEquiv (i, k)) 0 = c * (F : Matrix (Fin n) (Fin n) ℂ) k i := by
  obtain ⟨h₁, h₂⟩ := Unitary.mem_iff.1 hv
  rw [mem_intertwiners_one_finKron, transpose_conjugateMat]
  set T : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i k => t (finProdFinEquiv (i, k)) 0
  set H := (F : Matrix (Fin n) (Fin n) ℂ)ᵀ with hH
  set G := ((F⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)ᵀ
  have hHG : H * G = 1 := by
    rw [← transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, transpose_one]
  have hGH : G * H = 1 := by
    rw [← transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, transpose_one]
  have key : (∃ c : ℂ, T = c • H) ↔
      ∃ c : ℂ, ∀ i k, t (finProdFinEquiv (i, k)) 0 = c * (F : Matrix (Fin n) (Fin n) ℂ) k i :=
    exists_congr fun c => ⟨fun e i k => congrFun (congrFun e i) k, fun e => Matrix.ext e⟩
  rw [← key]
  constructor
  · intro e
    obtain ⟨c, hc⟩ := h (T * G) (by
      have e' := congrArg (· * scalarMat A G * v) e
      simp only [Matrix.mul_assoc] at e'
      rw [← Matrix.mul_assoc (scalarMat A H), ← scalarMat_mul, hHG, scalarMat_one, Matrix.one_mul,
        h₁, Matrix.mul_one] at e'
      rw [mem_intertwiners, scalarMat_mul, Matrix.mul_assoc, e'])
    exact ⟨c, by rw [← Matrix.mul_one T, ← hGH, ← Matrix.mul_assoc, hc, smul_mul, Matrix.one_mul]⟩
  · rintro ⟨c, e⟩
    have h₂' : v * star v = 1 := h₂
    rw [e, scalarMat_smul, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_assoc v, ← scalarMat_mul, hHG, scalarMat_one, Matrix.mul_one, h₂', Matrix.one_mul]

theorem map_star_scalarMat_mul (T : Matrix (Fin n) (Fin n) ℂ) (v : Matrix (Fin n) (Fin n) A) :
    (scalarMat A T * v).map star = scalarMat A (T.map star) * v.map star := by
  ext i j
  simp only [map_apply, mul_apply, star_sum, star_mul, scalarMat_apply, ← algebraMap_star_comm,
    Algebra.commutes]

theorem map_star_mul_scalarMat (T : Matrix (Fin n) (Fin n) ℂ) (v : Matrix (Fin n) (Fin n) A) :
    (v * scalarMat A T).map star = v.map star * scalarMat A (T.map star) := by
  ext i j
  simp only [map_apply, mul_apply, star_sum, star_mul, scalarMat_apply, ← algebraMap_star_comm,
    Algebra.commutes]

theorem scalarMat_val_inv_mul (B : GL (Fin n) ℂ) :
    scalarMat A ((B⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
      scalarMat A (B : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  rw [← scalarMat_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, scalarMat_one]

/-- The conjugate of `F v̄ F⁻¹` by `F̄⁻¹` is `v`. -/
theorem conjugateMat_conjugateMat (v : Matrix (Fin n) (Fin n) A) :
    conjugateMat (GeneralLinearGroup.map (starRingEnd ℂ) F⁻¹) (conjugateMat F v) = v := by
  let K := GeneralLinearGroup.map (n := Fin n) (starRingEnd ℂ)
  have h : (v.map star).map star = v := by ext; simp
  have h₁ : scalarMat A (K F⁻¹ : GL (Fin n) ℂ).1 * scalarMat A (F.1.map star) = 1 := by
    have := scalarMat_val_inv_mul (A := A) (K F)
    rwa [← map_inv] at this
  have h₂ : scalarMat A ((F⁻¹ : GL (Fin n) ℂ).1.map star) *
      scalarMat A ((K F⁻¹)⁻¹ : GL (Fin n) ℂ).1 = 1 := by
    have := scalarMat_val_inv_mul (A := A) (K F)
    rwa [← map_inv, ← inv_inv (K F), ← map_inv] at this
  rw [conjugateMat, conjugateMat, map_star_mul_scalarMat, map_star_scalarMat_mul, h,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, h₁, Matrix.one_mul, Matrix.mul_assoc, h₂,
    Matrix.mul_one]

/-- The conjugate of an irreducible matrix is irreducible. -/
theorem exists_eq_smul_one_conjugateMat (h : ∀ T ∈ intertwiners v v, ∃ c : ℂ, T = c • 1)
    (T : Matrix (Fin n) (Fin n) ℂ) (hT : T ∈ intertwiners (conjugateMat F v) (conjugateMat F v)) :
    ∃ c : ℂ, T = c • 1 := by
  have hF : scalarMat A F.1 * scalarMat A (F⁻¹ : GL (Fin n) ℂ).1 = 1 := by
    simpa using scalarMat_val_inv_mul (A := A) F⁻¹
  have e : scalarMat A ((F⁻¹ : GL (Fin n) ℂ).1 * T * F.1) * v.map star =
      v.map star * scalarMat A ((F⁻¹ : GL (Fin n) ℂ).1 * T * F.1) := by
    have hT' : scalarMat A T * conjugateMat F v = conjugateMat F v * scalarMat A T := hT
    replace hT' := congrArg (scalarMat A (F⁻¹ : GL (Fin n) ℂ).1 * · * scalarMat A F.1) hT'
    simp only [conjugateMat, Matrix.mul_assoc, scalarMat_val_inv_mul, Matrix.mul_one] at hT'
    simp only [← Matrix.mul_assoc, scalarMat_val_inv_mul, Matrix.one_mul] at hT'
    simpa only [scalarMat_mul, ← Matrix.mul_assoc] using hT'
  obtain ⟨c, hc⟩ := h (((F⁻¹ : GL (Fin n) ℂ).1 * T * F.1).map star) (by
    have e' := congrArg (fun M : Matrix (Fin n) (Fin n) A => M.map star) e
    have h' : (v.map star).map star = v := by ext; simp
    rwa [map_star_scalarMat_mul, map_star_mul_scalarMat, h'] at e')
  refine ⟨star c, ?_⟩
  have hc' : (F⁻¹ : GL (Fin n) ℂ).1 * T * F.1 = star c • 1 := by
    ext i j
    have := congrArg star (congrFun (congrFun hc i) j)
    simpa [one_apply, apply_ite] using this
  calc T = F.1 * ((F⁻¹ : GL (Fin n) ℂ).1 * T * F.1) * (F⁻¹ : GL (Fin n) ℂ).1 := by
        simp [← Matrix.mul_assoc]
    _ = star c • 1 := by
        rw [hc', Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← Units.val_mul, mul_inv_cancel,
          Units.val_one]

/-- **The invariant vectors of `F v̄ F⁻¹ ⊗ v`**, for `v` irreducible, are the multiples of
`∑ i, e_i ⊗ F̄⁻¹ e_i`. -/
theorem mem_intertwiners_conjugateMat_left
    (hw : conjugateMat F v ∈ unitary (Matrix (Fin n) (Fin n) A))
    (h : ∀ T ∈ intertwiners v v, ∃ c : ℂ, T = c • 1) (t : Matrix (Fin (n * n)) (Fin 1) ℂ) :
    t ∈ intertwiners (1 : Matrix (Fin 1) (Fin 1) A) (finKron (conjugateMat F v) v) ↔
      ∃ c : ℂ, ∀ i k, t (finProdFinEquiv (i, k)) 0 =
        c * star (((F⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) k i) := by
  have := mem_intertwiners_conjugateMat_right (GeneralLinearGroup.map (starRingEnd ℂ) F⁻¹) hw
    (exists_eq_smul_one_conjugateMat F h) t
  rw [conjugateMat_conjugateMat] at this
  exact this

end FurtherTheorems.CompactQuantumGroup
end
