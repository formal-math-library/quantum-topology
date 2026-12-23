/-
Tangent vectors to square zero matrices of size three.
-/
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Square zero matrices of size three

A non-zero square zero matrix of size three is `u vᵀ` with `v ⬝ u = 0`, so it is the matrix unit
`(0, 1)` in a basis, and a traceless matrix tangent to the square zero matrices at it is its
commutator with another matrix: the smallest nilpotent orbit is all of them.

## Main results

* `GarsideBaxter.MooreTachikawa.SlThree.exists_vecMulVec_of_mul_self_eq_zero`: the rank one form.
* `GarsideBaxter.MooreTachikawa.SlThree.exists_conjugate_rootVector`: the root vector in a basis.
* `GarsideBaxter.MooreTachikawa.SlThree.exists_commutator_of_mul_self_eq_zero`: the tangent
  vectors.
-/

noncomputable section

open Matrix

namespace GarsideBaxter.MooreTachikawa.SlThree

variable {K : Type*} [Field K]

/-- A non-zero square zero matrix of size three has rank one. -/
theorem exists_vecMulVec_of_mul_self_eq_zero {X : Matrix (Fin 3) (Fin 3) K} (hX : X * X = 0)
    (hne : X ≠ 0) : ∃ u v, u ≠ 0 ∧ v ≠ 0 ∧ v ⬝ᵥ u = 0 ∧ X = vecMulVec u v := by
  let f := X.mulVecLin
  have hff : LinearMap.range f ≤ LinearMap.ker f := by
    rintro _ ⟨z, rfl⟩
    simp [f, mulVec_mulVec, hX]
  have h1 : Module.finrank K (LinearMap.range f) ≤ 1 := by
    have h := f.finrank_range_add_finrank_ker
    have h' := Submodule.finrank_mono hff
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    omega
  have h2 : LinearMap.range f ≠ ⊥ := fun h ↦ hne (Matrix.ext fun i j ↦ by
    simpa [f] using congrFun (LinearMap.congr_fun (LinearMap.range_eq_bot.1 h) (Pi.single j 1)) i)
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h2
  have hspan : LinearMap.range f = K ∙ u := by
    refine (Submodule.eq_of_le_of_finrank_le (by simpa using hu) ?_).symm
    rw [finrank_span_singleton hu0]
    exact h1
  have hv : ∀ j, ∃ c : K, c • u = f (Pi.single j 1) := fun j ↦
    Submodule.mem_span_singleton.1 (hspan.le (LinearMap.mem_range_self f _))
  choose v hv using hv
  have hXuv : X = vecMulVec u v := Matrix.ext fun i j ↦ by
    simpa [f, vecMulVec_apply, mul_comm] using (congrFun (hv j) i).symm
  have hv0 : v ≠ 0 := fun h ↦ hne (by rw [hXuv, h, vecMulVec_zero])
  refine ⟨u, v, hu0, hv0, ?_, hXuv⟩
  have h := hX
  rw [hXuv, vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_eq_zero] at h
  exact h.resolve_right fun h ↦ hne (hXuv.trans h)

/-- A non-zero square zero matrix is a conjugate of the root vector. -/
theorem exists_conjugate_rootVector {M : Matrix (Fin 3) (Fin 3) K} (hM : M * M = 0) (hne : M ≠ 0) :
    ∃ h : Matrix (Fin 3) (Fin 3) K, h.det = 1 ∧ (∃ p, h p 0 ≠ 0) ∧
      ∀ i j, M i j = h i 0 * h.adjugate 2 j := by
  obtain ⟨u, v, hu, hv, hvu, rfl⟩ := exists_vecMulVec_of_mul_self_eq_zero hM hne
  obtain ⟨p, hp⟩ := Function.ne_iff.1 hu
  obtain ⟨q, hq⟩ := Function.ne_iff.1 hv
  let a : Fin 3 → K := Pi.single p (u p)⁻¹
  let w : Fin 3 → K := v ⨯₃ a
  let z : Fin 3 → K := Pi.single q (v q)⁻¹
  have hua : u ⬝ᵥ a = 1 := by simp [a, mul_inv_cancel₀ hp]
  have huw : u ⨯₃ w = v := by
    funext i
    rw [dotProduct_comm] at hvu
    simp [dotProduct, Fin.sum_univ_three] at hua hvu
    fin_cases i <;> simp [w, cross_apply]
    · linear_combination v 0 * hua - a 0 * hvu
    · linear_combination v 1 * hua - a 1 * hvu
    · linear_combination v 2 * hua - a 2 * hvu
  let h : Matrix (Fin 3) (Fin 3) K := (Matrix.of ![u, w, z])ᵀ
  have hrow : ∀ j, h.adjugate 2 j = v j := fun j ↦ by
    rw [← congrFun huw j, adjugate_fin_three]
    fin_cases j <;> simp [h, cross_apply] <;> ring
  refine ⟨h, ?_, ⟨p, by simpa [h] using hp⟩, fun i j ↦ ?_⟩
  · have h1 : ∑ k, h.adjugate 2 k * h k 2 = h.det := by
      simpa [Matrix.mul_apply] using congrFun (congrFun (adjugate_mul h) 2) 2
    rw [← h1]
    simp only [hrow]
    show v ⬝ᵥ z = 1
    simp [z, mul_inv_cancel₀ hq]
  · rw [hrow]
    simp [h, vecMulVec_apply]

/-- A traceless matrix tangent to the square zero matrices is a commutator with the point. -/
theorem exists_commutator_of_mul_self_eq_zero {X D : Matrix (Fin 3) (Fin 3) K} (hX : X * X = 0)
    (hne : X ≠ 0) (hD : D * X + X * D = 0) (htr : D.trace = 0) :
    ∃ η, D = X * η - η * X := by
  obtain ⟨u, v, hu, hv, hvu, rfl⟩ := exists_vecMulVec_of_mul_self_eq_zero hX hne
  obtain ⟨p, hp⟩ := Function.ne_iff.1 hu
  obtain ⟨q, hq⟩ := Function.ne_iff.1 hv
  let a : Fin 3 → K := Pi.single p (u p)⁻¹
  let z₀ : Fin 3 → K := Pi.single q (v q)⁻¹
  let z := z₀ - (a ⬝ᵥ z₀) • u
  have hau : a ⬝ᵥ u = 1 := by simp [a, inv_mul_cancel₀ hp]
  have hvz : v ⬝ᵥ z = 1 := by
    simp [z, dotProduct_sub, hvu, z₀, mul_inv_cancel₀ hq]
  have haz : a ⬝ᵥ z = 0 := by simp [z, dotProduct_sub, hau]
  let w := a ⨯₃ v
  let b := u ⨯₃ z
  have hbw : b ⬝ᵥ w = 1 := by
    rw [cross_dot_cross, dotProduct_comm u, hau, dotProduct_comm z, hvz, dotProduct_comm u, hvu]
    simp
  let N : Matrix (Fin 3) (Fin 3) K := (Matrix.of ![u, z, w])ᵀ
  let R : Matrix (Fin 3) (Fin 3) K := Matrix.of ![a, v, b]
  have hRN : R * N = 1 := by
    ext i j
    have : (R * N) i j = (![a, v, b] i) ⬝ᵥ (![u, z, w] j) := rfl
    rw [this]
    fin_cases i <;> fin_cases j <;>
      simp [hau, haz, hvu, hvz, hbw, w, b, dot_self_cross, dot_cross_self,
        dotProduct_comm (u ⨯₃ z)]
  have hNR : N * R = 1 := mul_eq_one_comm.1 hRN
  let X₀ : Matrix (Fin 3) (Fin 3) K := !![0, 1, 0; 0, 0, 0; 0, 0, 0]
  have hXN : vecMulVec u v = N * X₀ * R := by
    ext i j
    simp [N, R, X₀, Matrix.mul_apply, Fin.sum_univ_three, vecMulVec_apply]
  let D₀ := R * D * N
  have hD₀ : D₀ * X₀ + X₀ * D₀ = 0 := by
    have h := congrArg (fun M ↦ R * M * N) hD
    simp only [hXN, mul_add, add_mul, mul_zero, zero_mul, Matrix.mul_assoc] at h
    simpa only [D₀, ← Matrix.mul_assoc, hRN, Matrix.one_mul, Matrix.mul_assoc _ R N,
      Matrix.mul_one] using h
  have htr₀ : D₀.trace = 0 := by
    rw [trace_mul_cycle, hNR, Matrix.one_mul, htr]
  have hback : D = N * D₀ * R := by
    simp only [D₀, ← Matrix.mul_assoc, hNR, Matrix.one_mul]
    rw [Matrix.mul_assoc, hNR, Matrix.mul_one]
  let η₀ : Matrix (Fin 3) (Fin 3) K :=
    !![-D₀ 0 1, 0, 0; D₀ 0 0, 0, D₀ 0 2; -D₀ 2 1, 0, 0]
  have hD₀η : D₀ = X₀ * η₀ - η₀ * X₀ := by
    have h00 := congrFun (congrFun hD₀ 0) 0
    have h01 := congrFun (congrFun hD₀ 0) 1
    have h02 := congrFun (congrFun hD₀ 0) 2
    have h21 := congrFun (congrFun hD₀ 2) 1
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply] at h00 h01 h02 h21
    simp [X₀, Fin.sum_univ_three] at h00 h01 h02 h21
    rw [Matrix.trace_fin_three] at htr₀
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X₀, η₀, h00, h02, h21]
    · linear_combination h01
    · linear_combination htr₀ - h01
  refine ⟨N * η₀ * R, hback.trans ?_⟩
  have hR : ∀ M, R * (N * M) = M := fun M ↦ by rw [← Matrix.mul_assoc, hRN, Matrix.one_mul]
  rw [hXN, hD₀η]
  simp only [mul_sub, sub_mul, Matrix.mul_assoc, hR]

end GarsideBaxter.MooreTachikawa.SlThree
