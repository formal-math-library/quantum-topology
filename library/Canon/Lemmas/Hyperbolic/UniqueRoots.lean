/-
Roots in torsion-free groups of orientation-preserving isometries of the hyperbolic plane.
-/
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.Tactic.Group

/-!
# Unique roots in `PSL(2, ℝ)`

In a group with an injective homomorphism to `PSL(2, ℝ)` and without elements of finite order but
`1`, roots are unique: two elements with the same power both commute with it, hence with each other.

## Main result

* `Hyperbolic.FuchsianSurface.isMulTorsionFree_of_injective`
-/

open Matrix
open scoped MatrixGroups

namespace Hyperbolic.FuchsianSurface

/-- Two matrices of size two that commute with a third, not scalar, commute with each other. -/
theorem commute_of_commute_of_not_scalar {K : Type*} [Field K] {A B C : Matrix (Fin 2) (Fin 2) K}
    (hC : ¬ (C 0 1 = 0 ∧ C 1 0 = 0 ∧ C 0 0 = C 1 1)) (hA : A * C = C * A) (hB : B * C = C * B) :
    A * B = B * A := by
  have key : ∀ M : Matrix (Fin 2) (Fin 2) K, M * C = C * M →
      M 0 1 * C 1 0 = M 1 0 * C 0 1 ∧ M 0 1 * (C 0 0 - C 1 1) = (M 0 0 - M 1 1) * C 0 1 ∧
        M 1 0 * (C 0 0 - C 1 1) = (M 0 0 - M 1 1) * C 1 0 := fun M h => by
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    have h10 := congrFun (congrFun h 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10
    exact ⟨by linear_combination h00, by linear_combination -h01, by linear_combination h10⟩
  obtain ⟨a1, a2, a3⟩ := key A hA
  obtain ⟨b1, b2, b3⟩ := key B hB
  obtain ⟨e1, e2, e3⟩ : A 0 1 * B 1 0 = A 1 0 * B 0 1 ∧
      A 0 1 * (B 0 0 - B 1 1) = (A 0 0 - A 1 1) * B 0 1 ∧
        A 1 0 * (B 0 0 - B 1 1) = (A 0 0 - A 1 1) * B 1 0 := by
    by_cases hq : C 0 1 = 0
    · by_cases hr : C 1 0 = 0
      · have hd : C 0 0 - C 1 1 ≠ 0 := fun h => hC ⟨hq, hr, sub_eq_zero.1 h⟩
        simp only [hq, hr, mul_zero, mul_eq_zero, hd, or_false] at a2 a3 b2 b3
        simp [a2, a3, b2, b3]
      · simp only [hq, mul_zero, mul_eq_zero, hr, or_false] at a1 b1
        simp only [a1, b1, mul_zero, zero_mul, true_and]
        exact mul_right_cancel₀ hr
          (by linear_combination -(A 1 0) * b3 + (B 1 0) * a3)
    · refine ⟨mul_right_cancel₀ hq ?_, mul_right_cancel₀ hq ?_, mul_right_cancel₀ hq ?_⟩
      · linear_combination -(A 0 1) * b1 + (B 0 1) * a1
      · linear_combination -(A 0 1) * b2 + (B 0 1) * a2
      · linear_combination -(A 1 0) * b2 + (A 0 0 - A 1 1) * b1 + (B 0 1) * a3
  refine Matrix.ext ?_
  simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · linear_combination e1
  · linear_combination -e2
  · linear_combination e3
  · linear_combination -e1

/-- In a subgroup of `PSL(2, ℝ)` without elements of finite order but `1`, roots are unique. -/
theorem isMulTorsionFree_of_injective {G : Type*} [Group G] (ρ : G →* PSL(2, ℝ))
    (hρ : Function.Injective ρ) (htf : ∀ (x : G) (n : ℕ), n ≠ 0 → x ^ n = 1 → x = 1) :
    IsMulTorsionFree G := by
  refine ⟨fun n hn a b hab => ?_⟩
  change a ^ n = b ^ n at hab
  rcases eq_or_ne (a ^ n) 1 with h1 | h1
  · rw [htf a n hn h1, htf b n hn (hab ▸ h1)]
  obtain ⟨C, hC⟩ := QuotientGroup.mk_surjective (ρ (a ^ n))
  have hdet : C 0 0 * C 1 1 - C 0 1 * C 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact C.2
  have hns : ¬ (C 0 1 = 0 ∧ C 1 0 = 0 ∧ C 0 0 = C 1 1) := fun ⟨hq, hr, hd⟩ => by
    refine h1 ((map_eq_one_iff ρ hρ).1 ?_)
    rw [← hC, QuotientGroup.eq_one_iff, Matrix.SpecialLinearGroup.mem_center_iff]
    refine ⟨C 0 0, ?_, ?_⟩
    · simp only [Fintype.card_fin]
      linear_combination hdet + C 0 0 * hd + C 1 0 * hq
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [hq, hr, hd]
  -- a lift of an element commuting with the power commutes with the lift of the power
  have hcomm : ∀ x : G, Commute x (a ^ n) → ∃ A : SL(2, ℝ), (A : PSL(2, ℝ)) = ρ x ∧
      (A : Matrix (Fin 2) (Fin 2) ℝ) * C = (C : Matrix (Fin 2) (Fin 2) ℝ) * A := fun x hx => by
    obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (ρ x)
    refine ⟨A, hA, ?_⟩
    have h : ((A * C : SL(2, ℝ)) : PSL(2, ℝ)) = ((C * A : SL(2, ℝ)) : PSL(2, ℝ)) := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, hA, hC, ← map_mul, ← map_mul, hx.eq]
    obtain ⟨r, hr, hrA⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 (QuotientGroup.eq.1 h)
    have hmul : C * A = A * C * ((A * C)⁻¹ * (C * A)) := by group
    have hmat := congrArg (fun M : SL(2, ℝ) => (M : Matrix (Fin 2) (Fin 2) ℝ)) hmul
    simp only [Matrix.SpecialLinearGroup.coe_mul] at hmat hrA
    rw [← hrA, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, Matrix.mul_smul,
      Matrix.mul_one] at hmat
    rcases sq_eq_one_iff.1 (by simpa using hr : r ^ 2 = 1) with rfl | rfl
    · simpa using hmat.symm
    · -- a sign would make the trace zero and the power an involution
      exfalso
      have htr : C 0 0 + C 1 1 = 0 := by
        have e00 := congrFun (congrFun hmat 0) 0
        have e01 := congrFun (congrFun hmat 0) 1
        have e10 := congrFun (congrFun hmat 1) 0
        have e11 := congrFun (congrFun hmat 1) 1
        simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul]
          at e00 e01 e10 e11
        have hA1 : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
          rw [← Matrix.det_fin_two]; exact A.2
        linear_combination -(C 0 0 + C 1 1) * hA1 + A 1 1 / 2 * e00 - A 1 0 / 2 * e01
          - A 0 1 / 2 * e10 + A 0 0 / 2 * e11
      refine h1 (htf (a ^ n) 2 two_ne_zero ((map_eq_one_iff ρ hρ).1 ?_))
      rw [map_pow, ← hC, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff,
        Matrix.SpecialLinearGroup.mem_center_iff]
      refine ⟨-1, by simp, ?_⟩
      rw [Matrix.SpecialLinearGroup.coe_pow, sq]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination -(C 0 0) * htr + hdet
      · linear_combination -(C 0 1) * htr
      · linear_combination -(C 1 0) * htr
      · linear_combination -(C 1 1) * htr + hdet
  obtain ⟨A, hA, hAC⟩ := hcomm a (Commute.self_pow a n)
  obtain ⟨B, hB, hBC⟩ := hcomm b (by rw [hab]; exact Commute.self_pow b n)
  have hab' : Commute a b := by
    refine hρ ?_
    rw [map_mul, map_mul, ← hA, ← hB, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
    exact congrArg QuotientGroup.mk
      (Subtype.ext (commute_of_commute_of_not_scalar hns hAC hBC))
  refine mul_inv_eq_one.1 (htf _ n hn ?_)
  rw [hab'.inv_right.mul_pow, inv_pow, hab, mul_inv_cancel]

end Hyperbolic.FuchsianSurface
