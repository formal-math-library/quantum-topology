/-
The cohomological field theory of the Hodge class.
-/
import Canon.AlgebraicGeometry.Moduli.UnitalCohFT
import Canon.Lemmas.FurtherTheory.DeligneMumford.HodgeClass
import Mathlib.RingTheory.Nilpotent.Exp

/-!
# The theory of the Hodge class

The exponentials of the multiples of the first Chern class `λ₁` of the Hodge bundle form a
cohomological field theory with flat unit on a line, which is not constant.

## Main definitions

* `FurtherTheory.hodgeTheory hM t`: the theory `exp (t λ₁)`.

## Main results

* `integral_hodgeTheory_one_one`: its class on the curves of genus one has integral `t/24`.
-/

open AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli StableMappingClass.Recon

noncomputable section

namespace FurtherTheory

/-- Classes can be multiplied by rational numbers. -/
local instance (X : Type*) [TopologicalSpace X] : Module ℚ (ComplexCohomology X) :=
  Module.compHom _ (algebraMap ℚ ℂ)

/-- The pairing of the line is nondegenerate. -/
theorem nondegenerate_mul : (LinearMap.mul ℂ ℂ : LinearMap.BilinForm ℂ ℂ).Nondegenerate :=
  ⟨fun a ha => by simpa using ha 1, fun a ha => by simpa using ha 1⟩

/-- A basis of the line contracted with its dual basis. -/
theorem sum_mul_dualBasis {r : ℕ} (b : Module.Basis (Fin r) ℂ ℂ) :
    ∑ i, b i * LinearMap.BilinForm.dualBasis (LinearMap.mul ℂ ℂ) nondegenerate_mul b i = 1 := by
  conv_rhs => rw [← (LinearMap.BilinForm.dualBasis (LinearMap.mul ℂ ℂ) nondegenerate_mul
    b).sum_repr 1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.BilinForm.dualBasis_repr_apply]
  simp

/-- Pullbacks respect exponentials. -/
theorem pullback_exp_smul {X Y : Type 1} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (t : ℂ) {x : ComplexCohomology Y} (hx : IsNilpotent x) :
    ComplexCohomology.pullback f (IsNilpotent.exp (t • x)) =
      IsNilpotent.exp (t • ComplexCohomology.pullback f x) := by
  rw [IsNilpotent.map_exp (hx.smul t), map_smul]

/-- Multiples of pullbacks of nilpotent classes are nilpotent. -/
theorem isNilpotent_smul_pullback {X Y : Type 1} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (t : ℂ) {x : ComplexCohomology Y} (hx : IsNilpotent x) :
    IsNilpotent (t • ComplexCohomology.pullback f x) :=
  (hx.map (ComplexCohomology.pullback f)).smul t

variable {M : ModuliIntersectionData.{1}} (hM : M.IsDeligneMumford)
include hM

/-- **The theory of the Hodge class**: the exponential of a multiple of `λ₁`. -/
def hodgeTheory (t : ℂ) : UnitalCohFT M ℂ where
  isDeligneMumford := hM
  pairing := LinearMap.mul ℂ ℂ
  pairing_isSymm := ⟨fun a b => mul_comm a b⟩
  pairing_nondegenerate := nondegenerate_mul
  unit := 1
  omega g n := if 2 < 2 * g + n then (MultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).smulRight
    (IsNilpotent.exp (t • hodgeClass M g n)) else 0
  omega_relabel {g n} h σ v := by
    rw [if_pos h]
    simp only [MultilinearMap.smulRight_apply, MultilinearMap.mkPiAlgebra_apply, map_smul,
      Function.comp_apply, Equiv.prod_comp σ v]
    rw [pullback_exp_smul _ t (isNilpotent_hodgeClass hM h), pullback_relabel_hodgeClass hM h]
  omega_glueSep {g n g₁ n₁ g₂ n₂} h h' h₁ h₂ {r} b v := by
    subst h h'
    have hs : 2 < 2 * (g₁ + g₂) + (n₁ + n₂) := by omega
    rw [if_pos hs, if_pos h₁, if_pos h₂]
    simp only [MultilinearMap.smulRight_apply, MultilinearMap.mkPiAlgebra_apply, map_smul,
      smul_mul_smul_comm, ← Finset.sum_smul]
    rw [pullback_exp_smul _ t (isNilpotent_hodgeClass hM hs),
      pullback_exp_smul _ t (isNilpotent_hodgeClass hM h₁),
      pullback_exp_smul _ t (isNilpotent_hodgeClass hM h₂),
      pullback_glueSep_hodgeClass hM rfl rfl h₁ h₂, smul_add, IsNilpotent.exp_add_of_commute]
    · refine congrArg (· • _) ?_
      simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.cast_eq_self]
      rw [Fin.prod_univ_add, ← mul_one (_ * _), ← sum_mul_dualBasis b, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    · obtain ⟨a, ha⟩ := (isPureDegree_hodgeClass hM h₁).pullback (ContinuousMap.fst :
        C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₁ (n₁ + 1)))
      rw [ha, ComplexCohomology.of, DirectSum.lof_eq_of]
      exact ((commute_of_even ℂ even_two a _).smul_left t)
    · exact isNilpotent_smul_pullback _ t (isNilpotent_hodgeClass hM h₁)
    · exact isNilpotent_smul_pullback _ t (isNilpotent_hodgeClass hM h₂)
  omega_glueNonsep {g g' n} h h₁ {r} b v := by
    have hs : 2 < 2 * g + n := by omega
    rw [if_pos hs, if_pos h₁]
    simp only [MultilinearMap.smulRight_apply, MultilinearMap.mkPiAlgebra_apply, map_smul,
      Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, ← Finset.sum_smul, mul_assoc,
      ← Finset.mul_sum, sum_mul_dualBasis, mul_one]
    rw [pullback_exp_smul _ t (isNilpotent_hodgeClass hM hs),
      pullback_glueNonsep_hodgeClass hM h h₁]
  omega_forget {g n} h v := by
    rw [if_pos h, if_pos (show 2 < 2 * g + (n + 1) by omega)]
    simp only [MultilinearMap.smulRight_apply, MultilinearMap.mkPiAlgebra_apply, map_smul,
      Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, mul_one]
    rw [pullback_exp_smul _ t (isNilpotent_hodgeClass hM h), pullback_forget_hodgeClass hM h]
  omega_three u w := by
    have H := intersectionFacts_of_isDeligneMumford hM
    rw [if_pos (by norm_num), H.eq_zero_of_isPureDegree (by norm_num)
      (isPureDegree_hodgeClass hM (by norm_num)) (by norm_num), smul_zero, IsNilpotent.exp_zero]
    simp [Fin.prod_univ_three]
  omega_unstable h := if_neg (by omega)

/-- The class on the curves of genus one is not constant. -/
theorem integral_hodgeTheory_one_one (t : ℂ) :
    M.integral 1 1 ((hodgeTheory hM t).omega 1 1 fun _ => 1) = t / 24 := by
  have H := intersectionFacts_of_isDeligneMumford hM
  have h : 2 < 2 * 1 + 1 := by norm_num
  have h2 : (t • hodgeClass M 1 1) ^ 2 = 0 := by
    rw [smul_pow, H.eq_zero_of_isPureDegree h ((isPureDegree_hodgeClass hM h).pow 2) (by norm_num),
      smul_zero]
  have h0 : M.integral 1 1 1 = 0 := H.toIntegralFacts.eq_zero h isPureDegree_one (by norm_num)
  simp only [hodgeTheory, if_pos h, MultilinearMap.smulRight_apply,
    MultilinearMap.mkPiAlgebra_apply, Finset.prod_const_one, one_smul]
  rw [IsNilpotent.exp_eq_sum h2]
  simp [Finset.sum_range_succ, h0, integral_hodgeClass_one_one hM]
  ring

end FurtherTheory
