import Canon.Lemmas.Lie.FixedPointFreePair.Fixed
import Canon.Lemmas.Lie.TwistedRMatrix.Formula
import Canon.Lemmas.Lie.TwistedRMatrix.PrincipalCoefficients

/-!
# The grading of a Coxeter automorphism

The eigenspaces of a Coxeter automorphism of a simple Lie algebra are a principal grading, with its
fixed subalgebra as the torus. Its simple weights enumerate the weights of degree one.

## Main results

* `FurtherNotions.isLoopTorus_coxeterDegree`: commuting fixed points of an automorphism of finite order.
* `FurtherNotions.IsCoxeterAutomorphism.pow_eq_one`: the automorphism has finite order.
* `FurtherNotions.IsCoxeterAutomorphism.isPrincipalGrading`: the grading.
* `FurtherNotions.coxeterWeightSpace_eq`: the weight spaces.
-/

noncomputable section

open Module Module.End Complex LieAlgebra LieAlgebra.BelavinDrinfeld

namespace FurtherNotions

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {C : g ≃ₗ⁅ℂ⁆ g} {h : ℕ} {H : LieSubalgebra ℂ g}

theorem mem_coxeterDegree {n : ℤ} {x : g} :
    x ∈ coxeterDegree C h n ↔ C x = exp (2 * Real.pi * I / h) ^ n • x := mem_eigenspace_iff

theorem mem_coxeterDegree_zero {x : g} : x ∈ coxeterDegree C h 0 ↔ C x = x := by
  rw [mem_coxeterDegree, zpow_zero, one_smul]

/-- Commuting fixed points of an automorphism of finite order are a torus of its degrees. -/
theorem isLoopTorus_coxeterDegree [FiniteDimensional ℂ g] [IsSimple ℂ g] (hh : h ≠ 0)
    (hC : (C : g →ₗ[ℂ] g) ^ h = 1) (hH : ∀ x, x ∈ H ↔ C x = x)
    (hlie : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ = 0) : IsLoopTorus h (coxeterDegree C h) H := by
  have hB := IsKilling.killingForm_nondegenerate ℂ g
  have hV : IsPeriodicGrading (killingForm ℂ g) h (coxeterDegree C h) :=
    isPeriodicGrading_coxeterDegree hh hC fun x y ↦ killingForm_of_equiv_apply ..
  refine ⟨hV, fun x hx ↦ mem_coxeterDegree_zero.2 ((hH x).1 hx), hlie, fun x hx a y hy ↦ ?_,
    fun x hx _ ↦ (hH x).2 (mem_coxeterDegree_zero.1 hx)⟩
  rw [maxGenEigenspace_ad_eq_of_fixed C (fun x y hx hy ↦ hlie x ((hH x).2 hx) y ((hH y).2 hy))
    (fun x hx h0 ↦ ?_) ((hH x).1 hx)] at hy
  · exact mem_eigenspace_iff.1 hy
  · exact hV.eq_zero_of_orthogonal hB (mem_coxeterDegree_zero.2 hx) fun y hy ↦
      h0 y (mem_coxeterDegree_zero.1 (by simpa using hy))

namespace IsCoxeterAutomorphism

variable (hC : IsCoxeterAutomorphism C h H)
include hC

theorem lieSpan_coxeterDegree : LieSubalgebra.lieSpan ℂ g (coxeterDegree C h 1 : Set g) = ⊤ := by
  rw [← hC.lieSpan_eq_top]
  congr 1
  ext x
  rw [SetLike.mem_coe, mem_coxeterDegree, zpow_one]
  rfl

/-- The order of a Coxeter automorphism divides its Coxeter number. -/
theorem pow_eq_one : (C : g →ₗ[ℂ] g) ^ h = 1 := by
  refine LinearMap.ext fun x ↦ ?_
  have hx : x ∈ LieSubalgebra.lieSpan ℂ g (coxeterDegree C h 1 : Set g) := by
    rw [hC.lieSpan_coxeterDegree]; trivial
  have hpow : ∀ (k : ℕ) (x y : g), ((C : g →ₗ[ℂ] g) ^ k) ⁅x, y⁆ =
      ⁅((C : g →ₗ[ℂ] g) ^ k) x, ((C : g →ₗ[ℂ] g) ^ k) y⁆ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      intro x y
      simp only [pow_succ', Module.End.mul_apply, ih]
      exact LieEquiv.map_lie C _ _
  induction hx using LieSubalgebra.lieSpan_induction with
  | mem x hx =>
    have hk : ∀ k : ℕ, ((C : g →ₗ[ℂ] g) ^ k) x = exp (2 * Real.pi * I / h) ^ k • x := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Module.End.mul_apply, ih, map_smul]
        change _ • C x = _
        rw [mem_coxeterDegree.1 hx, zpow_one, smul_smul, ← pow_succ]
    rw [hk, (Complex.isPrimitiveRoot_exp h hC.ne_zero).pow_eq_one, one_smul, Module.End.one_apply]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, map_add]
  | smul c x _ hx => rw [map_smul, hx, map_smul]
  | lie x y _ _ hx hy => rw [hpow, hx, hy]; rfl

/-- The degrees of a Coxeter automorphism are a principal grading. -/
theorem isPrincipalGrading [FiniteDimensional ℂ g] [IsSimple ℂ g] : IsPrincipalGrading h (coxeterDegree C h) H where
  toIsLoopTorus := isLoopTorus_coxeterDegree hC.ne_zero hC.pow_eq_one hC.mem_iff hC.lie_eq_zero
  mem_of_zero x hx := (hC.mem_iff x).2 (mem_coxeterDegree_zero.1 hx)
  lieSpan_one := hC.lieSpan_coxeterDegree

end IsCoxeterAutomorphism

/-- The weight spaces of an automorphism, for an element that represents the weight. -/
theorem coxeterWeightSpace_eq [FiniteDimensional ℂ g] {δ : Dual ℂ H} {t : g}
    (ht : ∀ k : H, killingForm ℂ g t k = δ k) (j : ℤ) :
    coxeterWeightSpace C h H j δ = loopWeight (coxeterDegree C h) H t j := by
  simp only [coxeterWeightSpace, loopWeight, ht, coxeterDegree, ← exp_int_mul]
  congr 3
  ring

end FurtherNotions
