import Canon.Algebra.Lie.BelavinDrinfeld.Trigonometric.Twisted
import Canon.Lemmas.Lie.TrigonometricRMatrix.InnerMonodromy
import Canon.Lemmas.Lie.TrigonometricRMatrix.PeriodicKernel
import Canon.Lemmas.Lie.TwistedRMatrix.GradedStep
import Mathlib.Algebra.BigOperators.Group.Finset.Interval

/-!
# The operators of the r-matrices of Coxeter automorphisms

The operator of the second leg of the r-matrix of an automorphism of order dividing `h` is the
kernel of a family on the grading by its eigenspaces: the family of the step that is the given
operator in the degrees below `h` and zero in the others.

## Main definitions

* `FurtherNotions.coxeterDegree`: the grading.
* `FurtherNotions.coxeterFamily`: the family.

## Main results

* `FurtherNotions.tensorOperator_comm_coxeterComponent`: the components of the Casimir tensor.
* `FurtherNotions.tensorOperator_comm_coxeterRMatrix`: the r-matrix.
-/

noncomputable section

open TensorProduct Module Module.End Complex LieAlgebra LieAlgebra.BelavinDrinfeld

namespace FurtherNotions

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {B : LinearMap.BilinForm ℂ g} {C : g ≃ₗ⁅ℂ⁆ g}
  {h : ℕ}

/-- The eigenvectors of `C` for the value `exp (2 π i n / h)`. -/
def coxeterDegree (C : g ≃ₗ⁅ℂ⁆ g) (h : ℕ) (n : ℤ) : Submodule ℂ g :=
  eigenspace (C : g →ₗ[ℂ] g) (exp (2 * Real.pi * I / h) ^ n)

/-- The degrees are a periodic grading for every form that the automorphism preserves. -/
theorem isPeriodicGrading_coxeterDegree [FiniteDimensional ℂ g] (hh : h ≠ 0)
    (hC : (C : g →ₗ[ℂ] g) ^ h = 1) (hBC : ∀ x y, B (C x) (C y) = B x y) :
    IsPeriodicGrading B h (coxeterDegree C h) :=
  { isPeriodicGrading_eigenspace C hh hC with
    form_eq_zero := fun {m n x y} hd hx hy ↦ by
      have h1 := hBC x y
      have hx : C x = _ := mem_eigenspace_iff.1 hx
      have hy : C y = _ := mem_eigenspace_iff.1 hy
      rw [hx, hy, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        ← zpow_add₀ (exp_ne_zero _), add_comm] at h1
      by_contra h0
      exact hd (((Complex.isPrimitiveRoot_exp h hh).zpow_eq_one_iff_dvd _).1
        (mul_right_cancel₀ h0 (h1.trans (one_mul _).symm))) }

/-- The operator of the second leg after a map of the second leg with a transpose. -/
theorem tensorOperator_comm_lTensor (hB_symm : B.IsSymm) {f f' : Module.End ℂ g}
    (hf : ∀ x y, B (f' x) y = B x (f y)) (t : g ⊗[ℂ] g) :
    B.tensorOperator (TensorProduct.comm ℂ g g (f.lTensor g t)) =
      B.tensorOperator (TensorProduct.comm ℂ g g t) * f' := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht, add_mul]
  | tmul x y =>
    refine LinearMap.ext fun z ↦ ?_
    simp only [LinearMap.lTensor_tmul, TensorProduct.comm_tmul,
      LinearMap.BilinForm.tensorOperator_tmul, Module.End.mul_apply]
    rw [hB_symm.eq, ← hf, hB_symm.eq]

/-- A sum over a symmetric interval of integers. -/
theorem sum_Icc_neg_eq {M : Type*} [AddCommGroup M] (f : ℤ → M) (D : ℕ) :
    ∑ n ∈ Finset.Icc (-(D : ℤ)) D, f n = f 0 + ∑ j ∈ Finset.Ico 1 (D + 1), (f j + f (-j)) := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Nat.cast_succ, Finset.sum_Icc_succ_eq_add_endpoints, ih,
      Finset.sum_Ico_succ_top (by omega : 1 ≤ D + 1)]
    push_cast
    abel

variable [FiniteDimensional ℂ g] (hV : IsPeriodicGrading B h (coxeterDegree C h))
  (hB : B.Nondegenerate) (hB_symm : B.IsSymm)
include hV hB hB_symm

/-- The operator of a component of the Casimir tensor is the projection to a degree. -/
theorem tensorOperator_comm_coxeterComponent (j : ℤ) :
    B.tensorOperator (TensorProduct.comm ℂ g g (coxeterComponent B C h j)) =
      gradingProj h (coxeterDegree C h) j := by
  have hbij : Function.Bijective B := (LinearMap.BilinForm.toDual B hB).bijective
  have hone : B.tensorOperator (TensorProduct.comm ℂ g g (casimirTensor B)) = 1 := by
    refine LinearMap.ext fun x ↦ hbij.1 (LinearMap.ext fun y ↦ ?_)
    rw [LinearMap.BilinForm.apply_tensorOperator_comm hB_symm,
      LinearMap.BilinForm.tensorOperator_casimirTensor hbij]
    rfl
  have hζ := Complex.isPrimitiveRoot_exp h hV.ne_zero
  set ζ := exp (2 * Real.pi * I / h) with hζdef
  have hζ0 : ζ ≠ 0 := exp_ne_zero _
  refine hV.hom_ext fun m x hx ↦ ?_
  rw [hV.gradingProj_apply hB hx]
  have hpow : ∀ k : ℕ, ((C : g →ₗ[ℂ] g) ^ k) x = (ζ ^ m) ^ k • x := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, mem_eigenspace_iff.1 hx, smul_smul,
        ← pow_succ]
  have hval : B.tensorOperator (TensorProduct.comm ℂ g g (coxeterComponent B C h j)) x =
      ((h : ℂ)⁻¹ * ∑ k ∈ Finset.range h, (ζ ^ (m - j)) ^ k) • x := by
    simp only [coxeterComponent, map_smul, map_sum,
      FurtherTheorems.TwistedTrigonometric.tensorOperator_comm_rTensor, hone, LinearMap.smul_apply,
      LinearMap.sum_apply, LinearMap.comp_apply, Module.End.one_apply, hpow]
    rw [mul_smul, Finset.sum_smul]
    refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
    have hexp : exp (-(2 * Real.pi * I * j * k / h)) = ((ζ ^ j) ^ k)⁻¹ := by
      rw [exp_neg, hζdef, ← exp_int_mul, ← exp_nat_mul]
      congr 2
      ring
    rw [smul_smul, hexp, zpow_sub₀ hζ0, div_pow, div_eq_inv_mul]
  rw [hval]
  split_ifs with hd
  · rw [(hζ.zpow_eq_one_iff_dvd _).2 hd]
    simp [hV.ne_zero]
  · have h1 : ζ ^ (m - j) ≠ 1 := fun e ↦ hd ((hζ.zpow_eq_one_iff_dvd _).1 e)
    have h2 : (ζ ^ (m - j)) ^ h = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
    have h3 := geom_sum_mul (ζ ^ (m - j)) h
    rw [h2, sub_self, mul_eq_zero] at h3
    rw [h3.resolve_right (sub_ne_zero.2 h1), mul_zero, zero_smul]

omit [FiniteDimensional ℂ g] hV hB hB_symm in
variable (h) in
/-- The family of operators of an endomorphism `θ` with the transpose `θ'` and an operator in degree
zero: the family of the step `θ` in the degrees below `h`. -/
def coxeterFamily (M : ℕ) (θ θ' R : Module.End ℂ g) : ℤ → Module.End ℂ g :=
  stepFamily M (fun n ↦ if n < h then θ else 0) (fun n ↦ if -(h : ℤ) < n then θ' else 0) (1 - R)

/-- The operator of the second leg of the r-matrix is the kernel of the family. -/
theorem tensorOperator_comm_coxeterRMatrix {H : LieSubalgebra ℂ g} (hH : ∀ x ∈ H, C x = x)
    {θ θ' : Module.End ℂ g} (hθ' : ∀ x y, B (θ' x) y = B x (θ y))
    (hθC : ∀ n, ∀ x ∈ coxeterDegree C h n, θ x ∈ coxeterDegree C h n) {M : ℕ} (hM : M ≠ 0)
    (hθ : θ ^ M = 0) (r₀ : H ⊗[ℂ] H) (u : ℂ) :
    B.tensorOperator (TensorProduct.comm ℂ g g (coxeterRMatrix B C h θ r₀ u)) =
      loopKernel h (coxeterDegree C h) (coxeterFamily h M θ θ' (B.tensorOperator
        (TensorProduct.comm ℂ g g
          (TensorProduct.map (H.incl : H →ₗ[ℂ] g) (H.incl : H →ₗ[ℂ] g) r₀)))) u := by
  set V := coxeterDegree C h
  set r := TensorProduct.map (H.incl : H →ₗ[ℂ] g) (H.incl : H →ₗ[ℂ] g) r₀ with hr
  set R := B.tensorOperator (TensorProduct.comm ℂ g g r)
  set ψ : Module.End ℂ g := ∑ k ∈ Finset.range M, θ ^ (k + 1) with hψ
  set ψ' : Module.End ℂ g := ∑ k ∈ Finset.range M, θ' ^ (k + 1) with hψ'
  have hfin : ∑ᶠ k : ℕ, θ ^ (k + 1) = ψ := by
    refine finsum_eq_sum_of_support_subset _ fun k hk ↦ ?_
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hle
    exact hk (pow_eq_zero_of_le (by omega) hθ)
  have hpow : ∀ k x y, B ((θ' ^ k) x) y = B x ((θ ^ k) y) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => intro x y; rw [pow_succ, pow_succ', Module.End.mul_apply, ih, hθ']; rfl
  have hψψ : ∀ x y, B (ψ' x) y = B x (ψ y) := fun x y ↦ by
    simp only [hψ, hψ', LinearMap.sum_apply, map_sum, hpow]
  -- the operators commute with the projections
  have hP : ∀ n, θ * gradingProj h V n = gradingProj h V n * θ := fun n ↦ hV.hom_ext fun m x hx ↦ by
    rw [Module.End.mul_apply, Module.End.mul_apply, hV.gradingProj_apply hB hx,
      hV.gradingProj_apply hB (hθC m x hx)]
    split_ifs <;> simp
  have hP' : ∀ n, gradingProj h V n * ψ' = ψ' * gradingProj h V n := fun n ↦ by
    refine LinearMap.ext fun x ↦ (LinearMap.BilinForm.toDual B hB).injective
      (LinearMap.ext fun y ↦ ?_)
    change B (gradingProj h V n (ψ' x)) y = B (ψ' (gradingProj h V n x)) y
    have hc : Commute ψ (gradingProj h V (-n)) :=
      Commute.sum_left _ _ _ fun k _ ↦ Commute.pow_left (hP (-n)) _
    rw [hV.form_gradingProj hB, hψψ, hψψ, hV.form_gradingProj hB]
    exact congrArg (B x) (LinearMap.congr_fun hc y)
  have hR : R * gradingProj h V 0 = R := by
    refine LinearMap.ext fun x ↦ ?_
    rw [Module.End.mul_apply]
    simp only [R, hr]
    induction r₀ using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
    | tmul a b =>
      have hb : (b : g) ∈ V 0 := mem_eigenspace_iff.2 (by simpa using hH b b.2)
      rw [TensorProduct.map_tmul, TensorProduct.comm_tmul, LinearMap.BilinForm.tensorOperator_tmul,
        LinearMap.BilinForm.tensorOperator_tmul, ← neg_zero, ← hV.form_gradingProj hB]
      exact congrArg (fun c ↦ B c x • _) (hV.gradingProj_apply_self hB hb)
  have hsum : ∑ k ∈ Finset.range M, θ ^ k = 1 + ψ := by
    have h1 := Finset.sum_range_succ (fun k ↦ θ ^ k) M
    rw [Finset.sum_range_succ', hθ, add_zero, pow_zero] at h1
    rw [← h1, add_comm]
  -- the corrections
  have h0 : loopCorrection h V (coxeterFamily h M θ θ' R) 0 = -R := by
    simp [loopCorrection, coxeterFamily, stepFamily, hR]
  have hpos : ∀ j ∈ Finset.Ico 1 h, loopCorrection h V (coxeterFamily h M θ θ' R) j =
      ψ * gradingProj h V j := fun j hj ↦ by
    rw [Finset.mem_Ico] at hj
    rw [loopCorrection, coxeterFamily, stepFamily, if_pos (by omega), if_pos (by omega),
      if_pos (by omega), hsum, add_sub_cancel_left]
  have hneg : ∀ j ∈ Finset.Ico 1 h, loopCorrection h V (coxeterFamily h M θ θ' R) (-j) =
      -(ψ' * gradingProj h V (-j)) := fun j hj ↦ by
    rw [Finset.mem_Ico] at hj
    rw [loopCorrection, coxeterFamily, stepFamily, if_neg (by omega), if_pos (by omega),
      if_pos (by omega), if_neg (by omega), sub_zero, neg_mul]
  have htail : loopTail h V (coxeterFamily h M θ θ' R) u = -R + ∑ j ∈ Finset.Ico 1 h,
      (loopExp h j u • (ψ * gradingProj h V j) -
        loopExp h (-j) u • (ψ' * gradingProj h V (-j))) := by
    have hh := hV.ne_zero
    rw [loopTail_eq_sum (D := h - 1) fun n x hx ↦ ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩, sum_Icc_neg_eq, h0,
      Nat.sub_add_cancel (by omega)]
    · refine congrArg₂ (· + ·) (by simp [loopExp]) (Finset.sum_congr rfl fun j hj ↦ ?_)
      rw [hpos j hj, hneg j hj, smul_neg, sub_eq_add_neg]
    · rw [coxeterFamily, stepFamily, if_pos (by omega), if_neg (by omega), LinearMap.sum_apply,
        Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (by omega)) fun k _ hk ↦ by simp [hk]]
      simp
    · rw [coxeterFamily, stepFamily, if_neg (by omega), if_pos (by omega), if_neg (by omega)]
      simp
  rw [loopKernel, htail, coxeterRMatrix]
  simp only [map_add, map_smul, map_sum, map_sub, hfin,
    FurtherTheorems.TwistedTrigonometric.tensorOperator_comm_rTensor,
    tensorOperator_comm_lTensor hB_symm hψψ, tensorOperator_comm_coxeterComponent hV hB hB_symm]
  have e1 : ∀ j : ℕ, loopExp h j u = exp (j * u / h) := fun j ↦ by simp [loopExp]
  have e2 : ∀ j : ℕ, loopExp h (-j) u = exp (-(j * u / h)) := fun j ↦ by
    simp only [loopExp, Int.cast_neg, Int.cast_natCast]
    ring_nf
  simp only [loopPrincipal, e1, e2, Finset.sum_sub_distrib, ← hP']
  change R + _ + _ = _
  simp only [Module.End.mul_eq_comp]
  abel

end FurtherNotions
