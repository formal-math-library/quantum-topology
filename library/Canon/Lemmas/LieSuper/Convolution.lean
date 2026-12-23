/-
The universal enveloping superalgebra as a coalgebra of Mathlib, and super-cocommutativity as a
rule of computation.
-/
import Canon.Lemmas.LieSuper.Coproduct
import Mathlib.RingTheory.Coalgebra.Convolution

/-!
# The convolution ring of the universal enveloping superalgebra

The coproduct and the counit make `U(g)` a coalgebra in the sense of Mathlib, so the linear maps
from `U(g)` to an algebra `A` form a ring under convolution, `WithConv (U(g) →ₗ[R] A)`.  The
convolution `LieSuper.UniversalEnveloping.convolve` and its powers `convPow` are the product and
the powers of this ring.

The coproduct is cocommutative in the graded sense.  In computations this is used through
`map_comul_eq_of_swap`: two linear maps `φ`, `ψ` on the tensor square with
`φ (a ⊗ b) = (-1)^(|a| |b|) ψ (b ⊗ a)` for homogeneous `a`, `b` agree on every coproduct.

* `LieSuper.UniversalEnveloping.coalgebra`: the coalgebra structure.
* `convolve_eq_mul`, `convPow_eq_pow`: convolution is the product of the convolution ring.
* `tensor_ext_of_mem_part`: linear maps on the tensor square are determined by their values on
  tensors of homogeneous elements.
* `map_comul_eq_of_swap`: super-cocommutativity.
-/

namespace LieSuper

namespace UniversalEnveloping

open scoped TensorProduct

section Coalgebra

variable {R : Type*} {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  (g : LieSuperalgebraB R L)

/-- The counit law on the left in the tensor form: `(ε ⊗ id) (Δ u) = 1 ⊗ u`. -/
theorem rTensor_counit_comul (u : UniversalEnveloping g) :
    (counit g).toLinearMap.rTensor (UniversalEnveloping g) (comul g u) = 1 ⊗ₜ[R] u := by
  have h := counit_convolve_id (g := g) u
  rw [convolve_apply] at h
  apply (TensorProduct.lid R (UniversalEnveloping g)).injective
  rw [TensorProduct.lid_tmul, one_smul]
  conv_rhs => rw [← h]
  generalize comul g u = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp [Algebra.smul_def]
  | add t t' ht ht' => simp only [map_add, ht, ht']

/-- The counit law on the right in the tensor form: `(id ⊗ ε) (Δ u) = u ⊗ 1`. -/
theorem lTensor_counit_comul (u : UniversalEnveloping g) :
    (counit g).toLinearMap.lTensor (UniversalEnveloping g) (comul g u) = u ⊗ₜ[R] 1 := by
  have h := id_convolve_counit (g := g) u
  rw [convolve_apply] at h
  apply (TensorProduct.rid R (UniversalEnveloping g)).injective
  rw [TensorProduct.rid_tmul, one_smul]
  conv_rhs => rw [← h]
  generalize comul g u = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp [Algebra.smul_def, Algebra.commutes]
  | add t t' ht ht' => simp only [map_add, ht, ht']

/-- The universal enveloping superalgebra with its coproduct and counit is a coalgebra. -/
noncomputable instance coalgebra : Coalgebra R (UniversalEnveloping g) where
  comul := comul g
  counit := (counit g).toLinearMap
  coassoc := by
    ext u
    simpa [LinearMap.rTensor, LinearMap.lTensor] using comul_coassoc (g := g) u
  rTensor_counit_comp_comul := by
    ext u
    simpa using rTensor_counit_comul g u
  lTensor_counit_comp_comul := by
    ext u
    simpa using lTensor_counit_comul g u

variable {A : Type*} [Ring A] [Algebra R A]

open WithConv in
/-- The convolution is the product of Mathlib's convolution ring. -/
theorem convolve_eq_mul (f h : UniversalEnveloping g →ₗ[R] A) :
    convolve g f h = (toConv f * toConv h).ofConv :=
  rfl

open WithConv in
/-- The convolution powers are the powers in Mathlib's convolution ring. -/
theorem convPow_eq_pow (f : UniversalEnveloping g →ₗ[R] A) (n : ℕ) :
    convPow g f n = (toConv f ^ n).ofConv := by
  induction n with
  | zero => rfl
  | succ n ih => rw [convPow_succ, ih, pow_succ']; rfl

end Coalgebra

section Cocommutative

variable {R : Type*} {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  {g : LieSuperalgebraB R L}

/-- Two linear maps on the tensor square of `U(g)` that agree on the tensors of homogeneous
elements are equal. -/
theorem tensor_ext_of_mem_part {M : Type*} [AddCommGroup M] [Module R M]
    {φ ψ : UniversalEnveloping g ⊗[R] UniversalEnveloping g →ₗ[R] M}
    (h : ∀ (i j : ZMod 2) (a b : UniversalEnveloping g), a ∈ part g i → b ∈ part g j →
      φ (a ⊗ₜ[R] b) = ψ (a ⊗ₜ[R] b)) : φ = ψ := by
  refine TensorProduct.ext' fun a b => ?_
  induction a using DirectSum.Decomposition.inductionOn (part g) with
  | zero => simp only [TensorProduct.zero_tmul, map_zero]
  | homogeneous c =>
    induction b using DirectSum.Decomposition.inductionOn (part g) with
    | zero => simp only [TensorProduct.tmul_zero, map_zero]
    | homogeneous d => exact h _ _ _ _ c.2 d.2
    | add d d' hd hd' => rw [TensorProduct.tmul_add, map_add, map_add, hd, hd']
  | add c c' hc hc' => rw [TensorProduct.add_tmul, map_add, map_add, hc, hc']

/-- **Super-cocommutativity of the coproduct, as a rule of computation.**  If two linear maps
`φ`, `ψ` on the tensor square of `U(g)` satisfy `φ (a ⊗ b) = (-1)^(|a| |b|) ψ (b ⊗ a)` for
homogeneous `a`, `b`, then they agree on the coproduct of every element. -/
theorem map_comul_eq_of_swap {M : Type*} [AddCommGroup M] [Module R M]
    {φ ψ : UniversalEnveloping g ⊗[R] UniversalEnveloping g →ₗ[R] M}
    (h : ∀ (i j : ZMod 2) (a b : UniversalEnveloping g), a ∈ part g i → b ∈ part g j →
      φ (a ⊗ₜ[R] b) = (-1 : R) ^ (i.val * j.val) • ψ (b ⊗ₜ[R] a))
    (u : UniversalEnveloping g) : φ (comul g u) = ψ (comul g u) := by
  have key : φ = ψ ∘ₗ (GradedTensorProduct.of R (part g) (part g)).symm.toLinearMap ∘ₗ
      (GradedTensorProduct.comm (part g) (part g)).toLinearMap ∘ₗ
      (GradedTensorProduct.of R (part g) (part g)).toLinearMap := by
    refine tensor_ext_of_mem_part fun i j a b ha hb => ?_
    have hc : (GradedTensorProduct.of R (part g) (part g)).symm
        (GradedTensorProduct.comm (part g) (part g)
          (GradedTensorProduct.of R (part g) (part g) (a ⊗ₜ[R] b))) =
        (-1 : R) ^ (i.val * j.val) • (b ⊗ₜ[R] a) := by
      have h0 := GradedTensorProduct.comm_coe_tmul_coe (R := R) (part g) (part g)
        (⟨a, ha⟩ : part g i) (⟨b, hb⟩ : part g j)
      rw [uzpow_smul_eq (R := R)] at h0
      change (GradedTensorProduct.of R (part g) (part g)).symm
        (GradedTensorProduct.comm (part g) (part g) (a ᵍ⊗ₜ[R] b)) = _
      rw [h0, map_smul, mul_comm]
      rfl
    rw [h i j a b ha hb, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply]
    change _ = ψ ((GradedTensorProduct.of R (part g) (part g)).symm
        (GradedTensorProduct.comm (part g) (part g)
          (GradedTensorProduct.of R (part g) (part g) (a ⊗ₜ[R] b))))
    rw [hc, map_smul]
  rw [key, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  change ψ ((GradedTensorProduct.of R (part g) (part g)).symm
    (GradedTensorProduct.comm (part g) (part g)
      (GradedTensorProduct.of R (part g) (part g) (comul g u)))) = _
  rw [comul_apply, LinearEquiv.apply_symm_apply, comm_comulAlgHom]

end Cocommutative

end UniversalEnveloping

end LieSuper
