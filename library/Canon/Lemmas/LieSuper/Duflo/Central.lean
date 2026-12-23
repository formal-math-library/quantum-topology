import Canon.Lemmas.LieSuper.Convolution

/-!
# Even scalar maps are central in the convolution algebra

By super-cocommutativity, a linear map `U(s) → R` that vanishes on the odd part commutes with
every linear map `U(s) → A` in the convolution algebra.
-/

namespace LieSuper

namespace UniversalEnveloping

open scoped TensorProduct

section Central

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]
  (s : LieSuperalgebraB R W) {A : Type*} [Ring A] [Algebra R A]

/-- A scalar-valued map that vanishes on the odd part is central in the convolution algebra,
since the coproduct is cocommutative in the graded sense. -/
theorem commute_toConv_of_even (F : UniversalEnveloping s →ₗ[R] R)
    (hF : ∀ u ∈ part s 1, F u = 0) (f : WithConv (UniversalEnveloping s →ₗ[R] A)) :
    Commute (WithConv.toConv (Algebra.linearMap R A ∘ₗ F)) f := by
  have hcases : ∀ l : ZMod 2, l = 0 ∨ l = 1 := by decide
  have key : ∀ t : UniversalEnveloping s ⊗[R] UniversalEnveloping s,
      LinearMap.mul' R A (TensorProduct.map (Algebra.linearMap R A ∘ₗ F) f.ofConv
        ((GradedTensorProduct.of R (part s) (part s)).symm
          (GradedTensorProduct.comm (part s) (part s)
            (GradedTensorProduct.of R (part s) (part s) t)))) =
      LinearMap.mul' R A (TensorProduct.map f.ofConv (Algebra.linearMap R A ∘ₗ F) t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a b =>
      induction a using DirectSum.Decomposition.inductionOn (part s) with
      | zero => simp only [TensorProduct.zero_tmul, map_zero]
      | homogeneous a =>
        induction b using DirectSum.Decomposition.inductionOn (part s) with
        | zero => simp only [TensorProduct.tmul_zero, map_zero]
        | @homogeneous j b =>
          have h := GradedTensorProduct.comm_coe_tmul_coe (R := R) (part s) (part s) a b
          change GradedTensorProduct.comm (part s) (part s)
            (GradedTensorProduct.of R (part s) (part s)
              ((a : UniversalEnveloping s) ⊗ₜ[R] (b : UniversalEnveloping s))) = _ at h
          rw [h]
          rcases hcases j with rfl | rfl
          · rw [zero_mul, uzpow_zero, one_smul]
            change LinearMap.mul' R A (TensorProduct.map (Algebra.linearMap R A ∘ₗ F) f.ofConv
              ((b : UniversalEnveloping s) ⊗ₜ[R] (a : UniversalEnveloping s))) = _
            rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply,
              LinearMap.mul'_apply, LinearMap.comp_apply, Algebra.linearMap_apply]
            exact Algebra.commutes _ _
          · have hb : F (b : UniversalEnveloping s) = 0 := hF _ b.2
            rw [Units.smul_def, map_zsmul, map_zsmul, map_zsmul]
            change _ • LinearMap.mul' R A (TensorProduct.map (Algebra.linearMap R A ∘ₗ F)
              f.ofConv ((b : UniversalEnveloping s) ⊗ₜ[R] (a : UniversalEnveloping s))) = _
            rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply,
              LinearMap.mul'_apply, LinearMap.comp_apply, hb, map_zero, zero_mul, mul_zero,
              smul_zero]
        | add b b' hb hb' =>
          rw [TensorProduct.tmul_add]
          simp only [map_add] at hb hb' ⊢
          rw [hb, hb']
      | add a a' ha ha' =>
        rw [TensorProduct.add_tmul]
        simp only [map_add] at ha ha' ⊢
        rw [ha, ha']
    | add t t' ht ht' =>
      simp only [map_add] at ht ht' ⊢
      rw [ht, ht']
  apply WithConv.ofConv_injective
  ext u
  change LinearMap.mul' R A (TensorProduct.map (Algebra.linearMap R A ∘ₗ F) f.ofConv
      (comul s u)) =
    LinearMap.mul' R A (TensorProduct.map f.ofConv (Algebra.linearMap R A ∘ₗ F) (comul s u))
  rw [← key (comul s u), comul_apply, LinearEquiv.apply_symm_apply, comm_comulAlgHom]

end Central

end UniversalEnveloping

end LieSuper
