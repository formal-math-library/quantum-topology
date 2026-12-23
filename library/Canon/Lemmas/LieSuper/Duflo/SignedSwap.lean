import Canon.Lemmas.LieSuper.Convolution

/-!
# The signed swap of the tensor square of an enveloping superalgebra

The symmetric braiding `a ⊗ b ↦ (-1)^(|a| |b|) b ⊗ a` of the tensor square of the universal
enveloping superalgebra `U(g)`, as a linear map of the plain tensor square.  The coproduct is
fixed by it, which is the cocommutativity of `U(g)` in the graded sense.
-/

namespace LieSuper

namespace UniversalEnveloping

open scoped TensorProduct

variable {R : Type*} {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  (g : LieSuperalgebraB R L)

/-- Every element of `U(g)` is the sum of an even and an odd element; induction along this. -/
theorem induction_of_mem_part {P : UniversalEnveloping g → Prop}
    (mem : ∀ (i : ZMod 2) (u : UniversalEnveloping g), u ∈ part g i → P u)
    (add : ∀ u v, P u → P v → P (u + v)) (u : UniversalEnveloping g) : P u :=
  DirectSum.Decomposition.inductionOn (part g) (mem 0 0 (Submodule.zero_mem _))
    (fun m => mem _ m m.2) (fun m m' => add m m') u

/-- The signed swap `a ⊗ b ↦ (-1)^(|a| |b|) b ⊗ a` of the tensor square of `U(g)`. -/
noncomputable def signedSwap :
    UniversalEnveloping g ⊗[R] UniversalEnveloping g →ₗ[R]
      UniversalEnveloping g ⊗[R] UniversalEnveloping g :=
  (GradedTensorProduct.of R (part g) (part g)).symm.toLinearMap ∘ₗ
    (GradedTensorProduct.comm (part g) (part g)).toLinearMap ∘ₗ
      (GradedTensorProduct.of R (part g) (part g)).toLinearMap

/-- The signed swap on homogeneous elements. -/
theorem signedSwap_tmul {i j : ZMod 2} {a b : UniversalEnveloping g} (ha : a ∈ part g i)
    (hb : b ∈ part g j) :
    signedSwap g (a ⊗ₜ[R] b) = (-1 : R) ^ (i.val * j.val) • (b ⊗ₜ[R] a) := by
  have h := GradedTensorProduct.comm_coe_tmul_coe (R := R) (part g) (part g)
    (⟨a, ha⟩ : part g i) (⟨b, hb⟩ : part g j)
  rw [uzpow_smul_eq (R := R)] at h
  simp only [signedSwap, LinearMap.comp_apply, LinearEquiv.coe_coe, AlgEquiv.toLinearMap_apply]
  rw [show GradedTensorProduct.of R (part g) (part g) (a ⊗ₜ[R] b) =
    (a ᵍ⊗ₜ[R] b : part g ᵍ⊗[R] part g) from rfl, h, map_smul, mul_comm j.val i.val]
  rfl

/-- The coproduct of `U(g)` is fixed by the signed swap: `U(g)` is cocommutative in the graded
sense. -/
theorem signedSwap_comul (u : UniversalEnveloping g) : signedSwap g (comul g u) = comul g u := by
  simp only [signedSwap, LinearMap.comp_apply, LinearEquiv.coe_coe, AlgEquiv.toLinearMap_apply,
    comul_apply, GradedTensorProduct.symm_of_of]
  rw [comm_comulAlgHom]

end UniversalEnveloping

end LieSuper
