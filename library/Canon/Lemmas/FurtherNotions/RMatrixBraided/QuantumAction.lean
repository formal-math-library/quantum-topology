/-
The action of the h-adic quantum group of a Cartan datum on weight representations.
-/
import Canon.Lemmas.FurtherNotions.AdicTwist.Free
import Canon.Lemmas.QuantumGroup.HadicHighestGeneration
import Canon.Lemmas.QuantumGroup.UhWeightVector

/-!
# The action of the h-adic quantum group on weight representations

Let the form `B` take `τ` times the symmetrized Cartan matrix of a Cartan datum `D` as its values on
the simple roots. Then the operators of a weight representation are an action of the h-adic quantum
group `U_ħ(𝔤)` of `D` at `q = exp (τ ħ)`, and the completed tensor square of `U_ħ(𝔤)` acts on the
tensor product of two weight representations.

## Main definitions

* `FurtherNotions.simpleCoroot B α i`: the simple coroot `h i` in `𝔥`.
* `FurtherNotions.quantumAction hB M`: the action of `U_ħ(𝔤)` on a weight representation `M`.
* `FurtherNotions.tensorAction hB M N`: the action of `U_ħ(𝔤) ⊗̂ U_ħ(𝔤)` on `M ⊗ N`.
-/

open PowerSeries TensorProduct QuantumGroup QuantumGroup.HadicWeightRep

noncomputable section

namespace FurtherNotions

attribute [local instance] AdicTwist.isAdicComplete_of_free

/-- The series `exp (c ħ)` is `q ^ c`. -/
theorem exp_subst_C_mul_X (c : ℂ) : (exp ℂ).subst (C c * X) = (hadicPow c : ℂ⟦X⟧) := by
  change _ = rescale c (exp ℂ)
  rw [rescale_eq_subst, smul_eq_C_mul]

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*}
  {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)} {α : ι → Module.Dual ℂ 𝔥}

section Coroot

variable [IsCartanForm B α]

variable (B α) in
/-- The simple coroot `h i` in `𝔥`, with `(α i, γ) = ((α i, α i) / 2) γ (h i)` for all linear forms
`γ` on `𝔥`. -/
def simpleCoroot (i : ι) : 𝔥 :=
  (IsCartanForm.exists_coroot (B := B) (α := α) i).choose

/-- The pairing with a simple root is a multiple of the value at the simple coroot. -/
theorem root_apply (i : ι) (γ : Module.Dual ℂ 𝔥) :
    B (α i) γ = B (α i) (α i) / 2 * γ (simpleCoroot B α i) :=
  (IsCartanForm.exists_coroot (B := B) (α := α) i).choose_spec γ

end Coroot

variable {D : CartanDatum ι} {τ : ℂ} (hB : ∀ i j, B (α i) (α j) = τ * D.pairing i j)

include hB in
/-- Half the square length of a simple root is `d_i τ`. -/
theorem half_root_self (i : ι) : B (α i) (α i) / 2 = D.d i * τ := by
  rw [hB, CartanDatum.pairing, D.cartan_diag]
  push_cast
  ring

variable [IsCartanForm B α]

include hB in
/-- The values of the simple roots at the simple coroots are the Cartan matrix. -/
theorem root_simpleCoroot (i j : ι) : α j (simpleCoroot B α i) = D.cartan i j := by
  have h0 : B (α i) (α i) / 2 ≠ 0 :=
    div_ne_zero (IsCartanForm.root_self_ne_zero (B := B) i) two_ne_zero
  refine mul_left_cancel₀ h0 ((root_apply i (α j)).symm.trans ?_)
  rw [half_root_self hB, hB, CartanDatum.pairing]
  push_cast
  ring

include hB in
/-- The pairing of a weight with a simple root. -/
theorem pairing_root (l : Module.Dual ℂ 𝔥) (i : ι) :
    pairing B l (α i) = l (simpleCoroot B α i) * (D.d i * τ) := by
  have hs : B l (α i) = B (α i) l := (IsCartanForm.isSymm (B := B) (α := α)).eq _ _
  rw [pairing, hs, root_apply, half_root_self hB]
  ring

variable [DecidableEq ι] {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} [Fact (∀ i, α i ∈ Λ)]
  (M N : HadicWeightRep Λ B α)

/-- On a vector of weight `l` a series in `H (h i)` acts by its value at `l (h i)`. -/
theorem cartanEval_H_apply (i : ι) {l : Module.Dual ℂ 𝔥} {v : M.M} (hv : v ∈ weightSpace M.H l)
    (P : (Polynomial ℂ)⟦X⟧) : UhB.cartanEval ℂ (M.H (simpleCoroot B α i)) P v =
      UhB.cartanEval ℂ (C (l (simpleCoroot B α i)) : ℂ⟦X⟧) P • v :=
  UhB.cartanEval_apply_eq_smul (AlgHom.id ℂ⟦X⟧ (Module.End ℂ⟦X⟧ M.M)) (mem_weightSpace.1 hv _) P

include hB in
/-- The operators `K (± α i)` are `exp (± d_i τ ħ H (h i))`. -/
theorem cartanEval_H_exp (i : ι) :
    UhB.cartanEval ℂ (M.H (simpleCoroot B α i))
        ((exp (Polynomial ℂ)).subst (UhB.cartanArg ℂ (D.d i • (C τ : ℂ⟦X⟧)))) = M.K (α i) ∧
      UhB.cartanEval ℂ (M.H (simpleCoroot B α i))
        ((exp (Polynomial ℂ)).subst (-UhB.cartanArg ℂ (D.d i • (C τ : ℂ⟦X⟧)))) = M.K (-α i) := by
  have e (s : ℂ) (l : Module.Dual ℂ 𝔥) : UhB.cartanEval ℂ (C (l (simpleCoroot B α i)) : ℂ⟦X⟧)
      ((exp (Polynomial ℂ)).subst (UhB.cartanArg ℂ (C s : ℂ⟦X⟧))) =
        (hadicPow (l (simpleCoroot B α i) * s) : ℂ⟦X⟧) := by
    refine (UhB.cartanEval_algebraMap_exp (B := ℂ⟦X⟧) (C s) _).trans ?_
    rw [← exp_subst_C_mul_X, map_mul, mul_comm X, mul_assoc]
    rfl
  have hs : (D.d i • (C τ : ℂ⟦X⟧)) = C (D.d i * τ) := by
    rw [nsmul_eq_mul, map_mul, map_natCast]
  have hn : -UhB.cartanArg ℂ (C (D.d i * τ) : ℂ⟦X⟧) = UhB.cartanArg ℂ (C (-(D.d i * τ))) := by
    simp [UhB.cartanArg]
  rw [hs, hn]
  constructor <;> refine ext_of_iSup_weightSpace M.iSup_weightSpace fun l v hv => ?_
  · rw [cartanEval_H_apply M i hv, e, M.K_apply _ l v hv, pairing_root hB]
  · rw [cartanEval_H_apply M i hv, e, M.K_apply _ l v hv, pairing_neg_right, pairing_root hB,
      mul_neg]

include hB in
/-- The operators of a weight representation satisfy the relations of the quantum group. -/
theorem preEval_generators : ∀ r ∈ UhB.relators ℂ (C τ : ℂ⟦X⟧) D,
    UhB.preEval ℂ M.E M.F (fun i => M.H (simpleCoroot B α i)) r = 0 := by
  have hq (i : ι) : UhB.q ℂ (C τ) ^ D.d i = hadicPow (B (α i) (α i) / 2) := by
    rw [half_root_self hB, hadicPow_nat_mul]
    congr 1
    exact Units.ext ((congrArg (exp ℂ).subst (mul_comm X (C τ))).trans (exp_subst_C_mul_X τ))
  have hn {i j : ι} (hij : i ≠ j) :
      (D.serreExp i j : ℂ) = 1 - 2 * pairing B (α i) (α j) / B (α i) (α i) := by
    have h1 : ((D.serreExp i j : ℤ) : ℂ) = ((1 - D.cartan i j : ℤ) : ℂ) :=
      congrArg _ (Int.toNat_of_nonneg (by linarith [D.cartan_nonpos i j hij]))
    have h0 : B (α i) (α i) = 2 * (D.d i * τ) := by rw [← half_root_self hB]; ring
    have h2 := IsCartanForm.root_self_ne_zero (B := B) (α := α) i
    rw [h0] at h2
    rw [← Int.cast_natCast, h1, pairing_comm, pairing_root hB, root_simpleCoroot hB, h0,
      mul_left_comm, mul_div_cancel_right₀ _ h2, Int.cast_sub, Int.cast_one]
  refine UhB.preEval_eq_zero_of_relations M.E M.F _ (fun i j => ?_) (fun i j => ?_) (fun i j => ?_)
    (fun i => ?_) (fun i j hij => ?_) (fun i j hij => ?_) fun i j hij => ?_
  · refine ext_of_iSup_weightSpace M.iSup_weightSpace fun l v hv => ?_
    simp only [Module.End.mul_apply, mem_weightSpace.1 hv, map_smul]
    exact smul_comm _ _ _
  · rw [M.lie_H_E, root_simpleCoroot hB, map_intCast, Int.cast_smul_eq_zsmul]
  · rw [M.lie_H_F, root_simpleCoroot hB, map_intCast, Int.cast_smul_eq_zsmul]
  · have hs : (X : ℂ⟦X⟧) * (D.d i • (C τ : ℂ⟦X⟧)) = C (B (α i) (α i) / 2) * X := by
      rw [half_root_self hB, map_mul, map_natCast, nsmul_eq_mul, mul_comm]
    have h := M.lie_E_F i i
    rw [if_pos rfl, ← (cartanEval_H_exp hB M i).1, ← (cartanEval_H_exp hB M i).2,
      ← UhB.smul_cartanEval_cartanSeries, hs, ← neg_mul, ← map_neg, exp_subst_C_mul_X,
      exp_subst_C_mul_X] at h
    exact LinearMap.ext fun v => smul_right_injective M.M
      (qDiff_ne_zero (Λ := Λ) (B := B) (α := α) i) (LinearMap.congr_fun h v)
  · exact LinearMap.ext fun v => E_F_comm_apply M hij v
  · rw [hq]
    exact M.serre_E i j hij _ (hn hij)
  · rw [hq]
    exact M.serre_F i j hij _ (hn hij)

/-- **The action of the h-adic quantum group** `U_ħ(𝔤)` on a weight representation: the generators
`E_i`, `F_i` and `H_i` act by the operators `E i`, `F i` and `H (h i)`. -/
def quantumAction : UhB ℂ D (C τ) →ₐ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ M.M :=
  UhB.lift ℂ D (C τ) M.E M.F (fun i => M.H (simpleCoroot B α i)) (preEval_generators hB M)

@[simp]
theorem quantumAction_E (i : ι) : quantumAction hB M (UhB.E ℂ D (C τ) i) = M.E i :=
  UhB.lift_E _ _ _ (preEval_generators hB M) i

@[simp]
theorem quantumAction_F (i : ι) : quantumAction hB M (UhB.F ℂ D (C τ) i) = M.F i :=
  UhB.lift_F _ _ _ (preEval_generators hB M) i

@[simp]
theorem quantumAction_H (i : ι) :
    quantumAction hB M (UhB.H ℂ D (C τ) i) = M.H (simpleCoroot B α i) :=
  UhB.lift_H _ _ _ (preEval_generators hB M) i

@[simp]
theorem quantumAction_K (i : ι) :
    quantumAction hB M (UhB.K ℂ D (C τ) i : UhB ℂ D (C τ)) = M.K (α i) := by
  rw [UhB.K_val, UhB.map_cartan, quantumAction_H, (cartanEval_H_exp hB M i).1]

@[simp]
theorem quantumAction_K_inv (i : ι) :
    quantumAction hB M (((UhB.K ℂ D (C τ) i)⁻¹ : (UhB ℂ D (C τ))ˣ) : UhB ℂ D (C τ)) =
      M.K (-α i) := by
  rw [UhB.K_inv_val, UhB.map_cartan, quantumAction_H, (cartanEval_H_exp hB M i).2]

/-- **The action of the completed tensor square** of `U_ħ(𝔤)` on the tensor product of two weight
representations: `a ⊗̂ b` acts by `a` on the first factor and by `b` on the second. -/
def tensorAction : Hadic.completedTensor ℂ (UhB ℂ D (C τ)) (UhB ℂ D (C τ)) →ₐ[ℂ⟦X⟧]
    Module.End ℂ⟦X⟧ (M.M ⊗[ℂ⟦X⟧] N.M) :=
  Hadic.completionLift ℂ ((Module.endTensorEndAlgHom (R := ℂ⟦X⟧) (S := ℂ⟦X⟧) (A := ℂ⟦X⟧)).comp
    (Algebra.TensorProduct.map (quantumAction hB M) (quantumAction hB N)))

@[simp]
theorem tensorAction_tmul (a b : UhB ℂ D (C τ)) : tensorAction hB M N (Hadic.tmul ℂ a b) =
    TensorProduct.map (quantumAction hB M a) (quantumAction hB N b) :=
  Hadic.completionLift_toCompletion ℂ _ _

end FurtherNotions

end
