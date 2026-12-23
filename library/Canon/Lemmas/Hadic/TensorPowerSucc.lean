/-
The completed tensor power of order `n + 1` over a power series ring as a completed tensor
product.
-/
import Canon.Lemmas.Hadic.TensorPower
import Mathlib.LinearAlgebra.TensorPower.Basic

/-!
# Completed tensor powers, one factor at a time

For algebras `S` and `A` over the power series ring `k⟦X⟧`, the completed tensor product of the
completion of `S` with `A` is the completed tensor product of `S` with `A`
(`Hadic.completedTensorCompletionEquiv`), and the tensor power of `A` indexed by `Fin (n + 1)`
is the tensor product of the tensor power indexed by `Fin n` with `A`
(`Hadic.piTensorSuccEquiv`), as algebras.  Hence the completion of the tensor power of order
`n + 1` is the completed tensor product of the completion of the tensor power of order `n` with
`A` (`Hadic.completionPiTensorSuccEquiv`): the completed tensor powers formed in one step are
those formed one factor at a time.
-/

open PowerSeries TensorProduct

namespace Hadic

variable (k : Type*) [CommRing k]

section Tensor

variable (S A : Type*) [Ring S] [Algebra k⟦X⟧ S] [Ring A] [Algebra k⟦X⟧ A]

/-- The values of the extension to the completion of `S` of the map `s ↦ s ⊗̂ 1` into `S ⊗̂ A`
commute with the elements `1 ⊗̂ a`. -/
theorem commute_completionLift_inl_inr (x : completion k S) (a : A) :
    Commute (completionLift k (inl k S A) x) (inr k S A a) := by
  have h : LinearMap.mulRight k⟦X⟧ (inr k S A a) ∘ₗ (completionLift k (inl k S A)).toLinearMap =
      LinearMap.mulLeft k⟦X⟧ (inr k S A a) ∘ₗ (completionLift k (inl k S A)).toLinearMap :=
    completion_linearMap_ext k fun s =>
      (congrArg (· * inr k S A a) (completionLift_toCompletion k (inl k S A) s)).trans
        (((inl_mul_inr k s a).trans (inr_mul_inl k s a).symm).trans
          (congrArg (inr k S A a * ·) (completionLift_toCompletion k (inl k S A) s)).symm)
  exact LinearMap.congr_fun h x

/-- The algebra map `Ŝ ⊗̂ A → S ⊗̂ A` from the completed tensor product of the completion of `S`
with `A`, which sends `ŝ ⊗̂ a`, for the image `ŝ` of an element `s` of `S`, to `s ⊗̂ a`. -/
noncomputable def completedTensorOfCompletion :
    completedTensor k (completion k S) A →ₐ[k⟦X⟧] completedTensor k S A :=
  completedTensorLift k (completionLift k (inl k S A)) (inr k S A)
    (commute_completionLift_inl_inr k S A)

/-- The value of `completedTensorOfCompletion` on `x ⊗̂ 1`. -/
theorem completedTensorOfCompletion_inl (x : completion k S) :
    completedTensorOfCompletion k S A (inl k (completion k S) A x) =
      completionLift k (inl k S A) x :=
  (completedTensorLift_tmul k _ _ (commute_completionLift_inl_inr k S A) x 1).trans
    ((congrArg (completionLift k (inl k S A) x * ·) (map_one (inr k S A))).trans (mul_one _))

/-- The value of `completedTensorOfCompletion` on `1 ⊗̂ a`. -/
theorem completedTensorOfCompletion_inr (a : A) :
    completedTensorOfCompletion k S A (inr k (completion k S) A a) = inr k S A a :=
  (completedTensorLift_tmul k _ _ (commute_completionLift_inl_inr k S A) 1 a).trans
    ((congrArg (· * inr k S A a) (map_one (completionLift k (inl k S A)))).trans (one_mul _))

/-- The map `completedTensorOfCompletion` sends `ŝ ⊗̂ a`, for the image `ŝ` of `s`, to
`s ⊗̂ a`. -/
theorem completedTensorOfCompletion_tmul (s : S) (a : A) :
    completedTensorOfCompletion k S A (tmul k (toCompletion k S s) a) = tmul k s a :=
  (completedTensorLift_tmul k _ _ (commute_completionLift_inl_inr k S A)
    (toCompletion k S s) a).trans
    ((congrArg (· * inr k S A a) (completionLift_toCompletion k (inl k S A) s)).trans
      (inl_mul_inr k s a))

/-- The map `S ⊗̂ A → Ŝ ⊗̂ A` sends `s ⊗̂ 1` to `ŝ ⊗̂ 1`, for the image `ŝ` of `s`. -/
theorem completedTensorMap_toCompletion_inl (s : S) :
    completedTensorMap k (toCompletion k S) (AlgHom.id k⟦X⟧ A) (inl k S A s) =
      inl k (completion k S) A (toCompletion k S s) :=
  completedTensorMap_tmul k (toCompletion k S) (AlgHom.id k⟦X⟧ A) s 1

/-- The map `S ⊗̂ A → Ŝ ⊗̂ A` sends `1 ⊗̂ a` to `1 ⊗̂ a`. -/
theorem completedTensorMap_toCompletion_inr (a : A) :
    completedTensorMap k (toCompletion k S) (AlgHom.id k⟦X⟧ A) (inr k S A a) =
      inr k (completion k S) A a :=
  (completedTensorMap_tmul k (toCompletion k S) (AlgHom.id k⟦X⟧ A) 1 a).trans
    (congrArg (fun y => tmul k y a) (map_one (toCompletion k S)))

/-- The composite `S ⊗̂ A → Ŝ ⊗̂ A → S ⊗̂ A` is the identity. -/
theorem completedTensorOfCompletion_comp_completedTensorMap :
    (completedTensorOfCompletion k S A).comp
        (completedTensorMap k (toCompletion k S) (AlgHom.id k⟦X⟧ A)) =
      AlgHom.id k⟦X⟧ (completedTensor k S A) :=
  completedTensor_algHom_ext k
    (fun s => (congrArg (completedTensorOfCompletion k S A)
      (completedTensorMap_toCompletion_inl k S A s)).trans
        ((completedTensorOfCompletion_inl k S A (toCompletion k S s)).trans
          (completionLift_toCompletion k (inl k S A) s)))
    fun a => (congrArg (completedTensorOfCompletion k S A)
      (completedTensorMap_toCompletion_inr k S A a)).trans
        (completedTensorOfCompletion_inr k S A a)

/-- The composite `Ŝ → S ⊗̂ A → Ŝ ⊗̂ A` is the map `x ↦ x ⊗̂ 1`. -/
theorem completedTensorMap_comp_completionLift_inl :
    (completedTensorMap k (toCompletion k S) (AlgHom.id k⟦X⟧ A)).comp
        (completionLift k (inl k S A)) = inl k (completion k S) A :=
  completion_algHom_ext k fun s =>
    (congrArg (completedTensorMap k (toCompletion k S) (AlgHom.id k⟦X⟧ A))
      (completionLift_toCompletion k (inl k S A) s)).trans
        (completedTensorMap_toCompletion_inl k S A s)

/-- The composite `Ŝ ⊗̂ A → S ⊗̂ A → Ŝ ⊗̂ A` is the identity. -/
theorem completedTensorMap_comp_completedTensorOfCompletion :
    (completedTensorMap k (toCompletion k S) (AlgHom.id k⟦X⟧ A)).comp
        (completedTensorOfCompletion k S A) =
      AlgHom.id k⟦X⟧ (completedTensor k (completion k S) A) :=
  completedTensor_algHom_ext k
    (fun x => (congrArg (completedTensorMap k (toCompletion k S) (AlgHom.id k⟦X⟧ A))
      (completedTensorOfCompletion_inl k S A x)).trans
        (AlgHom.congr_fun (completedTensorMap_comp_completionLift_inl k S A) x))
    fun a => (congrArg (completedTensorMap k (toCompletion k S) (AlgHom.id k⟦X⟧ A))
      (completedTensorOfCompletion_inr k S A a)).trans
        (completedTensorMap_toCompletion_inr k S A a)

/-- The completed tensor product of the completion of `S` with `A` is the completed tensor
product of `S` with `A`: the isomorphism of algebras that sends `ŝ ⊗̂ a`, for the image `ŝ` of an
element `s` of `S`, to `s ⊗̂ a`. -/
noncomputable def completedTensorCompletionEquiv :
    completedTensor k (completion k S) A ≃ₐ[k⟦X⟧] completedTensor k S A :=
  AlgEquiv.ofAlgHom (completedTensorOfCompletion k S A)
    (completedTensorMap k (toCompletion k S) (AlgHom.id k⟦X⟧ A))
    (completedTensorOfCompletion_comp_completedTensorMap k S A)
    (completedTensorMap_comp_completedTensorOfCompletion k S A)

/-- The isomorphism `completedTensorCompletionEquiv` sends `ŝ ⊗̂ a`, for the image `ŝ` of `s`,
to `s ⊗̂ a`. -/
theorem completedTensorCompletionEquiv_tmul (s : S) (a : A) :
    completedTensorCompletionEquiv k S A (tmul k (toCompletion k S s) a) = tmul k s a :=
  completedTensorOfCompletion_tmul k S A s a

end Tensor

section Power

variable (A : Type*) [Ring A] [Algebra k⟦X⟧ A]

/-- The linear isomorphism `A^{⊗ n} ⊗ A ≃ A^{⊗ (n + 1)}` that sends `(x₁ ⊗ ⋯ ⊗ xₙ) ⊗ a` to
`x₁ ⊗ ⋯ ⊗ xₙ ⊗ a`. -/
noncomputable def piTensorSuccLinearEquiv (n : ℕ) :
    (⨂[k⟦X⟧] _ : Fin n, A) ⊗[k⟦X⟧] A ≃ₗ[k⟦X⟧] ⨂[k⟦X⟧] _ : Fin (n + 1), A :=
  (TensorProduct.congr (LinearEquiv.refl k⟦X⟧ (⨂[k⟦X⟧] _ : Fin n, A))
    (PiTensorProduct.subsingletonEquiv (R := k⟦X⟧) (s := fun _ : Fin 1 => A) 0).symm).trans
      TensorPower.mulEquiv

/-- The isomorphism `piTensorSuccLinearEquiv` on pure tensors. -/
theorem piTensorSuccLinearEquiv_tprod_tmul (n : ℕ) (x : Fin n → A) (a : A) :
    piTensorSuccLinearEquiv k A n (PiTensorProduct.tprod k⟦X⟧ x ⊗ₜ[k⟦X⟧] a) =
      PiTensorProduct.tprod k⟦X⟧ (Fin.snoc x a : Fin (n + 1) → A) := by
  rw [piTensorSuccLinearEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply, PiTensorProduct.subsingletonEquiv_symm_apply']
  exact (TensorPower.tprod_mul_tprod k⟦X⟧ x (fun _ : Fin 1 => a)).trans
    (congrArg _ (Fin.append_right_eq_snoc x fun _ : Fin 1 => a))

/-- The product of two families extended by one entry is the extension of the product. -/
theorem snoc_mul_snoc {n : ℕ} (x y : Fin n → A) (a b : A) :
    (Fin.snoc x a : Fin (n + 1) → A) * Fin.snoc y b = Fin.snoc (x * y) (a * b) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Pi.mul_apply, Fin.snoc_last, Fin.snoc_last, Fin.snoc_last]
  · rw [Pi.mul_apply, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Pi.mul_apply]

/-- The tensor power of order `n + 1` is the tensor product of the tensor power of order `n`
with the algebra: the isomorphism of algebras sending `(x₁ ⊗ ⋯ ⊗ xₙ) ⊗ a` to
`x₁ ⊗ ⋯ ⊗ xₙ ⊗ a`. -/
noncomputable def piTensorSuccEquiv (n : ℕ) :
    (⨂[k⟦X⟧] _ : Fin n, A) ⊗[k⟦X⟧] A ≃ₐ[k⟦X⟧] ⨂[k⟦X⟧] _ : Fin (n + 1), A :=
  Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct (piTensorSuccLinearEquiv k A n)
    (by
      intro x y a b
      induction x using PiTensorProduct.induction_on with
      | smul_tprod r x =>
        induction y using PiTensorProduct.induction_on with
        | smul_tprod r' y =>
          rw [PiTensorProduct.smul_tprod_mul_smul_tprod, ← TensorProduct.smul_tmul',
            ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', map_smul, map_smul, map_smul,
            piTensorSuccLinearEquiv_tprod_tmul, piTensorSuccLinearEquiv_tprod_tmul,
            piTensorSuccLinearEquiv_tprod_tmul, smul_mul_smul_comm,
            PiTensorProduct.tprod_mul_tprod, snoc_mul_snoc]
        | add y y' hy hy' =>
          rw [mul_add, TensorProduct.add_tmul, map_add, TensorProduct.add_tmul, map_add, mul_add,
            hy, hy']
      | add x x' hx hx' =>
        rw [add_mul, TensorProduct.add_tmul, map_add, TensorProduct.add_tmul, map_add, add_mul,
          hx, hx'])
    (by
      rw [PiTensorProduct.one_def, piTensorSuccLinearEquiv_tprod_tmul, PiTensorProduct.one_def]
      congr 1
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last, Pi.one_apply]
      · rw [Fin.snoc_castSucc, Pi.one_apply, Pi.one_apply])

/-- The isomorphism `piTensorSuccEquiv` on pure tensors. -/
theorem piTensorSuccEquiv_tprod_tmul (n : ℕ) (x : Fin n → A) (a : A) :
    piTensorSuccEquiv k A n (PiTensorProduct.tprod k⟦X⟧ x ⊗ₜ[k⟦X⟧] a) =
      PiTensorProduct.tprod k⟦X⟧ (Fin.snoc x a : Fin (n + 1) → A) :=
  piTensorSuccLinearEquiv_tprod_tmul k A n x a

/-- The completion of the tensor power of order `n + 1` is the completed tensor product of the
completion of the tensor power of order `n` with `A`, as algebras. -/
noncomputable def completionPiTensorSuccEquiv (n : ℕ) :
    completedTensor k (completion k (⨂[k⟦X⟧] _ : Fin n, A)) A ≃ₐ[k⟦X⟧]
      completion k (⨂[k⟦X⟧] _ : Fin (n + 1), A) :=
  (completedTensorCompletionEquiv k (⨂[k⟦X⟧] _ : Fin n, A) A).trans
    (completionAlgEquiv k (piTensorSuccEquiv k A n))

/-- The isomorphism `completionPiTensorSuccEquiv` is the composite of the two isomorphisms that
define it. -/
theorem completionPiTensorSuccEquiv_apply (n : ℕ)
    (z : completedTensor k (completion k (⨂[k⟦X⟧] _ : Fin n, A)) A) :
    completionPiTensorSuccEquiv k A n z =
      completionAlgEquiv k (piTensorSuccEquiv k A n)
        (completedTensorCompletionEquiv k (⨂[k⟦X⟧] _ : Fin n, A) A z) :=
  rfl

/-- The isomorphism `completionPiTensorSuccEquiv` sends `(x₁ ⊗ ⋯ ⊗ xₙ) ⊗̂ a` to the image of
`x₁ ⊗ ⋯ ⊗ xₙ ⊗ a`. -/
theorem completionPiTensorSuccEquiv_tmul (n : ℕ) (x : Fin n → A) (a : A) :
    completionPiTensorSuccEquiv k A n
        (tmul k (toCompletion k (⨂[k⟦X⟧] _ : Fin n, A) (PiTensorProduct.tprod k⟦X⟧ x)) a) =
      toCompletion k (⨂[k⟦X⟧] _ : Fin (n + 1), A)
        (PiTensorProduct.tprod k⟦X⟧ (Fin.snoc x a : Fin (n + 1) → A)) := by
  have h₁ := completedTensorCompletionEquiv_tmul k (⨂[k⟦X⟧] _ : Fin n, A) A
    (PiTensorProduct.tprod k⟦X⟧ x) a
  have h₂ := completionAlgEquiv_toCompletion k (piTensorSuccEquiv k A n)
    (PiTensorProduct.tprod k⟦X⟧ x ⊗ₜ[k⟦X⟧] a)
  rw [piTensorSuccEquiv_tprod_tmul] at h₂
  rw [completionPiTensorSuccEquiv_apply, h₁]
  exact h₂

end Power

end Hadic
