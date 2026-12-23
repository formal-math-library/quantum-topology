/-
Linear maps between h-adic completions of algebras over a power series ring.
-/
import Canon.Lemmas.Hadic.Completion
import Canon.Lemmas.Hadic.PowerSeries
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.AdicCompletion.Completeness

/-!
# Linear maps between completions

The completion `Hadic.completion k S` of a `k⟦X⟧`-algebra `S` is functorial for algebra maps
(`Hadic.completionMap`).  Its underlying module is the adic completion of the module `S`, and so
it is also functorial for `k⟦X⟧`-linear maps.  This file gives the induced linear maps
`Hadic.completionLinearMap`, the extension `Hadic.completionLinearLift` of a linear map into a
separated and complete module, their first properties, and their values on the elements `a ⊗̂ b`
of a completed tensor product.
-/

open PowerSeries TensorProduct

namespace Hadic

variable (k : Type*) [CommRing k] {S T : Type*} [Ring S] [Algebra k⟦X⟧ S] [Ring T]
  [Algebra k⟦X⟧ T]

/-- The linear map between the completions of two `k⟦X⟧`-algebras induced by a `k⟦X⟧`-linear map
`f : S → T`, which need not be multiplicative: it sends the class of a sequence `(sₙ)` to the
class of `(f sₙ)`, and in particular the image of `s` to the image of `f s`. -/
noncomputable def completionLinearMap (f : S →ₗ[k⟦X⟧] T) :
    completion k S →ₗ[k⟦X⟧] completion k T :=
  (completionEquivAdicCompletion k T).symm.toLinearMap ∘ₗ
    ((AdicCompletion.map (Ideal.span {(X : k⟦X⟧)}) f).restrictScalars k⟦X⟧) ∘ₗ
      (completionEquivAdicCompletion k S).toLinearMap

/-- The induced map of completions extends `f`. -/
theorem completionLinearMap_toCompletion (f : S →ₗ[k⟦X⟧] T) (s : S) :
    completionLinearMap k f (toCompletion k S s) = toCompletion k T (f s) := by
  apply (completionEquivAdicCompletion k T).injective
  simp only [completionLinearMap, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.apply_symm_apply, completionEquivAdicCompletion_toCompletion]
  rfl

/-- The induced map of completions is the only linear map that extends `f`. -/
theorem completionLinearMap_unique (f : S →ₗ[k⟦X⟧] T) (g : completion k S →ₗ[k⟦X⟧] completion k T)
    (h : ∀ s : S, g (toCompletion k S s) = toCompletion k T (f s)) :
    g = completionLinearMap k f :=
  completion_linearMap_ext k fun s => by rw [h, completionLinearMap_toCompletion]

/-- The map of completions induced by the identity is the identity. -/
theorem completionLinearMap_id :
    completionLinearMap k (LinearMap.id : S →ₗ[k⟦X⟧] S) = LinearMap.id :=
  (completionLinearMap_unique k _ _ fun _ => rfl).symm

section Lift

variable {M : Type*} [AddCommGroup M] [Module k⟦X⟧ M] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) M]

/-- The extension of a `k⟦X⟧`-linear map `f : S → M` into a separated and complete module to the
completion of the algebra `S`. -/
noncomputable def completionLinearLift (f : S →ₗ[k⟦X⟧] M) : completion k S →ₗ[k⟦X⟧] M :=
  (AdicCompletion.ofLinearEquiv (Ideal.span {(X : k⟦X⟧)}) M).symm.toLinearMap ∘ₗ
    ((AdicCompletion.map (Ideal.span {(X : k⟦X⟧)}) f).restrictScalars k⟦X⟧) ∘ₗ
      (completionEquivAdicCompletion k S).toLinearMap

/-- The extension of `f` to the completion restricts to `f` on `S`. -/
theorem completionLinearLift_toCompletion (f : S →ₗ[k⟦X⟧] M) (s : S) :
    completionLinearLift k f (toCompletion k S s) = f s := by
  simp only [completionLinearLift, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    completionEquivAdicCompletion_toCompletion]
  exact AdicCompletion.ofLinearEquiv_symm_of _ (f s)

/-- The extension to the completion is the only linear map that restricts to `f` on `S`. -/
theorem completionLinearLift_unique (f : S →ₗ[k⟦X⟧] M) (g : completion k S →ₗ[k⟦X⟧] M)
    (h : ∀ s : S, g (toCompletion k S s) = f s) : g = completionLinearLift k f :=
  completion_linearMap_ext k fun s => by rw [h, completionLinearLift_toCompletion]

end Lift

section Tensor

variable {A B A' B' A'' B'' : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring B] [Algebra k⟦X⟧ B]
  [Ring A'] [Algebra k⟦X⟧ A'] [Ring B'] [Algebra k⟦X⟧ B'] [Ring A''] [Algebra k⟦X⟧ A'']
  [Ring B''] [Algebra k⟦X⟧ B'']

/-- The map of completed tensor products induced by `f ⊗ g`, for linear maps `f` and `g`, sends
`a ⊗̂ b` to `f a ⊗̂ g b`. -/
theorem completionLinearMap_map_tmul (f : A →ₗ[k⟦X⟧] A') (g : B →ₗ[k⟦X⟧] B') (a : A) (b : B) :
    completionLinearMap k (TensorProduct.map f g) (tmul k a b) = tmul k (f a) (g b) := by
  rw [tmul, completionLinearMap_toCompletion, TensorProduct.map_tmul, tmul]

/-- The extension to the completed tensor product of the linear map given by a bilinear map `φ`
sends `a ⊗̂ b` to `φ a b`. -/
theorem completionLinearLift_lift_tmul {M : Type*} [AddCommGroup M] [Module k⟦X⟧ M]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) M] (φ : A →ₗ[k⟦X⟧] B →ₗ[k⟦X⟧] M) (a : A) (b : B) :
    completionLinearLift k (TensorProduct.lift φ) (tmul k a b) = φ a b := by
  rw [tmul, completionLinearLift_toCompletion, TensorProduct.lift.tmul]

/-- The linear form `φ ⊗̂ ψ` on a completed tensor product, for linear forms `φ` and `ψ` on the
factors: the extension of `a ⊗ b ↦ φ a * ψ b`. -/
noncomputable def completedTensorForm (φ : A →ₗ[k⟦X⟧] k⟦X⟧) (ψ : B →ₗ[k⟦X⟧] k⟦X⟧) :
    completedTensor k A B →ₗ[k⟦X⟧] k⟦X⟧ :=
  completionLinearLift k (TensorProduct.lift ((LinearMap.mul k⟦X⟧ k⟦X⟧).compl₁₂ φ ψ))

/-- The form `φ ⊗̂ ψ` sends `a ⊗̂ b` to `φ a * ψ b`. -/
theorem completedTensorForm_tmul (φ : A →ₗ[k⟦X⟧] k⟦X⟧) (ψ : B →ₗ[k⟦X⟧] k⟦X⟧) (a : A) (b : B) :
    completedTensorForm k φ ψ (tmul k a b) = φ a * ψ b := by
  rw [completedTensorForm, completionLinearLift_lift_tmul]
  rfl

/-- The element `a ⊗̂ b` is additive in `a` over finite sums. -/
theorem sum_tmul {ι : Type*} (s : Finset ι) (a : ι → A) (b : B) :
    tmul k (∑ i ∈ s, a i) b = ∑ i ∈ s, tmul k (a i) b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_tmul]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add_tmul, ih]

/-- The element `a ⊗̂ b` is additive in `b` over finite sums. -/
theorem tmul_sum {ι : Type*} (s : Finset ι) (a : A) (b : ι → B) :
    tmul k a (∑ i ∈ s, b i) = ∑ i ∈ s, tmul k a (b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tmul_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, tmul_add, ih]

/-- The completed tensor product of two identity maps is the identity. -/
theorem completedTensorMap_id :
    completedTensorMap k (AlgHom.id k⟦X⟧ A) (AlgHom.id k⟦X⟧ B) =
      AlgHom.id k⟦X⟧ (completedTensor k A B) :=
  completedTensor_algHom_ext k
    (fun a => by rw [inl_apply, completedTensorMap_tmul, AlgHom.id_apply, AlgHom.id_apply,
      AlgHom.id_apply])
    fun b => by rw [inr_apply, completedTensorMap_tmul, AlgHom.id_apply, AlgHom.id_apply,
      AlgHom.id_apply]

/-- The completed tensor product of maps is compatible with composition. -/
theorem completedTensorMap_comp (f' : A' →ₐ[k⟦X⟧] A'') (f : A →ₐ[k⟦X⟧] A')
    (g' : B' →ₐ[k⟦X⟧] B'') (g : B →ₐ[k⟦X⟧] B') :
    completedTensorMap k (f'.comp f) (g'.comp g) =
      (completedTensorMap k f' g').comp (completedTensorMap k f g) :=
  completedTensor_algHom_ext k
    (fun a => by rw [inl_apply, AlgHom.comp_apply, completedTensorMap_tmul,
      completedTensorMap_tmul, completedTensorMap_tmul, AlgHom.comp_apply, AlgHom.comp_apply])
    fun b => by rw [inr_apply, AlgHom.comp_apply, completedTensorMap_tmul,
      completedTensorMap_tmul, completedTensorMap_tmul, AlgHom.comp_apply, AlgHom.comp_apply]

/-- The completed tensor square of the inclusion of the subalgebra `⊤` is surjective. -/
theorem completedTensorMap_top_val_surjective :
    Function.Surjective (completedTensorMap k (⊤ : Subalgebra k⟦X⟧ A).val
      (⊤ : Subalgebra k⟦X⟧ B).val) := fun z => by
  refine ⟨completedTensorMap k (Subalgebra.topEquiv (R := k⟦X⟧) (A := A)).symm.toAlgHom
    (Subalgebra.topEquiv (R := k⟦X⟧) (A := B)).symm.toAlgHom z, ?_⟩
  rw [← AlgHom.comp_apply, ← completedTensorMap_comp]
  have hA : (⊤ : Subalgebra k⟦X⟧ A).val.comp
      (Subalgebra.topEquiv (R := k⟦X⟧) (A := A)).symm.toAlgHom = AlgHom.id k⟦X⟧ A := rfl
  have hB : (⊤ : Subalgebra k⟦X⟧ B).val.comp
      (Subalgebra.topEquiv (R := k⟦X⟧) (A := B)).symm.toAlgHom = AlgHom.id k⟦X⟧ B := rfl
  rw [hA, hB, completedTensorMap_id]
  rfl

end Tensor

end Hadic
