/-
The action of a completed tensor product of algebras on a completed tensor product of modules.
-/
import Canon.Lemmas.Hadic.ModuleCompletion
import Canon.Lemmas.Hadic.Completion
import Canon.Lemmas.Hadic.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Completed tensor products of algebras act on completed tensor products of modules

Let `A` and `B` be algebras over `k⟦X⟧`, `V` an `A`-module and `W` a `B`-module.  The tensor
product `A ⊗ B` acts on `V ⊗ W`, and this file extends the action to the completions: the
completed tensor product `A ⊗̂ B` of the algebras (`Hadic.completedTensor`) acts on the completed
tensor product `V ⊗̂ W` of the modules (`Hadic.moduleCompletedTensor`), with
`(a ⊗̂ b) (v ⊗̂ w) = a v ⊗̂ b w`, and the action is the only one with these values.

The extension rests on two facts proved here: the linear maps into a complete module form a
complete module (the sum of a series of linear maps is formed pointwise), and completion is
functorial as a map of algebras of endomorphisms.
-/

namespace Hadic

open PowerSeries TensorProduct

section HomComplete

variable {R : Type*} [CommRing R] (h : R) {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [IsAdicComplete (Ideal.span {h}) N]

/-- A sum is its `n`-th partial sum plus `h ^ n` times the sum of the remaining terms. -/
theorem hsum_eq_sum_add_smul (b : ℕ → N) (n : ℕ) :
    hsum h b = ∑ i ∈ Finset.range n, h ^ i • b i + h ^ n • hsum h (fun j => b (n + j)) := by
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    rw [hsum_succ, ih (fun j => b (j + 1)), Finset.sum_range_succ', smul_add, Finset.smul_sum,
      smul_smul, ← pow_succ', pow_zero, one_smul]
    have e : (fun j => b (n + j + 1)) = fun j => b (n + 1 + j) :=
      funext fun j => by rw [Nat.add_right_comm]
    rw [e]
    simp only [smul_smul, ← pow_succ']
    abel

/-- The sum of a series of linear maps into a complete module, formed pointwise. -/
noncomputable def hsumLinearMap (G : ℕ → M →ₗ[R] N) : M →ₗ[R] N where
  toFun m := hsum h (fun n => G n m)
  map_add' m m' := by
    simp only [map_add]
    exact hsum_add h _ _
  map_smul' r m := by
    simp only [map_smul, RingHom.id_apply]
    exact hsum_smul h r _

/-- The sum of a series of linear maps is computed pointwise. -/
theorem hsumLinearMap_apply (G : ℕ → M →ₗ[R] N) (m : M) :
    hsumLinearMap h G m = hsum h (fun n => G n m) :=
  rfl

/-- The linear maps into a module that is complete for the ideal `(h)` form a complete
module. -/
theorem isAdicComplete_linearMap : IsAdicComplete (Ideal.span {h}) (M →ₗ[R] N) where
  toIsHausdorff := (isHausdorff_span_iff h).2 fun f hf => by
    ext m
    refine (isHausdorff_span_iff h).1 inferInstance _ fun n => ?_
    obtain ⟨g, rfl⟩ := hf n
    exact ⟨g m, rfl⟩
  toIsPrecomplete := (isPrecomplete_span_iff h).2 fun b =>
    ⟨hsumLinearMap h b, fun n => ⟨hsumLinearMap h (fun j => b (n + j)), by
      ext m
      simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        hsumLinearMap_apply]
      rw [hsum_eq_sum_add_smul h _ n, add_sub_cancel_left]⟩⟩

end HomComplete

section EndMap

variable (k : Type*) [CommRing k] (V : Type*) [AddCommGroup V] [Module k⟦X⟧ V]

/-- Completion is functorial as a map of algebras of endomorphisms: an endomorphism of `V`
goes to the induced endomorphism of the completion of `V`. -/
noncomputable def moduleCompletionEnd :
    Module.End k⟦X⟧ V →ₐ[k⟦X⟧] Module.End k⟦X⟧ (moduleCompletion k V) :=
  AlgHom.ofLinearMap
    { toFun := fun f => moduleCompletionMap k f
      map_add' := fun f g => moduleCompletion_linearMap_ext k V fun v => by
        rw [LinearMap.add_apply, moduleCompletionMap_toModuleCompletion,
          moduleCompletionMap_toModuleCompletion, moduleCompletionMap_toModuleCompletion,
          LinearMap.add_apply, map_add]
      map_smul' := fun r f => moduleCompletion_linearMap_ext k V fun v => by
        rw [RingHom.id_apply, LinearMap.smul_apply, moduleCompletionMap_toModuleCompletion,
          moduleCompletionMap_toModuleCompletion, LinearMap.smul_apply, map_smul] }
    (moduleCompletion_linearMap_ext k V fun v => by
      change moduleCompletionMap k (1 : Module.End k⟦X⟧ V) (toModuleCompletion k V v) = _
      rw [moduleCompletionMap_toModuleCompletion, Module.End.one_apply, Module.End.one_apply])
    fun f g => moduleCompletion_linearMap_ext k V fun v => by
      change moduleCompletionMap k (f * g) (toModuleCompletion k V v) =
        moduleCompletionMap k f (moduleCompletionMap k g (toModuleCompletion k V v))
      rw [moduleCompletionMap_toModuleCompletion, moduleCompletionMap_toModuleCompletion,
        moduleCompletionMap_toModuleCompletion, Module.End.mul_apply]

/-- The induced endomorphism of the completion extends the endomorphism of `V`. -/
theorem moduleCompletionEnd_toModuleCompletion (f : Module.End k⟦X⟧ V) (v : V) :
    moduleCompletionEnd k V f (toModuleCompletion k V v) = toModuleCompletion k V (f v) :=
  moduleCompletionMap_toModuleCompletion k f v

end EndMap

section Action

variable (k : Type*) [CommRing k] {A B : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring B]
  [Algebra k⟦X⟧ B] (V W : Type*) [AddCommGroup V] [Module k⟦X⟧ V] [Module A V]
  [IsScalarTower k⟦X⟧ A V] [AddCommGroup W] [Module k⟦X⟧ W] [Module B W]
  [IsScalarTower k⟦X⟧ B W]

/-- The action of `A ⊗ B` on the tensor product of an `A`-module and a `B`-module, as a map
of algebras to the endomorphisms: `a ⊗ b` acts by `v ⊗ w ↦ a v ⊗ b w`. -/
noncomputable def tensorEnd : A ⊗[k⟦X⟧] B →ₐ[k⟦X⟧] Module.End k⟦X⟧ (V ⊗[k⟦X⟧] W) :=
  (Module.endTensorEndAlgHom (R := k⟦X⟧) (S := k⟦X⟧) (A := k⟦X⟧) (M := V) (N := W)).comp
    (Algebra.TensorProduct.map (Algebra.lsmul k⟦X⟧ k⟦X⟧ V) (Algebra.lsmul k⟦X⟧ k⟦X⟧ W))

/-- `a ⊗ b` sends `v ⊗ w` to `a v ⊗ b w`. -/
theorem tensorEnd_tmul_tmul (a : A) (b : B) (v : V) (w : W) :
    tensorEnd k V W (a ⊗ₜ[k⟦X⟧] b) (v ⊗ₜ[k⟦X⟧] w) = (a • v) ⊗ₜ[k⟦X⟧] (b • w) :=
  rfl

/-- The action of the completed tensor product `A ⊗̂ B` of two algebras on the completed
tensor product `V ⊗̂ W` of an `A`-module and a `B`-module, as a map of algebras to the
endomorphisms: the extension to the completion of the action of `A ⊗ B` on `V ⊗ W`. -/
noncomputable def completedTensorAction :
    completedTensor k A B →ₐ[k⟦X⟧] Module.End k⟦X⟧ (moduleCompletedTensor k V W) :=
  haveI : IsAdicComplete (Ideal.span {(X : k⟦X⟧)})
      (Module.End k⟦X⟧ (moduleCompletedTensor k V W)) := isAdicComplete_linearMap (X : k⟦X⟧)
  completionLift k ((moduleCompletionEnd k (V ⊗[k⟦X⟧] W)).comp (tensorEnd k V W))

/-- `a ⊗̂ b` sends `v ⊗̂ w` to `a v ⊗̂ b w`. -/
theorem completedTensorAction_tmul_tmul (a : A) (b : B) (v : V) (w : W) :
    completedTensorAction k V W (tmul k a b)
        (toModuleCompletion k (V ⊗[k⟦X⟧] W) (v ⊗ₜ[k⟦X⟧] w)) =
      toModuleCompletion k (V ⊗[k⟦X⟧] W) ((a • v) ⊗ₜ[k⟦X⟧] (b • w)) := by
  have : IsAdicComplete (Ideal.span {(X : k⟦X⟧)})
      (Module.End k⟦X⟧ (moduleCompletedTensor k V W)) := isAdicComplete_linearMap (X : k⟦X⟧)
  rw [completedTensorAction, tmul, completionLift_toCompletion, AlgHom.comp_apply,
    moduleCompletionEnd_toModuleCompletion, tensorEnd_tmul_tmul]

/-- An algebra map from `A ⊗̂ B` to the endomorphisms of `V ⊗̂ W` is determined by the images
of the `v ⊗̂ w` under the `a ⊗̂ b`. -/
theorem completedTensorAction_unique
    (ρ : completedTensor k A B →ₐ[k⟦X⟧] Module.End k⟦X⟧ (moduleCompletedTensor k V W))
    (hρ : ∀ (a : A) (b : B) (v : V) (w : W),
      ρ (tmul k a b) (toModuleCompletion k (V ⊗[k⟦X⟧] W) (v ⊗ₜ[k⟦X⟧] w)) =
        toModuleCompletion k (V ⊗[k⟦X⟧] W) ((a • v) ⊗ₜ[k⟦X⟧] (b • w))) :
    ρ = completedTensorAction k V W := by
  have : IsAdicComplete (Ideal.span {(X : k⟦X⟧)})
      (Module.End k⟦X⟧ (moduleCompletedTensor k V W)) := isAdicComplete_linearMap (X : k⟦X⟧)
  have e : ρ.toLinearMap = (completedTensorAction k V W).toLinearMap :=
    completedTensor_linearMap_ext k fun a b =>
      moduleCompletedTensor_linearMap_ext k fun v w => by
        rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, hρ,
          completedTensorAction_tmul_tmul]
  exact AlgHom.ext fun x => LinearMap.congr_fun e x

end Action

end Hadic
