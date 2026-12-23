/-
The h-adic completion of a module over a power series ring and completed tensor products of
modules.
-/
import Canon.Lemmas.Hadic.Completion
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.AdicCompletion.Completeness

/-!
# The `h`-adic completion of a module

For a `k⟦X⟧`-module `V`, the completion `Hadic.moduleCompletion k V` is Mathlib's adic completion
at the ideal `(X)`, with the natural map `Hadic.toModuleCompletion k V`. This file records what
is used of it: it is separated and complete, the image of `V` is dense in it, linear maps out of it into a separated module are determined by
their values on `V`, and linear maps from `V` into a separated and complete module extend to
it. For the completed tensor product `Hadic.moduleCompletedTensor k V W` this gives the
extension of bilinear maps and the maps `f ⊗̂ g`.

For a `k⟦X⟧`-algebra `S` the module `Hadic.moduleCompletion k S` is identified with the
completion `Hadic.completion k S` of the algebra by `Hadic.completionEquivAdicCompletion`; the
last section gives the values of this identification on the elements `a ⊗̂ b`.
-/

open PowerSeries TensorProduct

namespace Hadic

variable (k : Type*) [CommRing k]

section Module

variable (V : Type*) [AddCommGroup V] [Module k⟦X⟧ V]

/-- The `h`-adic completion of a `k⟦X⟧`-module is separated and complete for the ideal `(X)`. -/
instance isAdicComplete_moduleCompletion :
    IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) (moduleCompletion k V) :=
  AdicCompletion.isAdicComplete (Submodule.fg_span_singleton (X : k⟦X⟧))

/-- The image of `V` is dense in its completion: every element is the image of an element of
`V` up to a multiple of `Xⁿ`. -/
theorem exists_eq_toModuleCompletion_add_smul (x : moduleCompletion k V) (n : ℕ) :
    ∃ (v : V) (y : moduleCompletion k V),
      x = toModuleCompletion k V v + (X ^ n : k⟦X⟧) • y := by
  obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  have h0 : x - AdicCompletion.of (Ideal.span {(X : k⟦X⟧)}) V v ∈
      (AdicCompletion.eval (Ideal.span {(X : k⟦X⟧)}) V n).ker := by
    rw [LinearMap.mem_ker, map_sub, AdicCompletion.eval_of, AdicCompletion.eval_apply, ← hv]
    exact sub_self _
  rw [← AdicCompletion.pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton (X : k⟦X⟧)),
    mem_span_pow_smul_top] at h0
  obtain ⟨y, hy⟩ := h0
  exact ⟨v, y, sub_eq_iff_eq_add'.1 hy⟩

/-- Two linear maps from the completion of a module to a separated module are equal when they
agree on the image of the module. -/
theorem moduleCompletion_linearMap_ext {N : Type*} [AddCommGroup N] [Module k⟦X⟧ N]
    [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) N] {g₁ g₂ : moduleCompletion k V →ₗ[k⟦X⟧] N}
    (h : ∀ v : V, g₁ (toModuleCompletion k V v) =
      g₂ (toModuleCompletion k V v)) : g₁ = g₂ := by
  refine LinearMap.ext fun x => ?_
  rw [← sub_eq_zero]
  refine (isHausdorff_span_iff (X : k⟦X⟧)).1 inferInstance _ fun n => ?_
  obtain ⟨v, y, rfl⟩ := exists_eq_toModuleCompletion_add_smul k V x n
  exact ⟨g₁ y - g₂ y, by rw [map_add, map_add, h v, map_smul, map_smul, smul_sub]; abel⟩

variable {V} {W : Type*} [AddCommGroup W] [Module k⟦X⟧ W]

/-- The `k⟦X⟧`-linear map between completions induced by a linear map `f : V → W`. -/
noncomputable def moduleCompletionMap (f : V →ₗ[k⟦X⟧] W) :
    moduleCompletion k V →ₗ[k⟦X⟧] moduleCompletion k W :=
  (AdicCompletion.map (Ideal.span {(X : k⟦X⟧)}) f).restrictScalars k⟦X⟧

/-- The induced map of completions extends `f`. -/
theorem moduleCompletionMap_toModuleCompletion (f : V →ₗ[k⟦X⟧] W) (v : V) :
    moduleCompletionMap k f (toModuleCompletion k V v) =
      toModuleCompletion k W (f v) :=
  AdicCompletion.map_of (Ideal.span {(X : k⟦X⟧)}) f v

section Lift

variable {N : Type*} [AddCommGroup N] [Module k⟦X⟧ N] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) N]

/-- The extension of a linear map `f : V → N` into a separated and complete module to the
completion of `V`. -/
noncomputable def moduleCompletionLift (f : V →ₗ[k⟦X⟧] N) : moduleCompletion k V →ₗ[k⟦X⟧] N :=
  (AdicCompletion.ofLinearEquiv (Ideal.span {(X : k⟦X⟧)}) N).symm.toLinearMap ∘ₗ
    moduleCompletionMap k f

/-- The extension of `f` to the completion restricts to `f` on `V`. -/
theorem moduleCompletionLift_toModuleCompletion (f : V →ₗ[k⟦X⟧] N) (v : V) :
    moduleCompletionLift k f (toModuleCompletion k V v) = f v := by
  rw [moduleCompletionLift, LinearMap.comp_apply, moduleCompletionMap_toModuleCompletion]
  exact AdicCompletion.ofLinearEquiv_symm_of _ (f v)

/-- The extension to the completion is the only linear map that restricts to `f` on `V`. -/
theorem moduleCompletionLift_unique (f : V →ₗ[k⟦X⟧] N) (g : moduleCompletion k V →ₗ[k⟦X⟧] N)
    (h : ∀ v : V, g (toModuleCompletion k V v) = f v) :
    g = moduleCompletionLift k f :=
  moduleCompletion_linearMap_ext k V fun v => by rw [h, moduleCompletionLift_toModuleCompletion]

end Lift

end Module

section Tensor

variable {V W : Type*} [AddCommGroup V] [Module k⟦X⟧ V] [AddCommGroup W] [Module k⟦X⟧ W]

/-- Two linear maps from a completed tensor product of modules to a separated module are equal
when they agree on the images of the pure tensors `v ⊗ w`. -/
theorem moduleCompletedTensor_linearMap_ext {N : Type*} [AddCommGroup N] [Module k⟦X⟧ N]
    [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) N]
    {g₁ g₂ : moduleCompletedTensor k V W →ₗ[k⟦X⟧] N}
    (h : ∀ (v : V) (w : W),
      g₁ (toModuleCompletion k (V ⊗[k⟦X⟧] W) (v ⊗ₜ[k⟦X⟧] w)) =
        g₂ (toModuleCompletion k (V ⊗[k⟦X⟧] W) (v ⊗ₜ[k⟦X⟧] w))) :
    g₁ = g₂ := by
  refine moduleCompletion_linearMap_ext k (V ⊗[k⟦X⟧] W) fun s => ?_
  induction s using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | tmul v w => exact h v w
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- The extension to the completed tensor product of modules of the linear map given by a
bilinear map `φ` into a separated and complete module sends the image of `v ⊗ w` to `φ v w`. -/
theorem moduleCompletionLift_lift_tmul {N : Type*} [AddCommGroup N] [Module k⟦X⟧ N]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) N] (φ : V →ₗ[k⟦X⟧] W →ₗ[k⟦X⟧] N) (v : V) (w : W) :
    moduleCompletionLift k (TensorProduct.lift φ)
      (toModuleCompletion k (V ⊗[k⟦X⟧] W) (v ⊗ₜ[k⟦X⟧] w)) = φ v w := by
  rw [moduleCompletionLift_toModuleCompletion, TensorProduct.lift.tmul]

variable {V' W' : Type*} [AddCommGroup V'] [Module k⟦X⟧ V'] [AddCommGroup W'] [Module k⟦X⟧ W']

/-- The map `f ⊗̂ g` of completed tensor products of modules induced by two linear maps sends
the image of `v ⊗ w` to the image of `f v ⊗ g w`. -/
theorem moduleCompletionMap_map_tmul (f : V →ₗ[k⟦X⟧] V') (g : W →ₗ[k⟦X⟧] W') (v : V) (w : W) :
    moduleCompletionMap k (TensorProduct.map f g)
      (toModuleCompletion k (V ⊗[k⟦X⟧] W) (v ⊗ₜ[k⟦X⟧] w)) =
      toModuleCompletion k (V' ⊗[k⟦X⟧] W') (f v ⊗ₜ[k⟦X⟧] g w) := by
  rw [moduleCompletionMap_toModuleCompletion, TensorProduct.map_tmul]

end Tensor

section Algebra

variable {A B : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring B] [Algebra k⟦X⟧ B]

/-- The identification of the completed tensor product of two algebras with the completed
tensor product of their underlying modules sends `a ⊗̂ b` to the image of `a ⊗ b`. -/
theorem completionEquivAdicCompletion_tmul (a : A) (b : B) :
    completionEquivAdicCompletion k (A ⊗[k⟦X⟧] B) (tmul k a b) =
      toModuleCompletion k (A ⊗[k⟦X⟧] B) (a ⊗ₜ[k⟦X⟧] b) :=
  rfl

end Algebra

end Hadic
