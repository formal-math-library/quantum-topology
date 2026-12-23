/-
Products, traces and linearity in the form of the slices of a completed tensor product.
-/
import Canon.Lemmas.Hadic.TensorInjective
import Canon.Lemmas.Hadic.Exp
import Canon.Lemmas.Matrix.TraceSnd

/-!
# Slices of a completed tensor product: products and traces

For `k⟦X⟧`-algebras `A` and `B`, with `A` separated and complete, a `k⟦X⟧`-linear form `ψ` on `B`
gives the slice map `id ⊗̂ ψ : A ⊗̂ B → A`, `Hadic.completedTensorSliceLeft ψ`, the extension to
the completed tensor product of `a ⊗ b ↦ ψ(b) a`.  This file records how it meets products.

## Main results

* `Hadic.completedTensorSliceLeft_tmul_mul`, `Hadic.completedTensorSliceLeft_mul_tmul`: the
  slices of the products of an element with `a ⊗̂ b`.
* `Hadic.completedTensorSliceLeft_zero`, `Hadic.completedTensorSliceLeft_add`,
  `Hadic.completedTensorSliceLeft_smul`: the slice is linear in the form.
* `Hadic.completedTensorSliceLeft_mulLeft_mul_comm_of_add`,
  `Hadic.completedTensorSliceLeft_mulLeft_mul_comm_of_tmul`: the slice by a twisted trace form
  of an element that commutes with `x ⊗̂ g + 1 ⊗̂ y`, with `x ⊗̂ g`, commutes with `x`.
* `Hadic.completedTensorSliceLeft_completionLinearMap_map`: the slice of `(f ⊗̂ g) z`.
* `Hadic.completedTensorSliceRight_eq_completedTensorSliceLeft_completedTensorComm`: the slice
  by a form on the first factor is a slice of the flipped element.
* `Hadic.completionLinearMap_map_mul_of_map_mul`: `f ⊗̂ g` reverses products when `f` and `g` do.
* `Hadic.map_completedTensorSliceLeft_trace`: a matrix representation of the slice by a twisted
  trace is a partial trace.
-/

open PowerSeries TensorProduct

namespace Hadic

variable (k : Type*) [CommRing k] {A B : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring B]
  [Algebra k⟦X⟧ B] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]

/-- The slice sends `a ⊗̂ b` to `ψ(b) • a`. -/
theorem completedTensorSliceLeft_tmul (ψ : B →ₗ[k⟦X⟧] k⟦X⟧) (a : A) (b : B) :
    completedTensorSliceLeft ψ (tmul k a b) = ψ b • a := by
  rw [completedTensorSliceLeft, completionLinearLift_lift_tmul]
  rfl

/-- The slice of a product `(a ⊗̂ b) z`: `a` comes out on the left and `b` goes into the form. -/
theorem completedTensorSliceLeft_tmul_mul (ψ : B →ₗ[k⟦X⟧] k⟦X⟧) (a : A) (b : B)
    (z : completedTensor k A B) :
    completedTensorSliceLeft ψ (tmul k a b * z) =
      a * completedTensorSliceLeft (ψ ∘ₗ LinearMap.mulLeft k⟦X⟧ b) z := by
  have key : completedTensorSliceLeft ψ ∘ₗ LinearMap.mulLeft k⟦X⟧ (tmul k a b) =
      LinearMap.mulLeft k⟦X⟧ a ∘ₗ completedTensorSliceLeft (ψ ∘ₗ LinearMap.mulLeft k⟦X⟧ b) :=
    completedTensor_linearMap_ext k fun c d => by
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply]
      rw [tmul_mul_tmul, completedTensorSliceLeft_tmul, completedTensorSliceLeft_tmul,
        mul_smul_comm]
      rfl
  exact LinearMap.congr_fun key z

/-- The slice of a product `z (a ⊗̂ b)`: `a` comes out on the right and `b` goes into the
form. -/
theorem completedTensorSliceLeft_mul_tmul (ψ : B →ₗ[k⟦X⟧] k⟦X⟧) (a : A) (b : B)
    (z : completedTensor k A B) :
    completedTensorSliceLeft ψ (z * tmul k a b) =
      completedTensorSliceLeft (ψ ∘ₗ LinearMap.mulRight k⟦X⟧ b) z * a := by
  have key : completedTensorSliceLeft ψ ∘ₗ LinearMap.mulRight k⟦X⟧ (tmul k a b) =
      LinearMap.mulRight k⟦X⟧ a ∘ₗ completedTensorSliceLeft (ψ ∘ₗ LinearMap.mulRight k⟦X⟧ b) :=
    completedTensor_linearMap_ext k fun c d => by
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulRight_apply]
      rw [tmul_mul_tmul, completedTensorSliceLeft_tmul, completedTensorSliceLeft_tmul,
        smul_mul_assoc]
      rfl
  exact LinearMap.congr_fun key z

/-- Two forms with the same values give the same slice. -/
theorem completedTensorSliceLeft_congr {ψ ψ' : B →ₗ[k⟦X⟧] k⟦X⟧} (h : ∀ b, ψ b = ψ' b)
    (z : completedTensor k A B) :
    completedTensorSliceLeft ψ z = (completedTensorSliceLeft ψ' z : A) := by
  rw [LinearMap.ext h]

/-- The slice by the zero form is zero. -/
theorem completedTensorSliceLeft_zero :
    completedTensorSliceLeft (0 : B →ₗ[k⟦X⟧] k⟦X⟧) = (0 : completedTensor k A B →ₗ[k⟦X⟧] A) :=
  completedTensor_linearMap_ext k fun a b => by
    rw [completedTensorSliceLeft_tmul, LinearMap.zero_apply, zero_smul, LinearMap.zero_apply]

/-- The slice is additive in the form. -/
theorem completedTensorSliceLeft_add (ψ ψ' : B →ₗ[k⟦X⟧] k⟦X⟧) :
    completedTensorSliceLeft (ψ + ψ') =
      (completedTensorSliceLeft ψ + completedTensorSliceLeft ψ' :
        completedTensor k A B →ₗ[k⟦X⟧] A) :=
  completedTensor_linearMap_ext k fun a b => by
    rw [LinearMap.add_apply, completedTensorSliceLeft_tmul, completedTensorSliceLeft_tmul,
      completedTensorSliceLeft_tmul, LinearMap.add_apply, add_smul]

/-- The slice is homogeneous in the form. -/
theorem completedTensorSliceLeft_smul (c : k⟦X⟧) (ψ : B →ₗ[k⟦X⟧] k⟦X⟧) :
    completedTensorSliceLeft (c • ψ) =
      (c • completedTensorSliceLeft ψ : completedTensor k A B →ₗ[k⟦X⟧] A) :=
  completedTensor_linearMap_ext k fun a b => by
    rw [LinearMap.smul_apply, completedTensorSliceLeft_tmul, completedTensorSliceLeft_tmul,
      LinearMap.smul_apply, smul_eq_mul, mul_smul]

/-- Let `ψ` be a form on `B` with `ψ(b g) = ψ(g b)` and `ψ(b y) = ψ(y b)` for all `b`.  If `z`
commutes with `x ⊗̂ g + 1 ⊗̂ y`, then the slice of `z` by `b ↦ ψ(g b)` commutes with `x`. -/
theorem completedTensorSliceLeft_mulLeft_mul_comm_of_add (ψ : B →ₗ[k⟦X⟧] k⟦X⟧) {x : A}
    {g y : B} (hg : ∀ b, ψ (b * g) = ψ (g * b)) (hy : ∀ b, ψ (b * y) = ψ (y * b))
    {z : completedTensor k A B}
    (hz : z * (tmul k x g + tmul k 1 y) = (tmul k x g + tmul k 1 y) * z) :
    completedTensorSliceLeft (ψ ∘ₗ LinearMap.mulLeft k⟦X⟧ g) z * x =
      x * completedTensorSliceLeft (ψ ∘ₗ LinearMap.mulLeft k⟦X⟧ g) z := by
  have h := congrArg (completedTensorSliceLeft ψ) hz
  rw [mul_add, add_mul, map_add, map_add, completedTensorSliceLeft_mul_tmul,
    completedTensorSliceLeft_mul_tmul, completedTensorSliceLeft_tmul_mul,
    completedTensorSliceLeft_tmul_mul, mul_one, one_mul,
    completedTensorSliceLeft_congr k (ψ := ψ ∘ₗ LinearMap.mulRight k⟦X⟧ g)
      (ψ' := ψ ∘ₗ LinearMap.mulLeft k⟦X⟧ g) (fun b => hg b) z,
    completedTensorSliceLeft_congr k (ψ := ψ ∘ₗ LinearMap.mulRight k⟦X⟧ y)
      (ψ' := ψ ∘ₗ LinearMap.mulLeft k⟦X⟧ y) (fun b => hy b) z] at h
  exact add_right_cancel h

/-- Let `ψ` be a form on `B` with `ψ(b g) = ψ(g b)` for all `b`.  If `z` commutes with
`x ⊗̂ g`, then the slice of `z` by `b ↦ ψ(g b)` commutes with `x`. -/
theorem completedTensorSliceLeft_mulLeft_mul_comm_of_tmul (ψ : B →ₗ[k⟦X⟧] k⟦X⟧) {x : A}
    {g : B} (hg : ∀ b, ψ (b * g) = ψ (g * b)) {z : completedTensor k A B}
    (hz : z * tmul k x g = tmul k x g * z) :
    completedTensorSliceLeft (ψ ∘ₗ LinearMap.mulLeft k⟦X⟧ g) z * x =
      x * completedTensorSliceLeft (ψ ∘ₗ LinearMap.mulLeft k⟦X⟧ g) z := by
  have h := congrArg (completedTensorSliceLeft ψ) hz
  rwa [completedTensorSliceLeft_mul_tmul, completedTensorSliceLeft_tmul_mul,
    completedTensorSliceLeft_congr k (ψ := ψ ∘ₗ LinearMap.mulRight k⟦X⟧ g)
      (ψ' := ψ ∘ₗ LinearMap.mulLeft k⟦X⟧ g) (fun b => hg b) z] at h

/-- The slice of `(f ⊗̂ g) z` by `ψ` is the image under `f` of the slice of `z` by `ψ ∘ g`. -/
theorem completedTensorSliceLeft_completionLinearMap_map (ψ : B →ₗ[k⟦X⟧] k⟦X⟧)
    (f : A →ₗ[k⟦X⟧] A) (g : B →ₗ[k⟦X⟧] B) (z : completedTensor k A B) :
    completedTensorSliceLeft ψ (completionLinearMap k (TensorProduct.map f g) z) =
      f (completedTensorSliceLeft (ψ ∘ₗ g) z) := by
  have key : completedTensorSliceLeft ψ ∘ₗ completionLinearMap k (TensorProduct.map f g) =
      f ∘ₗ completedTensorSliceLeft (ψ ∘ₗ g) :=
    completedTensor_linearMap_ext k fun c d => by
      simp only [LinearMap.coe_comp, Function.comp_apply]
      rw [completionLinearMap_map_tmul, completedTensorSliceLeft_tmul,
        completedTensorSliceLeft_tmul, map_smul]
      rfl
  exact LinearMap.congr_fun key z

omit [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] in
/-- The slice on the other side sends `a ⊗̂ b` to `φ(a) • b`. -/
theorem completedTensorSliceRight_tmul [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B]
    (φ : A →ₗ[k⟦X⟧] k⟦X⟧) (a : A) (b : B) :
    completedTensorSliceRight φ (tmul k a b) = φ a • b := by
  rw [completedTensorSliceRight, completionLinearLift_lift_tmul]
  rfl

omit [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] in
/-- The slice by a form on the first factor is the slice of the flipped element by the same
form on the second factor. -/
theorem completedTensorSliceRight_eq_completedTensorSliceLeft_completedTensorComm
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B] (φ : A →ₗ[k⟦X⟧] k⟦X⟧)
    (z : completedTensor k A B) :
    completedTensorSliceRight φ z = completedTensorSliceLeft φ (completedTensorComm k A B z) := by
  have key : completedTensorSliceRight φ =
      (completedTensorSliceLeft φ : completedTensor k B A →ₗ[k⟦X⟧] B) ∘ₗ
        (completedTensorComm k A B).toLinearMap :=
    completedTensor_linearMap_ext k fun a b => by
      rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, completedTensorComm_tmul,
        completedTensorSliceRight_tmul, completedTensorSliceLeft_tmul]
  exact LinearMap.congr_fun key z

omit [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] in
/-- The slice of `(f ⊗̂ id) z` by a form `φ` on the first factor is the slice of `z` by
`φ ∘ f`. -/
theorem completedTensorSliceRight_completionLinearMap_map_id
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B] (φ : A →ₗ[k⟦X⟧] k⟦X⟧) (f : A →ₗ[k⟦X⟧] A)
    (z : completedTensor k A B) :
    completedTensorSliceRight φ (completionLinearMap k (TensorProduct.map f LinearMap.id) z) =
      completedTensorSliceRight (φ ∘ₗ f) z := by
  have key : (completedTensorSliceRight φ : completedTensor k A B →ₗ[k⟦X⟧] B) ∘ₗ
        completionLinearMap k (TensorProduct.map f LinearMap.id) =
      completedTensorSliceRight (φ ∘ₗ f) :=
    completedTensor_linearMap_ext k fun a b => by
      rw [LinearMap.comp_apply, completionLinearMap_map_tmul, completedTensorSliceRight_tmul,
        completedTensorSliceRight_tmul]
      rfl
  exact LinearMap.congr_fun key z

omit [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] in
/-- The map `f ⊗̂ g` commutes with the flip of the two factors. -/
theorem completionLinearMap_map_completedTensorComm (f : A →ₗ[k⟦X⟧] A) (g : B →ₗ[k⟦X⟧] B)
    (z : completedTensor k A B) :
    completionLinearMap k (TensorProduct.map g f) (completedTensorComm k A B z) =
      completedTensorComm k A B (completionLinearMap k (TensorProduct.map f g) z) := by
  have key : completionLinearMap k (TensorProduct.map g f) ∘ₗ
        (completedTensorComm k A B).toLinearMap =
      (completedTensorComm k A B).toLinearMap ∘ₗ
        completionLinearMap k (TensorProduct.map f g) :=
    completedTensor_linearMap_ext k fun a b => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        AlgHom.toLinearMap_apply, completedTensorComm_tmul, completionLinearMap_map_tmul,
        completionLinearMap_map_tmul, completedTensorComm_tmul]
  exact LinearMap.congr_fun key z

omit [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] in
/-- For two linear maps `f` and `g` that reverse products, the map `f ⊗̂ g` reverses products. -/
theorem completionLinearMap_map_mul_of_map_mul {f : A →ₗ[k⟦X⟧] A} {g : B →ₗ[k⟦X⟧] B}
    (hf : ∀ x y, f (x * y) = f y * f x) (hg : ∀ x y, g (x * y) = g y * g x)
    (z w : completedTensor k A B) :
    completionLinearMap k (TensorProduct.map f g) (z * w) =
      completionLinearMap k (TensorProduct.map f g) w *
        completionLinearMap k (TensorProduct.map f g) z := by
  have step : ∀ (c : A) (d : B), completionLinearMap k (TensorProduct.map f g) ∘ₗ
        LinearMap.mulRight k⟦X⟧ (tmul k c d) =
      LinearMap.mulLeft k⟦X⟧ (completionLinearMap k (TensorProduct.map f g) (tmul k c d)) ∘ₗ
        completionLinearMap k (TensorProduct.map f g) :=
    fun c d => completedTensor_linearMap_ext k fun a b => by
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulRight_apply,
        LinearMap.mulLeft_apply]
      rw [tmul_mul_tmul, completionLinearMap_map_tmul, completionLinearMap_map_tmul,
        completionLinearMap_map_tmul, tmul_mul_tmul, hf, hg]
  have key : completionLinearMap k (TensorProduct.map f g) ∘ₗ LinearMap.mulLeft k⟦X⟧ z =
      LinearMap.mulRight k⟦X⟧ (completionLinearMap k (TensorProduct.map f g) z) ∘ₗ
        completionLinearMap k (TensorProduct.map f g) :=
    completedTensor_linearMap_ext k fun c d => by
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulRight_apply,
        LinearMap.mulLeft_apply]
      exact LinearMap.congr_fun (step c d) z
  exact LinearMap.congr_fun key w

open Kronecker in
/-- A matrix representation `ρ₁` of the slice of `z` by the twisted trace `b ↦ tr ρ₂(g b)` is
the partial trace over the second factor of `(1 ⊗ ρ₂(g)) (ρ₁ ⊗ ρ₂)(z)`. -/
theorem map_completedTensorSliceLeft_trace {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ρ₁ : A →ₐ[k⟦X⟧] Matrix m m k⟦X⟧)
    (ρ₂ : B →ₐ[k⟦X⟧] Matrix n n k⟦X⟧) (g : B) (z : completedTensor k A B) :
    ρ₁ (completedTensorSliceLeft (Matrix.traceLinearMap n k⟦X⟧ k⟦X⟧ ∘ₗ ρ₂.toLinearMap ∘ₗ
        LinearMap.mulLeft k⟦X⟧ g) z) =
      Matrix.traceSnd (((1 : Matrix m m k⟦X⟧) ⊗ₖ ρ₂ g) * tensorRep k ρ₁ ρ₂ z) := by
  refine Matrix.ext fun a a' => ?_
  have key : Matrix.entryLinearMap k⟦X⟧ k⟦X⟧ a a' ∘ₗ ρ₁.toLinearMap ∘ₗ
        completedTensorSliceLeft (Matrix.traceLinearMap n k⟦X⟧ k⟦X⟧ ∘ₗ ρ₂.toLinearMap ∘ₗ
          LinearMap.mulLeft k⟦X⟧ g) =
      ∑ j : n, Matrix.entryLinearMap k⟦X⟧ k⟦X⟧ (a, j) (a', j) ∘ₗ
        LinearMap.mulLeft k⟦X⟧ ((1 : Matrix m m k⟦X⟧) ⊗ₖ ρ₂ g) ∘ₗ
          (tensorRep k ρ₁ ρ₂).toLinearMap :=
    completedTensor_linearMap_ext k fun c d => by
      simp only [LinearMap.comp_apply, LinearMap.sum_apply, AlgHom.toLinearMap_apply,
        LinearMap.mulLeft_apply, Matrix.entryLinearMap_apply]
      rw [completedTensorSliceLeft_tmul, map_smul, Matrix.smul_apply, tensorRep_tmul,
        ← Matrix.mul_kronecker_mul, one_mul]
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply,
        Matrix.traceLinearMap_apply, Matrix.kroneckerMap_apply, map_mul, smul_eq_mul]
      rw [← Finset.mul_sum, mul_comm]
      rfl
  have h := LinearMap.congr_fun key z
  simpa only [LinearMap.comp_apply, LinearMap.sum_apply, AlgHom.toLinearMap_apply,
    LinearMap.mulLeft_apply, Matrix.entryLinearMap_apply, Matrix.traceSnd_apply] using h

end Hadic
