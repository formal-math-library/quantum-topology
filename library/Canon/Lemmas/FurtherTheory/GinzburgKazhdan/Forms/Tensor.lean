/-
Forms on a tensor product over a commutative ring and their top components.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Forms.Top
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Balanced forms

For modules `A` and `B` over the commutative ring `O` the linear forms on `A ⊗[O] B` are the
bilinear forms on `A × B` that are balanced for `O`.
-/

noncomputable section

open TensorProduct

namespace FurtherTheory.GinzburgKazhdan

variable {R H O W L : Type*} [CommRing R] [CommRing H] [Algebra R H] [CommRing O] [Algebra R O]

section

variable {A B M : Type*} [AddCommGroup A] [Module R A] [Module O A] [IsScalarTower R O A]
  [AddCommGroup B] [Module O B] [AddCommGroup M] [Module R M]

/-- The linear map on the tensor product over `O` given by a balanced bilinear map. -/
def liftBalanced [Module R B] (f : A →ₗ[R] B →ₗ[R] M)
    (hf : ∀ (x : O) (a : A) (b : B), f (x • a) b = f a (x • b)) : A ⊗[O] B →ₗ[R] M where
  toFun := liftAddHom (LinearMap.toAddMonoidHom'.comp f.toAddMonoidHom) hf
  map_add' := map_add _
  map_smul' r t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => rw [smul_add, map_add, hs, ht, map_add, smul_add]
    | tmul a b => exact LinearMap.congr_fun (map_smul f r a) b

/-- Values of a balanced bilinear map. -/
@[simp]
theorem liftBalanced_tmul [Module R B] (f : A →ₗ[R] B →ₗ[R] M)
    (hf : ∀ (x : O) (a : A) (b : B), f (x • a) b = f a (x • b)) (a : A) (b : B) :
    liftBalanced f hf (a ⊗ₜ b) = f a b :=
  rfl

/-- Two linear maps on the tensor product over `O` that agree on pure tensors are equal. -/
theorem ext_balanced {f g : A ⊗[O] B →ₗ[R] M} (h : ∀ a b, f (a ⊗ₜ b) = g (a ⊗ₜ b)) : f = g :=
  LinearMap.ext fun t ↦ by
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add s t hs ht => rw [map_add, map_add, hs, ht]
    | tmul a b => exact h a b

end

section

variable {C C' M : Type*} [AddCommGroup C] [Module R C] [Module O C] [IsScalarTower R O C]
  [AddCommGroup C'] [Module R C'] [Module O C'] [IsScalarTower R O C'] [AddCommGroup M] [Module R M]

/-- The pullback of a form along an `O`-linear map. -/
def pullForm (g : C' →ₗ[O] C) : (C →ₗ[R] M) →ₗ[R] C' →ₗ[R] M :=
  LinearMap.lcomp R M (g.restrictScalars R)

/-- Values of a pullback. -/
@[simp]
theorem pullForm_apply (g : C' →ₗ[O] C) (z : C →ₗ[R] M) (c : C') : pullForm g z c = z (g c) :=
  rfl

/-- The pullback of an eigenform is an eigenform. -/
theorem pullForm_mem_eigenforms (g : C' →ₗ[O] C) {χ : O →ₐ[R] H} {z : C →ₗ[R] H}
    (h : z ∈ eigenforms C χ) : pullForm g z ∈ eigenforms C' χ := fun x c ↦ by
  rw [pullForm_apply, map_smul, h, pullForm_apply]

variable [IsDomain H]

/-- A pullback keeps the weights. -/
theorem pullForm_mem_weightForms (g : C' →ₗ[O] C) {F : Finset (O →ₐ[R] H)} {z : C →ₗ[R] H}
    (h : z ∈ weightForms C F) : pullForm g z ∈ weightForms C' F := by
  obtain ⟨d, hd, y, hy, hz⟩ := h
  refine ⟨d, hd, fun χ ↦ pullForm g (y χ), fun χ ↦ pullForm_mem_eigenforms g (hy χ),
    LinearMap.ext fun c ↦ ?_⟩
  simpa [LinearMap.sum_apply] using LinearMap.congr_fun hz (g c)

variable [Group W] [MulSemiringAction W H] [SMulCommClass W R H]
  [Fintype W] [LinearOrder L] [LocallyFiniteOrderBot L] {S : WeightSystem R H O W L}

/-- The top component of a pullback. -/
theorem WeightSystem.HasTop.pull {i : L} {z α : C →ₗ[R] H} (h : S.HasTop i z α)
    (g : C' →ₗ[O] C) : S.HasTop i (pullForm g z) (pullForm g α) :=
  ⟨pullForm_mem_eigenforms g h.1, pullForm_mem_weightForms g h.2⟩

end

section

variable {A B : Type*} [AddCommGroup A] [Module R A] [Module O A] [IsScalarTower R O A]
  [AddCommGroup B] [Module R B] [Module O B]

/-- The product of two eigenforms for the same character, a form on the tensor product. -/
def tensorForm {χ : O →ₐ[R] H} {α : A →ₗ[R] H} {β : B →ₗ[R] H} (hα : α ∈ eigenforms A χ)
    (hβ : β ∈ eigenforms B χ) : A ⊗[O] B →ₗ[R] H :=
  liftBalanced (α.smulRight β) fun x a b ↦ by
    simp only [LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul, hα x a, hβ x b]
    ring

/-- Values of the product of two eigenforms. -/
@[simp]
theorem tensorForm_tmul {χ : O →ₐ[R] H} {α : A →ₗ[R] H} {β : B →ₗ[R] H}
    (hα : α ∈ eigenforms A χ) (hβ : β ∈ eigenforms B χ) (a : A) (b : B) :
    tensorForm hα hβ (a ⊗ₜ b) = α a * β b :=
  rfl

/-- The product of two eigenforms is an eigenform. -/
theorem tensorForm_mem_eigenforms {χ : O →ₐ[R] H} {α : A →ₗ[R] H} {β : B →ₗ[R] H}
    (hα : α ∈ eigenforms A χ) (hβ : β ∈ eigenforms B χ) :
    tensorForm hα hβ ∈ eigenforms (A ⊗[O] B) χ := fun x t ↦ by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => rw [smul_add, map_add, hs, ht, map_add, mul_add]
  | tmul a b => rw [smul_tmul', tensorForm_tmul, tensorForm_tmul, hα x a, mul_assoc]

end

end FurtherTheory.GinzburgKazhdan
