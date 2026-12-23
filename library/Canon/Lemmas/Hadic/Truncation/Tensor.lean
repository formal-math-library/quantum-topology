/-
Reduction of a completed tensor product modulo a power of `h`: the algebra map into a tensor
product over the truncated power series.
-/
import Canon.Lemmas.Hadic.Truncation.Basic
import Canon.Lemmas.Hadic.Linear
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Reduction of completed tensor products modulo `hⁿ`

Let `A` and `B` be algebras over `k⟦X⟧` and let `P` and `Q` be algebras over the truncated power
series `k⟦X⟧ / (Xⁿ)`.  Two maps of `k⟦X⟧`-algebras `f : A → P` and `g : B → Q` define an algebra
map `Hadic.tensorHom k n f g` from the completed tensor product `A ⊗̂ B` to the algebraic tensor
product of `P` and `Q` over `k⟦X⟧ / (Xⁿ)`, with `a ⊗̂ b ↦ f a ⊗ g b`: the target is killed by `hⁿ`,
so it is separated and complete.  For the quotient maps this is the reduction
`Hadic.Truncation.tensorMk : A ⊗̂ B → A / hⁿ A ⊗ B / hⁿ B`.

The file gives the rules that move maps of completed tensor products through these reductions:
algebra maps before and after, the flip, and linear maps that are extended to the completion.
-/

open PowerSeries TensorProduct

namespace Hadic

variable (k : Type*) [CommRing k] (n : ℕ)

section TmulLeft

variable {A B : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring B] [Algebra k⟦X⟧ B]

/-- The linear map `a ↦ a ⊗̂ b` into the completed tensor product, for a fixed `b`. -/
noncomputable def tmulLeft (b : B) : A →ₗ[k⟦X⟧] completedTensor k A B where
  toFun a := tmul k a b
  map_add' a a' := add_tmul k a a' b
  map_smul' r a := smul_tmul k r a b

/-- The value of `tmulLeft`. -/
theorem tmulLeft_apply (b : B) (a : A) : tmulLeft k b a = tmul k a b :=
  rfl

end TmulLeft

section TensorHom

variable {A B : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring B] [Algebra k⟦X⟧ B]
  {P Q : Type*} [Ring P] [Algebra k⟦X⟧ P] [Algebra (TruncatedSeries k n) P]
  [IsScalarTower k⟦X⟧ (TruncatedSeries k n) P] [Ring Q] [Algebra k⟦X⟧ Q]
  [Algebra (TruncatedSeries k n) Q] [IsScalarTower k⟦X⟧ (TruncatedSeries k n) Q]

omit [Algebra k⟦X⟧ Q] [IsScalarTower k⟦X⟧ (TruncatedSeries k n) Q] in
/-- A tensor product over the truncated power series is separated and complete for the `h`-adic
topology: `hⁿ` acts on it by `0`. -/
theorem isAdicComplete_tensorProduct_truncatedSeries :
    IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) (P ⊗[TruncatedSeries k n] Q) :=
  isAdicComplete_of_pow_smul_eq_zero k n fun m => pow_smul_eq_zero_of_isScalarTower k n m

attribute [local instance] isAdicComplete_tensorProduct_truncatedSeries

/-- The algebra map `A ⊗̂ B → P ⊗ Q`, `a ⊗̂ b ↦ f a ⊗ g b`, into a tensor product over the
truncated power series, for two maps of `k⟦X⟧`-algebras `f : A → P` and `g : B → Q`. -/
noncomputable def tensorHom (f : A →ₐ[k⟦X⟧] P) (g : B →ₐ[k⟦X⟧] Q) :
    completedTensor k A B →ₐ[k⟦X⟧] P ⊗[TruncatedSeries k n] Q :=
  completedTensorLift k (Algebra.TensorProduct.includeLeft.comp f)
    ((Algebra.TensorProduct.includeRight.restrictScalars k⟦X⟧).comp g)
    fun a b => by
      change Commute (f a ⊗ₜ[TruncatedSeries k n] (1 : Q)) ((1 : P) ⊗ₜ[TruncatedSeries k n] g b)
      rw [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, mul_one, one_mul]

/-- The map `tensorHom` sends `a ⊗̂ b` to `f a ⊗ g b`. -/
theorem tensorHom_tmul (f : A →ₐ[k⟦X⟧] P) (g : B →ₐ[k⟦X⟧] Q) (a : A) (b : B) :
    tensorHom k n f g (tmul k a b) = f a ⊗ₜ[TruncatedSeries k n] g b := by
  rw [tensorHom, completedTensorLift_tmul]
  change (f a ⊗ₜ[TruncatedSeries k n] (1 : Q)) * ((1 : P) ⊗ₜ[TruncatedSeries k n] g b) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- Two linear maps from a completed tensor product that agree after `tensorHom`, checked on the
elements `a ⊗̂ b`. -/
theorem linearMap_comp_tensorHom_ext {N : Type*} [AddCommGroup N] [Module k⟦X⟧ N]
    [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) N] (f : A →ₐ[k⟦X⟧] P) (g : B →ₐ[k⟦X⟧] Q)
    (φ : completedTensor k A B →ₗ[k⟦X⟧] N) (ψ : P ⊗[TruncatedSeries k n] Q →ₗ[k⟦X⟧] N)
    (h : ∀ (a : A) (b : B), φ (tmul k a b) = ψ (f a ⊗ₜ[TruncatedSeries k n] g b))
    (z : completedTensor k A B) : φ z = ψ (tensorHom k n f g z) := by
  have e : φ = ψ ∘ₗ (tensorHom k n f g).toLinearMap :=
    completedTensor_linearMap_ext k fun a b => by
      rw [h, LinearMap.comp_apply, AlgHom.toLinearMap_apply, tensorHom_tmul]
  exact LinearMap.congr_fun e z

variable {A' B' : Type*} [Ring A'] [Algebra k⟦X⟧ A'] [Ring B'] [Algebra k⟦X⟧ B']

/-- An algebra map `φ ⊗̂ ψ` of completed tensor products followed by `tensorHom`. -/
theorem tensorHom_completedTensorMap (f : A' →ₐ[k⟦X⟧] P) (g : B' →ₐ[k⟦X⟧] Q)
    (φ : A →ₐ[k⟦X⟧] A') (ψ : B →ₐ[k⟦X⟧] B') (z : completedTensor k A B) :
    tensorHom k n f g (completedTensorMap k φ ψ z) = tensorHom k n (f.comp φ) (g.comp ψ) z :=
  linearMap_comp_tensorHom_ext k n (f.comp φ) (g.comp ψ)
    ((tensorHom k n f g).toLinearMap ∘ₗ (completedTensorMap k φ ψ).toLinearMap) LinearMap.id
    (fun a b => by
      rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
        completedTensorMap_tmul, tensorHom_tmul]
      rfl) z

/-- The flip of the completed tensor product followed by `tensorHom`. -/
theorem tensorHom_completedTensorComm (f : A →ₐ[k⟦X⟧] P) (g : B →ₐ[k⟦X⟧] Q)
    (z : completedTensor k A B) :
    tensorHom k n g f (completedTensorComm k A B z) =
      TensorProduct.comm (TruncatedSeries k n) P Q (tensorHom k n f g z) :=
  linearMap_comp_tensorHom_ext k n f g
    ((tensorHom k n g f).toLinearMap ∘ₗ (completedTensorComm k A B).toLinearMap)
    ((TensorProduct.comm (TruncatedSeries k n) P Q).toLinearMap.restrictScalars k⟦X⟧)
    (fun a b => by
      rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
        completedTensorComm_tmul, tensorHom_tmul]
      rfl) z

variable {P' Q' : Type*} [Ring P'] [Algebra k⟦X⟧ P'] [Algebra (TruncatedSeries k n) P']
  [IsScalarTower k⟦X⟧ (TruncatedSeries k n) P'] [Ring Q'] [Algebra k⟦X⟧ Q']
  [Algebra (TruncatedSeries k n) Q'] [IsScalarTower k⟦X⟧ (TruncatedSeries k n) Q']

/-- The map `tensorHom` followed by a tensor product of linear maps over the truncated power
series: it may be computed on the elements `a ⊗̂ b`. -/
theorem map_tensorHom (F : P →ₗ[TruncatedSeries k n] P') (G : Q →ₗ[TruncatedSeries k n] Q')
    (f : A →ₐ[k⟦X⟧] P) (g : B →ₐ[k⟦X⟧] Q) (f' : A →ₐ[k⟦X⟧] P') (g' : B →ₐ[k⟦X⟧] Q')
    (hf : ∀ a, F (f a) = f' a) (hg : ∀ b, G (g b) = g' b) (z : completedTensor k A B) :
    TensorProduct.map F G (tensorHom k n f g z) = tensorHom k n f' g' z :=
  (linearMap_comp_tensorHom_ext k n f g (tensorHom k n f' g').toLinearMap
    ((TensorProduct.map F G).restrictScalars k⟦X⟧)
    (fun a b => by
      rw [AlgHom.toLinearMap_apply, tensorHom_tmul, LinearMap.restrictScalars_apply,
        TensorProduct.map_tmul, hf, hg]) z).symm

end TensorHom

namespace Truncation

variable (A B : Type*) [Ring A] [Algebra k⟦X⟧ A] [Ring B] [Algebra k⟦X⟧ B]

/-- The truncation `A / hⁿ A` is separated and complete: `hⁿ` acts on it by `0`. -/
instance : IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) (Truncation k A n) :=
  isAdicComplete_of_pow_smul_eq_zero k n (pow_smul k A n)

/-- The reduction `A ⊗̂ B → A / hⁿ A ⊗ B / hⁿ B` of the completed tensor product modulo `hⁿ`, the
tensor product on the right being taken over the truncated power series. -/
noncomputable def tensorMk : completedTensor k A B →ₐ[k⟦X⟧]
    Truncation k A n ⊗[TruncatedSeries k n] Truncation k B n :=
  tensorHom k n (mk k A n) (mk k B n)

variable {A B} in
/-- The reduction sends `a ⊗̂ b` to the tensor of the classes of `a` and `b`. -/
theorem tensorMk_tmul (a : A) (b : B) :
    tensorMk k n A B (tmul k a b) = mk k A n a ⊗ₜ[TruncatedSeries k n] mk k B n b :=
  tensorHom_tmul k n _ _ a b

end Truncation

end Hadic
