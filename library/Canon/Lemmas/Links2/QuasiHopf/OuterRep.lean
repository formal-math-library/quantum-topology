/-
The action of a tensor product of algebras on a tensor product of representations.
-/
import Canon.Lemmas.Hopf.TensorLegs

/-!
# Outer tensor products of representations

For a representation `ρ` of an algebra `A` on `V` and a representation `σ` of an algebra `B` on
`W`, the algebra `A ⊗ B` acts on `V ⊗ W`. These actions are natural in both representations, and
compatible with the reassociation of threefold tensor products.
-/

namespace Published2.QuasiHopf

open TensorProduct

variable {k A B C V W X : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [Ring C] [Algebra k C] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup X] [Module k X]

/-- The **outer tensor product** of a representation `ρ` of an algebra `A` on `V` and a
representation `σ` of an algebra `B` on `W`: the representation of `A ⊗ B` on `V ⊗ W` in which
`a ⊗ b` acts as `ρ(a) ⊗ σ(b)`. -/
noncomputable def outerRep (ρ : A →ₐ[k] Module.End k V) (σ : B →ₐ[k] Module.End k W) :
    A ⊗[k] B →ₐ[k] Module.End k (V ⊗[k] W) :=
  Module.endTensorEndAlgHom.comp (Algebra.TensorProduct.map ρ σ)

/-- The action of a pure tensor on a pure tensor. -/
@[simp]
theorem outerRep_tmul (ρ : A →ₐ[k] Module.End k V) (σ : B →ₐ[k] Module.End k W) (a : A) (b : B)
    (v : V) (w : W) : outerRep ρ σ (a ⊗ₜ b) (v ⊗ₜ w) = ρ a v ⊗ₜ σ b w :=
  rfl

/-- The action of a pure tensor is the tensor product of the two actions. -/
theorem outerRep_tmul' (ρ : A →ₐ[k] Module.End k V) (σ : B →ₐ[k] Module.End k W) (a : A) (b : B) :
    outerRep ρ σ (a ⊗ₜ b) = TensorProduct.map (ρ a) (σ b) :=
  rfl

/-- The outer tensor product of two representations that are pulled back along homomorphisms of
algebras is pulled back along their tensor product. -/
theorem outerRep_comp {A' B' : Type*} [Ring A'] [Algebra k A'] [Ring B'] [Algebra k B']
    (ρ : A →ₐ[k] Module.End k V) (σ : B →ₐ[k] Module.End k W) (f : A' →ₐ[k] A) (g : B' →ₐ[k] B)
    (x : A' ⊗[k] B') :
    outerRep (ρ.comp f) (σ.comp g) x = outerRep ρ σ (Algebra.TensorProduct.map f g x) := by
  induction x with
  | zero => rw [map_zero, map_zero, map_zero]
  | tmul a b => rfl
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- A tensor product of two homomorphisms of representations is a homomorphism of the outer tensor
products. -/
theorem map_comp_outerRep {V' W' : Type*} [AddCommGroup V'] [Module k V'] [AddCommGroup W']
    [Module k W'] {ρ : A →ₐ[k] Module.End k V} {ρ' : A →ₐ[k] Module.End k V'}
    {σ : B →ₐ[k] Module.End k W} {σ' : B →ₐ[k] Module.End k W'} {f : V →ₗ[k] V'} {g : W →ₗ[k] W'}
    (hf : ∀ a, f ∘ₗ ρ a = ρ' a ∘ₗ f) (hg : ∀ b, g ∘ₗ σ b = σ' b ∘ₗ g) (x : A ⊗[k] B) :
    TensorProduct.map f g ∘ₗ outerRep ρ σ x = outerRep ρ' σ' x ∘ₗ TensorProduct.map f g := by
  induction x with
  | zero => rw [map_zero, map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
  | tmul a b =>
    rw [outerRep_tmul', outerRep_tmul', ← TensorProduct.map_comp, ← TensorProduct.map_comp, hf, hg]
  | add x y hx hy => rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]

/-- The reassociation of a threefold tensor product is a homomorphism of representations, for the
outer tensor products in the two bracketings. -/
theorem assoc_comp_outerRep (ρ : A →ₐ[k] Module.End k V) (σ : B →ₐ[k] Module.End k W)
    (τ : C →ₐ[k] Module.End k X) (x : (A ⊗[k] B) ⊗[k] C) :
    (TensorProduct.assoc k V W X).toLinearMap ∘ₗ outerRep (outerRep ρ σ) τ x =
      outerRep ρ (outerRep σ τ) (Algebra.TensorProduct.assoc k k k A B C x) ∘ₗ
        (TensorProduct.assoc k V W X).toLinearMap := by
  induction x with
  | zero => simp only [map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
  | tmul y c =>
    induction y with
    | zero => simp only [zero_tmul, map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
    | tmul a b => exact TensorProduct.ext_threefold fun _ _ _ => rfl
    | add y y' hy hy' =>
      simp only [add_tmul, map_add, LinearMap.comp_add, LinearMap.add_comp, hy, hy']
  | add x y hx hy => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]

/-- The reassociation of a threefold tensor product, for a representation of `A` and two of `H`, is
a homomorphism from the representation of `A ⊗ H` through `id ⊗ Δ` to the outer tensor product with
the representation of `H` through `Δ`. -/
theorem assoc_comp_comulLast {H : Type*} [Ring H] [Algebra k H] (Δ : H →ₐ[k] H ⊗[k] H)
    (ρ : A →ₐ[k] Module.End k V) (σ : H →ₐ[k] Module.End k W) (τ : H →ₐ[k] Module.End k X)
    (x : A ⊗[k] H) :
    (TensorProduct.assoc k V W X).toLinearMap ∘ₗ
        outerRep (outerRep ρ σ) τ (Hopf.comulLast A Δ x) =
      outerRep ρ ((outerRep σ τ).comp Δ) x ∘ₗ (TensorProduct.assoc k V W X).toLinearMap := by
  refine (assoc_comp_outerRep ρ σ τ _).trans (congrArg (· ∘ₗ _) ?_)
  refine Eq.trans ?_ (outerRep_comp ρ (outerRep σ τ) (AlgHom.id k A) Δ x).symm
  exact congrArg _ ((Algebra.TensorProduct.assoc k k k A H H).apply_symm_apply _)

end Published2.QuasiHopf
