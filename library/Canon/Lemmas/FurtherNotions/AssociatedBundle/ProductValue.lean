import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom

/-!
# Products of vector-valued functions and faithfully flat descent

Let `B` be an algebra over `k`, thought of as functions. A function with values in `V` and one with
values in `W` have a product with values in `V ⊗ W`. If `B` is faithfully flat over `A` and `M`,
`N`, `Q` are `A`-submodules of the functions with values in `V`, `W` and `V ⊗ W` that generate them
freely over `B`, then the product identifies `M ⊗[A] N` with `Q` as soon as it maps into `Q`.

## Main results

* `FurtherNotions.AssociatedBundle.bijective_lift_of_productValue`
-/

noncomputable section

open TensorProduct

namespace FurtherNotions.AssociatedBundle

variable {k B V W : Type*} [CommRing k] [CommRing B] [Algebra k B] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

variable (k B V W) in
/-- The product of functions with values in `V` and in `W`:
`(a ⊗ v, b ⊗ w) ↦ a b ⊗ (v ⊗ w)`. -/
def productValue : B ⊗[k] V →ₗ[B] B ⊗[k] W →ₗ[B] B ⊗[k] (V ⊗[k] W) :=
  (TensorProduct.mk B (B ⊗[k] V) (B ⊗[k] W)).compr₂
    (AlgebraTensorModule.distribBaseChange k B V W).symm.toLinearMap

@[simp]
theorem productValue_tmul (a b : B) (v : V) (w : W) :
    productValue k B V W (a ⊗ₜ v) (b ⊗ₜ w) = (a * b) ⊗ₜ (v ⊗ₜ w) :=
  AlgebraTensorModule.distribBaseChange_symm_tmul ..

/-- A map of algebras carries products of functions to products. -/
theorem rTensor_productValue {C : Type*} [CommRing C] [Algebra k C] (g : B →ₐ[k] C) (x : B ⊗[k] V)
    (y : B ⊗[k] W) : g.toLinearMap.rTensor (V ⊗[k] W) (productValue k B V W x y) =
      productValue k C V W (g.toLinearMap.rTensor V x) (g.toLinearMap.rTensor W y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul a v =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul b w => simp

/-- A pair of linear maps carries products of functions to products. -/
theorem lTensor_productValue {V' W' : Type*} [AddCommGroup V'] [Module k V'] [AddCommGroup W']
    [Module k W'] (φ : V →ₗ[k] V') (ψ : W →ₗ[k] W') (x : B ⊗[k] V) (y : B ⊗[k] W) :
    (TensorProduct.map φ ψ).lTensor B (productValue k B V W x y) =
      productValue k B V' W' (φ.lTensor B x) (ψ.lTensor B y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul a v =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul b w => simp

variable {A : Type*} [CommRing A] [Algebra A B] [Algebra k A] [IsScalarTower k A B]

/-- **Descent of products.** Over a faithfully flat algebra `B` over `A` let `M`, `N`, `Q` be
`A`-modules of functions with values in `V`, `W`, `V ⊗ W` whose base changes to `B` are all of
these functions. If the product maps `M × N` to `Q`, it identifies `M ⊗[A] N` with `Q`. -/
theorem bijective_lift_of_productValue [Module.FaithfullyFlat A B] {M N Q : Type*}
    [AddCommMonoid M] [Module A M] [AddCommMonoid N] [Module A N] [AddCommMonoid Q] [Module A Q]
    (i : M →ₗ[A] B ⊗[k] V) (j : N →ₗ[A] B ⊗[k] W) (l : Q →ₗ[A] B ⊗[k] (V ⊗[k] W))
    (hi : Function.Bijective (i.liftBaseChange B)) (hj : Function.Bijective (j.liftBaseChange B))
    (hl : Function.Bijective (l.liftBaseChange B)) (m : M →ₗ[A] N →ₗ[A] Q)
    (hm : ∀ x y, l (m x y) = productValue k B V W (i x) (j y)) :
    Function.Bijective (TensorProduct.lift m) := by
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup A
  let : AddCommGroup N := Module.addCommMonoidToAddCommGroup A
  let : AddCommGroup Q := Module.addCommMonoidToAddCommGroup A
  let e : B ⊗[A] (M ⊗[A] N) ≃ₗ[B] B ⊗[k] (V ⊗[k] W) :=
    AlgebraTensorModule.distribBaseChange A B M N ≪≫ₗ
      TensorProduct.congr (.ofBijective _ hi) (.ofBijective _ hj) ≪≫ₗ
        (AlgebraTensorModule.distribBaseChange k B V W).symm
  have h : ∀ z, l.liftBaseChange B ((TensorProduct.lift m).lTensor B z) = e z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' => simp only [map_add, hz, hz']
    | tmul b z =>
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add z z' hz hz' => simp only [tmul_add, map_add, hz, hz']
      | tmul x y =>
        have h1 : e (b ⊗ₜ (x ⊗ₜ y)) = b • productValue k B V W (i x) (j y) := by
          simp [e, productValue, LinearMap.liftBaseChange_tmul, ← TensorProduct.smul_tmul']
        rw [h1]
        simp [LinearMap.liftBaseChange_tmul, hm]
  have hb : Function.Bijective ((TensorProduct.lift m).lTensor B) :=
    (Function.Bijective.of_comp_iff' hl _).1
      (by rw [show l.liftBaseChange B ∘ (TensorProduct.lift m).lTensor B = e from
        funext h]; exact e.bijective)
  exact ⟨(Module.FaithfullyFlat.lTensor_injective_iff_injective A B _).1 hb.1,
    (Module.FaithfullyFlat.lTensor_surjective_iff_surjective A B _).1 hb.2⟩

end FurtherNotions.AssociatedBundle
