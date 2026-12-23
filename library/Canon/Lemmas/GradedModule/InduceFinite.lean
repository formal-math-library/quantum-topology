/-
Induction and restriction of finite-dimensional graded modules.
-/
import Canon.GradedModule.Restriction
import Canon.Lemmas.GradedModule.InduceAdjunction
import Mathlib.CategoryTheory.Adjunction.Restrict
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Induction and restriction of finite-dimensional graded modules

Let `φ : A → B` be a homomorphism of graded algebras over a field `k` that preserves degrees and
scalars and need not preserve `1`. If `B` has finite dimension, induction along `φ` carries
finite-dimensional modules to finite-dimensional ones; restriction always does. On these modules
induction is again left adjoint to restriction.

## Main definitions and results

* `GradedModuleCatB.induceRestrictAdjunction`: induction is left adjoint to restriction.
* `GradedModuleCatB.isFiniteDimensional_induce`, `GradedModuleCatB.isFiniteDimensional_restrict`.
* `GradedModuleCatB.finiteInduce`, `GradedModuleCatB.finiteRestrict`,
  `GradedModuleCatB.finiteInduceRestrictAdjunction`: the same on finite-dimensional modules.
-/

noncomputable section

universe u v

open CategoryTheory TensorProduct

namespace GradedModuleCatB

section Adjunction

variable {k : Type v} [CommRing k] {A B : Type u} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  (φ : A →ₙ+* B) (hφ : ∀ n, ∀ a ∈ 𝒜 n, φ a ∈ ℬ n)

/-- Induction is left adjoint to restriction, by Frobenius reciprocity. -/
def induceRestrictAdjunction (hk : ∀ (c : k) (a : A), φ (c • a) = c • φ a) :
    induce φ hφ ⊣ restrict φ hφ :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M N => (induceHomEquiv φ hφ hk M N).toEquiv
      homEquiv_naturality_left_symm := fun f g => hom_ext_apply fun y => by
        refine induce_induction φ _ (motive := fun y =>
          induceHomLinear φ hφ (induceLiftHom φ hφ (f ≫ g)) y =
            induceHomLinear φ hφ ((induce φ hφ).map f ≫ induceLiftHom φ hφ g) y)
          (by rw [map_zero, map_zero]) ?_ (fun b m => ?_) y
        · intro y z hy hz
          rw [map_add, map_add, hy, hz]
        · rfl
      homEquiv_naturality_right := fun F g => hom_ext_apply fun m => rfl }

end Adjunction

section Finite

variable {k : Type v} [Field k] {A B : Type u} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  (φ : A →ₙ+* B) (hφ : ∀ n, ∀ a ∈ 𝒜 n, φ a ∈ ℬ n)
  (hk : ∀ (c : k) (a : A), φ (c • a) = c • φ a)

include hk in
/-- The class of a tensor is linear in the second factor over the ground field. -/
theorem induceMk_algebraMap_smul (M : GradedModuleCatB 𝒜) (c : k) (b : B) (m : M) :
    induceMk φ M b (algebraMap k A c • m) = algebraMap k B c • induceMk φ M b m := by
  rw [← induceMk_mul_map, smul_induceMk, Algebra.algebraMap_eq_smul_one, hk,
    Algebra.mul_smul_comm, Algebra.smul_def, ← mul_assoc]
  conv_rhs => rw [← one_smul A m, ← induceMk_mul_map, mul_assoc]
  rw [mul_assoc]

include hk in
/-- If `B` has finite dimension, so has a module induced from one of finite dimension. -/
theorem isFiniteDimensional_induce [Module.Finite k B] (M : GradedModuleCatB 𝒜)
    (hM : isFiniteDimensional k 𝒜 M) : isFiniteDimensional k ℬ ((induce φ hφ).obj M) := by
  let : Module k M := Module.compHom M (algebraMap k A)
  have : Module.Finite k M := hM
  let Q := ((induce φ hφ).obj M).carrier
  let : Module k Q := Module.compHom Q (algebraMap k B)
  let ψ : B →ₗ[k] M →ₗ[k] Q := LinearMap.mk₂ k (fun b m => (induceMk φ M b m : Q))
    (fun b b' m => induceMk_add_left φ M b b' m)
    (fun c b m => by
      show induceMk φ M (c • b) m = algebraMap k B c • induceMk φ M b m
      rw [smul_induceMk, Algebra.smul_def])
    (fun b m m' => induceMk_add_right φ M b m m')
    (fun c b m => induceMk_algebraMap_smul φ hk M c b m)
  have hsurj : Function.Surjective (TensorProduct.lift ψ) := fun y => by
    refine induce_induction φ M (motive := fun y => ∃ t, TensorProduct.lift ψ t = y)
      ⟨0, map_zero _⟩ ?_ (fun b m => ⟨b ⊗ₜ m, rfl⟩) y
    rintro y z ⟨s, rfl⟩ ⟨t, rfl⟩
    exact ⟨s + t, map_add _ _ _⟩
  exact Module.Finite.of_surjective (TensorProduct.lift ψ) hsurj

include hk in
/-- The restriction of a module of finite dimension has finite dimension. -/
theorem isFiniteDimensional_restrict (N : GradedModuleCatB ℬ)
    (hN : isFiniteDimensional k ℬ N) : isFiniteDimensional k 𝒜 ((restrict φ hφ).obj N) := by
  let : Module k N := Module.compHom N (algebraMap k B)
  have : Module.Finite k N := hN
  let E := ((restrict φ hφ).obj N).carrier
  let : Module k E := Module.compHom E (algebraMap k A)
  let f : E →ₗ[k] N :=
    { toFun := fun x : restrictCarrier φ N => (x : N)
      map_add' := fun _ _ => rfl
      map_smul' := fun c (x : restrictCarrier φ N) => by
        show φ (algebraMap k A c) • (x : N) = algebraMap k B c • (x : N)
        rw [Algebra.algebraMap_eq_smul_one, hk, Algebra.smul_def, mul_smul]
        exact congrArg (algebraMap k B c • ·) x.2 }
  exact Module.Finite.of_injective f Subtype.val_injective

/-- Induction of finite-dimensional graded modules. -/
def finiteInduce [Module.Finite k B] :
    (isFiniteDimensional k 𝒜).FullSubcategory ⥤ (isFiniteDimensional k ℬ).FullSubcategory :=
  (isFiniteDimensional k ℬ).lift ((isFiniteDimensional k 𝒜).ι ⋙ induce φ hφ)
    fun M => isFiniteDimensional_induce φ hφ hk M.obj M.property

/-- Restriction of finite-dimensional graded modules. -/
def finiteRestrict :
    (isFiniteDimensional k ℬ).FullSubcategory ⥤ (isFiniteDimensional k 𝒜).FullSubcategory :=
  (isFiniteDimensional k 𝒜).lift ((isFiniteDimensional k ℬ).ι ⋙ restrict φ hφ)
    fun N => isFiniteDimensional_restrict φ hφ hk N.obj N.property

/-- On finite-dimensional modules induction is left adjoint to restriction. -/
def finiteInduceRestrictAdjunction [Module.Finite k B] :
    finiteInduce φ hφ hk ⊣ finiteRestrict φ hφ hk :=
  (induceRestrictAdjunction φ hφ hk).restrictFullyFaithful
    (isFiniteDimensional k 𝒜).fullyFaithfulι (isFiniteDimensional k ℬ).fullyFaithfulι
    (Iso.refl _) (Iso.refl _)

end Finite

end GradedModuleCatB
