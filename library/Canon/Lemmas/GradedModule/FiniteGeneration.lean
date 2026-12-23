/-
Finitely generated graded modules: finite direct sums and restriction.
-/
import Canon.GradedModule.Restriction
import Canon.Lemmas.GradedModule.Examples
import Canon.Lemmas.KTheory.GradedSum

/-!
# Finitely generated graded modules

A finite direct sum of finitely generated graded modules is finitely generated. Let
`φ : A → B` be a degree-preserving homomorphism of graded rings that need not send `1` to `1`,
and `e = φ 1`, so that restriction along `φ` sends a graded `B`-module `X` to the graded
`A`-module `e X`. If the restriction `e B` of the regular module is finitely generated over
`A`, then so is the restriction of every finitely generated graded `B`-module `X`: a surjection
`B ^ n → X` restricts to a surjection `(e B) ^ n → e X`.

## Main results

* `GradedModuleCatB.finite_biproduct`: a finite direct sum of finitely generated graded modules
  is finitely generated.
* `GradedModuleCatB.finite_restrict_obj`: restriction preserves finitely generated modules as
  soon as it does so for the regular module.
-/

universe u

open CategoryTheory CategoryTheory.Limits

namespace GradedModuleCatB

variable {A B : Type u} [Ring A] [Ring B] {σ τ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
  [SetLike τ B] [AddSubgroupClass τ B] {𝒜 : ℤ → σ} [GradedRing 𝒜] {ℬ : ℤ → τ} [GradedRing ℬ]

/-- A finite direct sum of finitely generated graded modules is finitely generated. -/
theorem finite_biproduct {J : Type*} [Finite J] (S : J → GradedModuleCatB 𝒜)
    (hS : ∀ j, Module.Finite A (S j)) : Module.Finite A (⨁ S : GradedModuleCatB 𝒜) := by
  have := Fintype.ofFinite J
  let F : (∀ j, S j) →ₗ[A] (⨁ S : GradedModuleCatB 𝒜) :=
    ∑ j, (biproduct.ι S j).1.comp (LinearMap.proj j)
  refine Module.Finite.of_surjective F fun y => ⟨fun j => (biproduct.π S j).1 y, ?_⟩
  have h1 : (∑ j, biproduct.π S j ≫ biproduct.ι S j).1 y = y :=
    congrArg (fun f : (⨁ S) ⟶ (⨁ S) => f.1 y) (IsBilimit.total (biproduct.isBilimit S))
  rw [sum_val_apply] at h1
  rw [LinearMap.sum_apply]
  exact h1

/-- Restriction along a degree-preserving non-unital homomorphism takes finitely generated
graded modules to finitely generated graded modules as soon as it does so for the regular
module. -/
theorem finite_restrict_obj (φ : A →ₙ+* B) (hφ : ∀ n, ∀ a ∈ 𝒜 n, φ a ∈ ℬ n)
    (h : Module.Finite A ((restrict φ hφ).obj (regular ℬ))) {X : GradedModuleCatB ℬ}
    (hX : Module.Finite B X) : Module.Finite A ((restrict φ hφ).obj X) := by
  -- `X` is a quotient of `B ^ n`, through `f : B ^ n → X`
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' B X
  have he : φ 1 * φ 1 = φ 1 := by rw [← map_mul, one_mul]
  -- the restriction of `f`, defined on `(e B) ^ n`
  let F : (Fin n → ((restrict φ hφ).obj (regular ℬ))) →ₗ[A] ((restrict φ hφ).obj X) :=
    { toFun := fun v => (⟨f fun j => (v j).1,
        (map_smul f (φ 1) fun j => (v j).1).symm.trans
          (congrArg f (funext fun j => (v j).2))⟩ : restrictCarrier φ X)
      map_add' := fun v w => Subtype.ext (map_add f (fun j => (v j).1) fun j => (w j).1)
      map_smul' := fun a v => Subtype.ext (map_smul f (φ a) fun j => (v j).1) }
  refine Module.Finite.of_surjective F fun y => ?_
  obtain ⟨w, hw⟩ := hf y.1
  refine ⟨fun j => (⟨φ 1 * w j, by
    show φ 1 * (φ 1 * w j) = φ 1 * w j
    rw [← mul_assoc, he]⟩ : restrictCarrier φ (regular ℬ)), Subtype.ext ?_⟩
  show f (φ 1 • w) = y.1
  rw [map_smul, hw, y.2]

end GradedModuleCatB
