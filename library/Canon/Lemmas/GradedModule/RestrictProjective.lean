/-
Restriction of graded modules and finitely generated projective modules.
-/
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.Projective
import Canon.GradedModule.Restriction
import Canon.Lemmas.GradedModule.Examples

/-!
# Restriction preserves finitely generated projective modules

Let `φ : A → B` be a degree-preserving homomorphism of graded rings that need not send `1` to
`1`, and `e = φ 1`.  Restriction along `φ` sends a graded `B`-module `X` to the graded `A`-module
`e X`.  If the restriction `e B` of the regular module is finitely generated and projective over
`A`, then so is the restriction of every finitely generated projective graded `B`-module `X`:
such an `X` is a retract of `B ^ n`, hence `e X` is a retract of `(e B) ^ n`.

## Main result

* `GradedModuleCatB.isFGProjective_restrict_obj`: restriction preserves finitely generated
  projective modules as soon as it does so for the regular module.
-/

universe u

namespace GradedModuleCatB

variable {A B : Type u} [Ring A] [Ring B] {σ τ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
  [SetLike τ B] [AddSubgroupClass τ B] {𝒜 : ℤ → σ} [GradedRing 𝒜] {ℬ : ℤ → τ} [GradedRing ℬ]

/-- Restriction along a degree-preserving non-unital homomorphism takes finitely generated
projective graded modules to finitely generated projective graded modules as soon as it does
so for the regular module. -/
theorem isFGProjective_restrict_obj (φ : A →ₙ+* B) (hφ : ∀ n, ∀ a ∈ 𝒜 n, φ a ∈ ℬ n)
    (h : isFGProjective 𝒜 ((restrict φ hφ).obj (regular ℬ))) {X : GradedModuleCatB ℬ}
    (hX : isFGProjective ℬ X) : isFGProjective 𝒜 ((restrict φ hφ).obj X) := by
  have : Module.Finite B X := hX.1
  have : Module.Projective B X := hX.2
  have : Module.Finite A ((restrict φ hφ).obj (regular ℬ)) := h.1
  have : Module.Projective A ((restrict φ hφ).obj (regular ℬ)) := h.2
  -- `X` is a retract of `B ^ n`, through `g : X → B ^ n` and `f : B ^ n → X`
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective B X
  -- the restriction of `g`, with values in `(e B) ^ n`
  let G : ((restrict φ hφ).obj X) →ₗ[A] (Fin n → ((restrict φ hφ).obj (regular ℬ))) :=
    { toFun := fun x j => (⟨g x.1 j, by
        show φ 1 • g x.1 j = g x.1 j
        rw [← Pi.smul_apply, ← map_smul, x.2]⟩ : restrictCarrier φ (regular ℬ))
      map_add' := fun x y => funext fun j => Subtype.ext (by
        show g (x.1 + y.1) j = g x.1 j + g y.1 j
        rw [map_add, Pi.add_apply])
      map_smul' := fun a x => funext fun j => Subtype.ext (by
        show g (φ a • x.1) j = φ a • g x.1 j
        rw [map_smul, Pi.smul_apply]) }
  -- the restriction of `f`, defined on `(e B) ^ n`
  let F : (Fin n → ((restrict φ hφ).obj (regular ℬ))) →ₗ[A] ((restrict φ hφ).obj X) :=
    { toFun := fun v => (⟨f fun j => (v j).1,
        (map_smul f (φ 1) fun j => (v j).1).symm.trans
          (congrArg f (funext fun j => (v j).2))⟩ : restrictCarrier φ X)
      map_add' := fun v w => Subtype.ext (map_add f (fun j => (v j).1) fun j => (w j).1)
      map_smul' := fun a v => Subtype.ext (map_smul f (φ a) fun j => (v j).1) }
  have hFG : F ∘ₗ G = LinearMap.id :=
    LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun hfg x.1)
  have : Module.Projective A (Fin n → ((restrict φ hφ).obj (regular ℬ))) :=
    Module.Projective.of_equiv (DFinsupp.linearEquivFunOnFintype (R := A)
      (M := fun _ : Fin n => ((restrict φ hφ).obj (regular ℬ))))
  exact ⟨Module.Finite.of_surjective F fun y => ⟨G y, LinearMap.congr_fun hFG y⟩,
    Module.Projective.of_split G F hFG⟩

end GradedModuleCatB
