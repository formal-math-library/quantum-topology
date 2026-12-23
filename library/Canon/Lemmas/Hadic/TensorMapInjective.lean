/-
Tensor products of injective maps of topologically free modules over `k⟦X⟧`, `k` a field, are
injective.
-/
import Canon.Lemmas.Hadic.TensorBasis
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Tensor products of injective maps of topologically free modules

Let `k` be a field and let `W₁ → V₁`, `W₂ → V₂` be injective linear maps of topologically free
modules over `k⟦X⟧`.  Then the map `W₁ ⊗ W₂ → V₁ ⊗ V₂` of the ordinary tensor products over
`k⟦X⟧`, before any completion, is injective.  This is the first half of Proposition 2.3 of
Habiro and Lê, where `k = ℂ` and `Wⱼ` is a submodule of `Vⱼ`; the second half, for the completed
tensor products, is `Hadic.completionLinearMap_map_injective`.

The source deduces the first half from the second.  Here it is proved directly: a topologically
free module has no `X`-torsion, so over a field `k` it has no torsion at all; the ring `k⟦X⟧`
is then a discrete valuation ring, over which modules without torsion are flat; and tensoring
with a flat module keeps injective maps injective.

## Main results

* `Hadic.IsTopologicalBasis.isTorsionFree`, `Hadic.IsTopologicallyFree.isTorsionFree`: a
  topologically free module over `k⟦X⟧`, `k` a field, is torsion-free.
* `Hadic.IsTopologicallyFree.flat`: such a module is flat.
* `Hadic.tensorMap_injective_of_isTopologicallyFree`: the tensor product of two injective
  linear maps of topologically free modules is injective.
* `Hadic.tensorMap_subtype_injective`: the case of two submodules.
-/

open PowerSeries TensorProduct

namespace Hadic

variable {k : Type*} [Field k]

section TorsionFree

variable {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V] {ι : Type*} {e : ι → V}

/-- Over a field `k`, a `k⟦X⟧`-module with a topological basis is torsion-free: a nonzero power
series is a unit times a power of `X`, and the module has no `X`-torsion. -/
theorem IsTopologicalBasis.isTorsionFree (he : IsTopologicalBasis k e) :
    Module.IsTorsionFree k⟦X⟧ V := by
  refine ⟨fun r hr => ?_⟩
  have hr0 : r ≠ 0 := hr.ne_zero
  obtain ⟨n, u, hu⟩ : ∃ (n : ℕ) (u : k⟦X⟧ˣ), r = (u : k⟦X⟧) * X ^ n :=
    ⟨r.order.toNat, Unit_of_divided_by_X_pow_order r, by
      rw [Unit_of_divided_by_X_pow_order_nonzero hr0, mul_comm]
      exact X_pow_order_mul_divXPowOrder.symm⟩
  intro x y hxy
  have h0 : r • (x - y) = 0 := by
    rw [smul_sub]
    exact sub_eq_zero.2 hxy
  rw [hu, mul_smul] at h0
  have h1 : (X ^ n : k⟦X⟧) • (x - y) = 0 := by
    have h2 := congrArg (fun z => ((u⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) • z) h0
    simpa [smul_smul] using h2
  exact sub_eq_zero.1 (he.eq_zero_of_X_pow_smul_eq_zero h1)

/-- Over a field `k`, a topologically free `k⟦X⟧`-module is torsion-free. -/
theorem IsTopologicallyFree.isTorsionFree (hV : IsTopologicallyFree k V) :
    Module.IsTorsionFree k⟦X⟧ V := by
  obtain ⟨s, hs⟩ := hV
  exact hs.isTorsionFree

/-- Over a field `k`, a topologically free `k⟦X⟧`-module is flat: it is torsion-free, and
`k⟦X⟧` is a discrete valuation ring. -/
theorem IsTopologicallyFree.flat (hV : IsTopologicallyFree k V) : Module.Flat k⟦X⟧ V := by
  have := hV.isTorsionFree
  infer_instance

end TorsionFree

section Tensor

variable {W₁ V₁ W₂ V₂ : Type*} [AddCommGroup W₁] [Module k⟦X⟧ W₁] [AddCommGroup V₁]
  [Module k⟦X⟧ V₁] [AddCommGroup W₂] [Module k⟦X⟧ W₂] [AddCommGroup V₂] [Module k⟦X⟧ V₂]

/-- **Tensor products of injective linear maps** (Proposition 2.3 of Habiro and Lê, first
half).  Let `k` be a field and let `W₁`, `V₂` be topologically free `k⟦X⟧`-modules.  For
injective linear maps `f₁ : W₁ → V₁` and `f₂ : W₂ → V₂`, the map `f₁ ⊗ f₂ : W₁ ⊗ W₂ → V₁ ⊗ V₂`
of the tensor products over `k⟦X⟧` is injective.  Only the flatness of `W₁` and of `V₂` is
used: the map is the composite of `id ⊗ f₂ : W₁ ⊗ W₂ → W₁ ⊗ V₂` and
`f₁ ⊗ id : W₁ ⊗ V₂ → V₁ ⊗ V₂`. -/
theorem tensorMap_injective_of_flat_left_right (hW₁ : IsTopologicallyFree k W₁)
    (hV₂ : IsTopologicallyFree k V₂) (f₁ : W₁ →ₗ[k⟦X⟧] V₁) (f₂ : W₂ →ₗ[k⟦X⟧] V₂)
    (h₁ : Function.Injective f₁) (h₂ : Function.Injective f₂) :
    Function.Injective (TensorProduct.map f₁ f₂) := by
  have := hW₁.flat
  have := hV₂.flat
  have e : TensorProduct.map f₁ f₂ = f₁.rTensor V₂ ∘ₗ f₂.lTensor W₁ := by
    refine TensorProduct.ext' fun x y => ?_
    simp
  rw [e]
  exact (Module.Flat.rTensor_preserves_injective_linearMap f₁ h₁).comp
    (Module.Flat.lTensor_preserves_injective_linearMap f₂ h₂)

/-- **Tensor products of injective linear maps** (Proposition 2.3 of Habiro and Lê, first
half), as in the source.  Let `k` be a field and let `W₁`, `V₁`, `W₂`, `V₂` be topologically
free `k⟦X⟧`-modules.  For injective linear maps `f₁ : W₁ → V₁` and `f₂ : W₂ → V₂`, the map
`f₁ ⊗ f₂ : W₁ ⊗ W₂ → V₁ ⊗ V₂` of the tensor products over `k⟦X⟧`, not completed, is
injective. -/
theorem tensorMap_injective_of_isTopologicallyFree (hW₁ : IsTopologicallyFree k W₁)
    (_hV₁ : IsTopologicallyFree k V₁) (_hW₂ : IsTopologicallyFree k W₂)
    (hV₂ : IsTopologicallyFree k V₂) (f₁ : W₁ →ₗ[k⟦X⟧] V₁) (f₂ : W₂ →ₗ[k⟦X⟧] V₂)
    (h₁ : Function.Injective f₁) (h₂ : Function.Injective f₂) :
    Function.Injective (TensorProduct.map f₁ f₂) :=
  tensorMap_injective_of_flat_left_right hW₁ hV₂ f₁ f₂ h₁ h₂

/-- The case of submodules, as in the source: if `W₁ ⊆ V₁` and `W₂ ⊆ V₂` are submodules of
`k⟦X⟧`-modules, `k` a field, and all four modules are topologically free, then the natural map
`W₁ ⊗ W₂ → V₁ ⊗ V₂` is injective. -/
theorem tensorMap_subtype_injective (W₁ : Submodule k⟦X⟧ V₁) (W₂ : Submodule k⟦X⟧ V₂)
    (hW₁ : IsTopologicallyFree k W₁) (hV₁ : IsTopologicallyFree k V₁)
    (hW₂ : IsTopologicallyFree k W₂) (hV₂ : IsTopologicallyFree k V₂) :
    Function.Injective (TensorProduct.map W₁.subtype W₂.subtype) :=
  tensorMap_injective_of_isTopologicallyFree hW₁ hV₁ hW₂ hV₂ _ _ W₁.injective_subtype
    W₂.injective_subtype

end Tensor

end Hadic
