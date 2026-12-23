/-
Limits of maps of chains that are homotopic.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Canon.Lemmas.FurtherProofs.AdmissibleFloer.HomologyMap

/-!
# Limits of homotopic maps

Maps between complexes with finitely many generators form a space of finite dimension, in which the
maps that are homotopic to zero are a closed subspace.  So limits of homotopic maps are homotopic.

## Main results

* `FurtherProofs.AdmissibleFloer.homotopic_of_tendsto`: limits of homotopic maps.
* `FurtherProofs.AdmissibleFloer.comp_eq_comp_of_homotopic`: an operator that an injective chain
  map carries, up to homotopy, to a chain map is a chain map.
-/

open Filter Topology

namespace FurtherProofs.AdmissibleFloer

/-- **Limits of homotopic maps** are homotopic, for complexes with finitely many generators. -/
theorem homotopic_of_tendsto {α β ι : Type*} [Finite α] [Finite β] {D : (α →₀ ℂ) →ₗ[ℂ] (α →₀ ℂ)}
    {E : (β →₀ ℂ) →ₗ[ℂ] (β →₀ ℂ)} {l : Filter ι} {f g : ι → (α →₀ ℂ) →ₗ[ℂ] (β →₀ ℂ)}
    {F G : (α →₀ ℂ) →ₗ[ℂ] (β →₀ ℂ)}
    (hf : ∀ x y, Tendsto (fun i => f i (.single x 1) y) l (𝓝 (F (.single x 1) y)))
    (hg : ∀ x y, Tendsto (fun i => g i (.single x 1) y) l (𝓝 (G (.single x 1) y)))
    (h : ∃ᶠ i in l, Homotopic D E (f i) (g i)) : Homotopic D E F G := by
  let m : ((α →₀ ℂ) →ₗ[ℂ] (β →₀ ℂ)) →ₗ[ℂ] α → β → ℂ :=
    { toFun k x y := k (.single x 1) y
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  let N : Submodule ℂ (α → β → ℂ) := LinearMap.range (m ∘ₗ
    { toFun k := E ∘ₗ k + k ∘ₗ D
      map_add' k k' := by
        rw [LinearMap.comp_add, LinearMap.add_comp]
        abel
      map_smul' c k := by
        rw [LinearMap.comp_smul, LinearMap.smul_comp, smul_add]
        rfl })
  have hN : IsClosed (N : Set (α → β → ℂ)) := N.closed_of_finiteDimensional
  obtain ⟨k, hk⟩ : m (F - G) ∈ N := hN.mem_of_frequently_of_tendsto
    (h.mono fun i ⟨k, hk⟩ => ⟨k, (congrArg m hk).symm⟩)
    (tendsto_pi_nhds.2 fun x => tendsto_pi_nhds.2 fun y => (hf x y).sub (hg x y))
  refine ⟨k, Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => ?_)⟩
  exact (congrFun (congrFun hk x) y).symm

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {D : V →ₗ[ℂ] V} {E : W →ₗ[ℂ] W}

/-- **An operator is a chain map** if an injective chain map carries it, up to homotopy, to one. -/
theorem comp_eq_comp_of_homotopic (hD : D ∘ₗ D = 0) (hE : E ∘ₗ E = 0) {f : V →ₗ[ℂ] W}
    (hf : E ∘ₗ f = f ∘ₗ D) (hf' : Function.Injective f) {T : V →ₗ[ℂ] V} {S : W →ₗ[ℂ] W}
    (hS : E ∘ₗ S = S ∘ₗ E) (h : Homotopic D E (f ∘ₗ T) (S ∘ₗ f)) : D ∘ₗ T = T ∘ₗ D := by
  obtain ⟨k, hk⟩ := h
  have h1 (x : V) : f (T x) = S (f x) + (E (k x) + k (D x)) :=
    eq_add_of_sub_eq' (LinearMap.congr_fun hk x)
  have h2 (x : V) : E (f x) = f (D x) := LinearMap.congr_fun hf x
  have h3 (x : V) : D (D x) = 0 := LinearMap.congr_fun hD x
  have h4 (x : W) : E (E x) = 0 := LinearMap.congr_fun hE x
  have h5 (x : W) : E (S x) = S (E x) := LinearMap.congr_fun hS x
  refine LinearMap.ext fun x => hf' ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← h2, h1, h1, map_add, map_add, h3, h4, h5, h2,
    map_zero, zero_add, add_zero]

end FurtherProofs.AdmissibleFloer
