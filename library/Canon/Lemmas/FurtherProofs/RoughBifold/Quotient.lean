/-
Two maps with the same fibres.
-/
import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-!
# Two maps with the same fibres

Two continuous open maps with the same fibres differ by a homeomorphism.

## Main result

* `FurtherProofs.RoughBifold.exists_openPartialHomeomorph`
-/

open Set Filter Topology Function

namespace FurtherProofs.RoughBifold

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {f : X → Y}
  {g : X → Z}

private theorem apply_invFunOn [Nonempty X] {U : Set X} (hU : IsOpen U)
    (hf : ∀ z ∈ U, map f (𝓝 z) = 𝓝 (f z)) (hg : ∀ z ∈ U, map g (𝓝 z) = 𝓝 (g z))
    (h : ∀ y ∈ U, ∀ z ∈ U, f y = f z → g y = g z) :
    (∀ z ∈ U, g (invFunOn f U (f z)) = g z) ∧ IsOpen (f '' U) ∧
      ContinuousOn (g ∘ invFunOn f U) (f '' U) := by
  have h1 (z) (hz : z ∈ U) : g (invFunOn f U (f z)) = g z :=
    h _ (invFunOn_mem ⟨z, hz, rfl⟩) _ hz (invFunOn_eq ⟨z, hz, rfl⟩)
  refine ⟨h1, isOpen_iff_mem_nhds.2 ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hf z hz ▸ image_mem_map (hU.mem_nhds hz)
  · rintro _ ⟨z, hz, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, ← hf z hz, tendsto_map'_iff, comp_apply, h1 z hz, ← hg z hz]
    exact tendsto_map.congr' (eventually_of_mem (hU.mem_nhds hz) fun y hy => (h1 y hy).symm)

/-- Near a point two continuous open maps with the same fibres differ by a homeomorphism. -/
theorem exists_openPartialHomeomorph {x : X} (hf : ∀ᶠ z in 𝓝 x, map f (𝓝 z) = 𝓝 (f z))
    (hg : ∀ᶠ z in 𝓝 x, map g (𝓝 z) = 𝓝 (g z))
    (h : ∀ᶠ p : X × X in 𝓝 (x, x), f p.1 = f p.2 ↔ g p.1 = g p.2) :
    ∃ e : OpenPartialHomeomorph Y Z, f x ∈ e.source ∧
      ∀ᶠ z in 𝓝 x, f z ∈ e.source ∧ e (f z) = g z := by
  rw [nhds_prod_eq, eventually_prod_self_iff (r := fun y z => f y = f z ↔ g y = g z)] at h
  obtain ⟨W, hW, h⟩ := h
  obtain ⟨U, hU, hUo, hxU⟩ := mem_nhds_iff.1 (inter_mem (inter_mem hf hg) hW)
  have : Nonempty X := ⟨x⟩
  obtain ⟨h1, h2, h3⟩ := apply_invFunOn hUo (fun z hz => (hU hz).1.1) (fun z hz => (hU hz).1.2)
    fun y hy z hz => (h y (hU hy).2 z (hU hz).2).1
  obtain ⟨h4, h5, h6⟩ := apply_invFunOn hUo (fun z hz => (hU hz).1.2) (fun z hz => (hU hz).1.1)
    fun y hy z hz => (h y (hU hy).2 z (hU hz).2).2
  refine ⟨{
    toFun := g ∘ invFunOn f U
    invFun := f ∘ invFunOn g U
    source := f '' U
    target := g '' U
    map_source' := ?_
    map_target' := ?_
    left_inv' := ?_
    right_inv' := ?_
    open_source := h2
    open_target := h5
    continuousOn_toFun := h3
    continuousOn_invFun := h6 }, ⟨x, hxU, rfl⟩, eventually_of_mem (hUo.mem_nhds hxU) fun z hz =>
      ⟨⟨z, hz, rfl⟩, h1 z hz⟩⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, hz, (h1 z hz).symm⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, hz, (h4 z hz).symm⟩
  · rintro _ ⟨z, hz, rfl⟩
    have h7 := h4 _ (invFunOn_mem ⟨z, hz, rfl⟩ : invFunOn f U (f z) ∈ U)
    rw [comp_apply, comp_apply, h7]
    exact invFunOn_eq ⟨z, hz, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    have h7 := h1 _ (invFunOn_mem ⟨z, hz, rfl⟩ : invFunOn g U (g z) ∈ U)
    rw [comp_apply, comp_apply, h7]
    exact invFunOn_eq ⟨z, hz, rfl⟩

end FurtherProofs.RoughBifold
