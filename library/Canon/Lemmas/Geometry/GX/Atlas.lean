/-
Atlases and the structures that they define.
-/
import Canon.Lemmas.Geometry.GX.Developing

/-!
# `(G, X)`-atlases and the structures that they define

A `(G, X)`-structure is a maximal atlas, so it is determined by any of its atlases: this file
shows that a `(G, X)`-atlas lies in exactly one `(G, X)`-structure, and describes the charts of
the structure pulled back by a local homeomorphism.

## Main results

* `GX.Structure.eq_of_atlas_subset_atlas`: two structures of which one contains the charts of
  the other are equal.
* `GX.Structure.existsUnique_subset_atlas`: a `(G, X)`-atlas lies in exactly one structure.
* `GX.Structure.mem_atlas_ofLocalHomeomorph_iff`: the charts of the structure pulled back by a
  local homeomorphism `f` are the charts that are, near each point, `f` followed by an element of
  `G`.
-/

namespace GX

open Topology Set Filter

variable {G X M : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [TopologicalSpace M]

/-- Two `(G, X)`-structures on `M` of which one contains the charts of the other are equal. -/
theorem Structure.eq_of_atlas_subset_atlas {S T : Structure G X M} (h : S.atlas ⊆ T.atlas) :
    S = T := by
  have h' : T.atlas ⊆ S.atlas := fun φ hφ =>
    S.maximal φ fun ψ hψ x hx => T.compatible ψ (h hψ) φ hφ x ⟨hx.2, hx.1⟩
  have he : S.atlas = T.atlas := Subset.antisymm h h'
  cases S
  cases T
  cases he
  rfl

/-- The charts of a `(G, X)`-atlas are charts of the structure that it defines. -/
theorem Structure.subset_atlas_ofAtlas_self {A : Set (OpenPartialHomeomorph M X)}
    (hA : IsAtlas G A) : A ⊆ (Structure.ofAtlas hA).atlas :=
  fun φ hφ ψ hψ x hx => hA.2 ψ hψ φ hφ x ⟨hx.2, hx.1⟩

/-- A `(G, X)`-atlas lies in exactly one `(G, X)`-structure. -/
theorem Structure.existsUnique_subset_atlas {A : Set (OpenPartialHomeomorph M X)}
    (hA : IsAtlas G A) : ∃! S : Structure G X M, A ⊆ S.atlas := by
  refine ⟨Structure.ofAtlas hA, Structure.subset_atlas_ofAtlas_self hA, fun S hS => ?_⟩
  exact Structure.eq_of_atlas_subset_atlas fun φ hφ ψ hψ x hx =>
    S.compatible ψ (hS hψ) φ hφ x ⟨hx.2, hx.1⟩

/-- The charts of the structure pulled back by a local homeomorphism `f` are the charts that
are, near each point of their domain, `f` followed by the action of an element of `G`. -/
theorem Structure.mem_atlas_ofLocalHomeomorph_iff {f : M → X} (hf : IsLocalHomeomorph f)
    {φ : OpenPartialHomeomorph M X} :
    φ ∈ (Structure.ofLocalHomeomorph G hf).atlas ↔
      ∀ y ∈ φ.source, ∃ g : G, ∀ᶠ y' in 𝓝 y, φ y' = g • f y' := by
  constructor
  · intro hφ y hy
    obtain ⟨g, hg⟩ := Structure.eventually_eq_smul_of_mem_atlas_ofLocalHomeomorph hf hφ hy
    exact ⟨g⁻¹, hg.mono fun y' hy' => by rw [hy', inv_smul_smul]⟩
  · intro h
    refine (Structure.ofLocalHomeomorph G hf).maximal φ fun ψ hψ x hx => ?_
    obtain ⟨g, hg⟩ := h x hx.1
    obtain ⟨k, hk⟩ := Structure.eventually_eq_smul_of_mem_atlas_ofLocalHomeomorph hf hψ hx.2
    refine ⟨g * k, ?_⟩
    filter_upwards [hg, hk] with y hy hy'
    rw [hy, hy', mul_smul]

end GX
