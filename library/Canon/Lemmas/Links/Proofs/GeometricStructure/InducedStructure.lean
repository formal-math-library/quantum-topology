/-
`(G, X)`-structures defined by local homeomorphisms into the model space.
-/
import Canon.Lemmas.Geometry.GX.Atlas
import Canon.Published.GeometricStructure.InducedStructure

/-!
# `(G, X)`-structures defined by local homeomorphisms into the model space

A local homeomorphism `D : N → X` into the model space pulls back a `(G, X)`-structure to `N`, the
structure `GX.Structure.ofLocalHomeomorph`. If `N` is a covering space of `M` with group `Γ` and `D`
is equivariant for a homomorphism `Γ → G`, the pair defines a structure on `M`, the structure
`GX.Structure.ofDeveloping`. This file characterises both by the property
`Published.GeometricStructure.IsInduced` that a local homeomorphism preserves the structures.

## Main results

* `ofLocalHomeomorph`: the structure pulled back by `D` is the one that `D` induces from the model
  space.
* `ofDeveloping`: the structure defined by `D` on `M` is the one from which the covering induces the
  structure that `D` induces from the model space.
-/

namespace Published.Links.InducedStructure

open Topology GX GeometricStructure

variable {G X M N Γ : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [TopologicalSpace M]
  [TopologicalSpace N] [Group Γ] [MulAction Γ N]

variable (G X) in
/-- The structure of the model space, for which the identity is a chart. -/
def model : Structure G X X :=
  Structure.ofAtlas (A := {OpenPartialHomeomorph.refl X}) ⟨fun x => ⟨_, rfl, Set.mem_univ x⟩, by
    rintro _ rfl _ rfl x -
    exact ⟨1, .of_forall fun y => (one_smul G y).symm⟩⟩

/-- **Pulled-back structures.** For a local homeomorphism `D` into the model space, a structure is
`GX.Structure.ofLocalHomeomorph` if and only if `D` induces it from the model space, in the sense of
`Published.GeometricStructure.IsInduced`. -/
theorem ofLocalHomeomorph {D : N → X} (hD : IsLocalHomeomorph D) (T : Structure G X N) :
    T = Structure.ofLocalHomeomorph G hD ↔ IsInduced T (model G X) hD := by
  constructor
  · rintro rfl x φ hφ hx ψ hψ hxψ
    obtain ⟨g, hg⟩ := Structure.eventually_eq_smul_of_mem_atlas_ofLocalHomeomorph hD hφ hx
    obtain ⟨k, hk⟩ := hψ _ rfl (D x) ⟨hxψ, Set.mem_univ _⟩
    refine ⟨k * g, ?_⟩
    filter_upwards [hg, hD.continuous.continuousAt.eventually hk] with y hy hy'
    rw [hy', mul_smul, ← hy]
    rfl
  · refine fun h => Structure.eq_of_atlas_subset_atlas fun φ hφ =>
      (Structure.mem_atlas_ofLocalHomeomorph_iff hD).2 fun x hx => ?_
    obtain ⟨g, hg⟩ := h x φ hφ hx _ (Structure.subset_atlas_ofAtlas_self _ rfl) (Set.mem_univ _)
    exact ⟨g⁻¹, hg.mono fun y hy => by rw [← inv_smul_smul g (φ y), ← hy]; rfl⟩

/-- **Structures of developing pairs.** Let `p : N → M` be a covering with group `Γ`, and let `D` be
a local homeomorphism into the model space that is equivariant for a homomorphism `Γ → G`. A
structure on `M` is `GX.Structure.ofDeveloping` if and only if `p` induces from it the structure
that `D` induces from the model space, in the sense of `Published.GeometricStructure.IsInduced`. -/
theorem ofDeveloping {p : N → M} (hp : IsQuotientCoveringMap p Γ) {D : N → X}
    (hD : IsLocalHomeomorph D) (ρ : Γ →* G) (hρ : ∀ (γ : Γ) (e : N), D (γ • e) = ρ γ • D e)
    (S : Structure G X M) :
    S = Structure.ofDeveloping hp hD ρ hρ ↔ ∃ T : Structure G X N,
      IsInduced T S hp.isCoveringMap.isLocalHomeomorph ∧ IsInduced T (model G X) hD := by
  simp_rw [← ofLocalHomeomorph hD, exists_eq_right]
  constructor
  · rintro rfl x φ hφ hx ψ hψ hxψ
    obtain ⟨g, hg⟩ := Structure.eventually_eq_smul_of_mem_atlas_ofLocalHomeomorph hD hφ hx
    obtain ⟨k, hk⟩ := Structure.eventually_eq_smul_of_mem_atlas_ofDeveloping hp hD ρ hρ x hψ hxψ
    refine ⟨k⁻¹ * g, ?_⟩
    filter_upwards [hg, hk] with y hy hy'
    rw [mul_smul, ← hy, hy', inv_smul_smul]
  · refine fun h => Structure.eq_of_atlas_subset_atlas fun ψ hψ =>
      (Structure.ofDeveloping hp hD ρ hρ).maximal ψ fun χ hχ x hx => ?_
    obtain ⟨e, rfl⟩ := hp.surjective x
    obtain ⟨φ, hφ, he⟩ := (Structure.ofLocalHomeomorph G hD).exists_mem_atlas e
    obtain ⟨g, hg⟩ := h e φ hφ he ψ hψ hx.1
    obtain ⟨k, hk⟩ := Structure.eventually_eq_smul_of_mem_atlas_ofLocalHomeomorph hD hφ he
    obtain ⟨l, hl⟩ := Structure.eventually_eq_smul_of_mem_atlas_ofDeveloping hp hD ρ hρ e hχ hx.2
    refine ⟨g * k⁻¹ * l, ?_⟩
    rw [← hp.isCoveringMap.isLocalHomeomorph.map_nhds_eq, Filter.eventually_map]
    filter_upwards [hg, hk, hl] with y hy hy' hy''
    rw [hy, mul_smul, mul_smul, ← hy'', hy', inv_smul_smul]

end Published.Links.InducedStructure
