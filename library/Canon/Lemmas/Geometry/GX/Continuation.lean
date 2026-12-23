/-
Continuation of the charts of a `(G, X)`-structure over a covering space.
-/
import Canon.Geometry.GX.Structure
import Canon.Lemmas.Covering.Continuation
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Covering.Quotient
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Continuation of the charts of a `(G, X)`-structure

Let `S` be a `(G, X)`-structure on `M` and `p : E → M` a covering map. A map `D : E → X` is
called a continuation of the charts of `S` here when, near each point `e` of `E` and for each
chart `φ` of `S` whose domain contains `p e`, it is `φ ∘ p` followed by an element of `G`.
Suppose that an element of `G` is determined by its action on a nonempty open subset of `X`.

* `GX.Structure.existsUnique_continuation`: over a simply connected, locally path connected
  space `E` there is exactly one continuation that is `φ₁ ∘ p` near a point `e₀`, for a chart
  `φ₁` whose domain contains `p e₀`.
* `GX.Structure.exists_forall_eq_smul_of_continuation`: two continuations over a connected space
  differ by an element of `G`.
* `GX.Structure.eq_of_eventually_smul_eq_smul_continuation`: an element of `G` is determined by
  its action on the values of a continuation near a point.
* `GX.Structure.exists_monoidHom_forall_smul_eq_of_continuation`: a group `Γ` of covering
  transformations acts on the values of a continuation through a homomorphism to `G`.
-/

namespace GX

open Topology Set Filter

variable {G X M E : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [TopologicalSpace M]
  [TopologicalSpace E]

/-- If an element of `G` is determined by its action on a nonempty open subset of `X`, then an
element `g` of `G` that fixes the values of `φ ∘ p` near a point, for a chart `φ` and a
continuous open map `p`, is the unit. -/
theorem eq_one_of_eventually_smul_chart_eq
    (hG : ∀ g h : G, ∀ U : Set X, IsOpen U → U.Nonempty → (∀ x ∈ U, g • x = h • x) → g = h)
    {p : E → M} (hp : Continuous p) (hp' : IsOpenMap p) {φ : OpenPartialHomeomorph M X} {e : E}
    (he : p e ∈ φ.source) {g : G} (h : ∀ᶠ e' in 𝓝 e, g • φ (p e') = φ (p e')) : g = 1 := by
  obtain ⟨W, hW, hWo, heW⟩ := eventually_nhds_iff.1 h
  have hopen : IsOpen (W ∩ p ⁻¹' φ.source) := hWo.inter (φ.open_source.preimage hp)
  have hsub : p '' (W ∩ p ⁻¹' φ.source) ⊆ φ.source := by
    rintro _ ⟨e', he', rfl⟩
    exact he'.2
  refine hG g 1 (φ '' (p '' (W ∩ p ⁻¹' φ.source)))
    (φ.isOpen_image_of_subset_source (hp' _ hopen) hsub)
    ⟨_, mem_image_of_mem _ (mem_image_of_mem _ ⟨heW, he⟩)⟩ ?_
  rintro _ ⟨_, ⟨e', he', rfl⟩, rfl⟩
  rw [one_smul]
  exact hW e' he'.1

/-- **Existence and uniqueness of the continuation of a chart.** Let `p : E → M` be a covering
map from a simply connected, locally path connected space, and suppose that an element of `G` is
determined by its action on a nonempty open subset of `X`. For a chart `φ₁` of the structure
`S` on `M` whose domain contains `p e₀`, there is exactly one map `D : E → X` that is `φ₁ ∘ p`
near `e₀` and, near each point `e`, is `φ ∘ p` followed by an element of `G` for each chart `φ`
of `S` whose domain contains `p e`. -/
theorem Structure.existsUnique_continuation [SimplyConnectedSpace E]
    [LocallyPathConnectedSpace E] (S : Structure G X M)
    (hG : ∀ g h : G, ∀ U : Set X, IsOpen U → U.Nonempty → (∀ x ∈ U, g • x = h • x) → g = h)
    {p : E → M} (hp : IsCoveringMap p) {φ₁ : OpenPartialHomeomorph M X} (hφ₁ : φ₁ ∈ S.atlas)
    {e₀ : E} (he₀ : p e₀ ∈ φ₁.source) :
    ∃! D : E → X, (∀ e : E, ∀ φ ∈ S.atlas, p e ∈ φ.source →
      ∃ g : G, ∀ᶠ e' in 𝓝 e, D e' = g • φ (p e')) ∧ ∀ᶠ e in 𝓝 e₀, D e = φ₁ (p e) := by
  have h := existsUnique_forall_eventually_eq_smul (B := E) (Y := X) (G := G) (ι := S.atlas)
    (U := fun φ => p ⁻¹' φ.1.source) (f := fun φ e => φ.1 (p e))
    (fun φ => φ.1.open_source.preimage hp.continuous)
    (fun e => by
      obtain ⟨φ, hφ, he⟩ := S.exists_mem_atlas (p e)
      exact ⟨⟨φ, hφ⟩, he⟩)
    (fun φ ψ e he => by
      obtain ⟨g, hg⟩ := S.compatible φ.1 φ.2 ψ.1 ψ.2 (p e) he
      exact ⟨g, hp.continuous.continuousAt.eventually hg⟩)
    (fun φ e he g hg => eq_one_of_eventually_smul_chart_eq hG hp.continuous hp.isOpenMap he hg)
    (i₀ := ⟨φ₁, hφ₁⟩) (x₀ := e₀) he₀
  obtain ⟨D, ⟨hD1, hD2⟩, hD3⟩ := h
  refine ⟨D, ⟨fun e φ hφ he => hD1 ⟨φ, hφ⟩ e he, hD2⟩, fun D' hD' => hD3 D' ⟨?_, hD'.2⟩⟩
  exact fun φ e he => hD'.1 e φ.1 φ.2 he

/-- **Uniqueness of continuations up to the group.** Let `p : E → M` be a continuous open map
from a connected space, and suppose that an element of `G` is determined by its action on a
nonempty open subset of `X`. Two maps `D`, `D' : E → X` that near each point `e` are `φ ∘ p`
followed by an element of `G`, for each chart `φ` of the structure `S` on `M` whose domain
contains `p e`, differ by an element of `G`. -/
theorem Structure.exists_forall_eq_smul_of_continuation [PreconnectedSpace E]
    (S : Structure G X M)
    (hG : ∀ g h : G, ∀ U : Set X, IsOpen U → U.Nonempty → (∀ x ∈ U, g • x = h • x) → g = h)
    {p : E → M} (hp : Continuous p) (hp' : IsOpenMap p) {D D' : E → X}
    (hD : ∀ e : E, ∀ φ ∈ S.atlas, p e ∈ φ.source → ∃ g : G, ∀ᶠ e' in 𝓝 e, D e' = g • φ (p e'))
    (hD' : ∀ e : E, ∀ φ ∈ S.atlas, p e ∈ φ.source →
      ∃ g : G, ∀ᶠ e' in 𝓝 e, D' e' = g • φ (p e')) :
    ∃ g : G, ∀ e, D' e = g • D e :=
  exists_forall_eq_smul_of_eventually_eq_smul (B := E) (Y := X) (G := G) (ι := S.atlas)
    (U := fun φ => p ⁻¹' φ.1.source) (f := fun φ e => φ.1 (p e))
    (fun e => by
      obtain ⟨φ, hφ, he⟩ := S.exists_mem_atlas (p e)
      exact ⟨⟨φ, hφ⟩, he⟩)
    (fun φ e he g hg => eq_one_of_eventually_smul_chart_eq hG hp hp' he hg)
    (fun φ e he => hD e φ.1 φ.2 he) (fun φ e he => hD' e φ.1 φ.2 he)

/-- An element of `G` is determined by its action on the values, near a point, of a map `D`
that near each point `e` is `φ ∘ p` followed by an element of `G` for each chart `φ` whose
domain contains `p e`. -/
theorem Structure.eq_of_eventually_smul_eq_smul_continuation (S : Structure G X M)
    (hG : ∀ g h : G, ∀ U : Set X, IsOpen U → U.Nonempty → (∀ x ∈ U, g • x = h • x) → g = h)
    {p : E → M} (hp : Continuous p) (hp' : IsOpenMap p) {D : E → X}
    (hD : ∀ e : E, ∀ φ ∈ S.atlas, p e ∈ φ.source → ∃ g : G, ∀ᶠ e' in 𝓝 e, D e' = g • φ (p e'))
    {k k' : G} {e : E} (h : ∀ᶠ e' in 𝓝 e, k • D e' = k' • D e') : k = k' :=
  eq_of_eventually_smul_eq_smul (B := E) (Y := X) (G := G) (ι := S.atlas)
    (U := fun φ => p ⁻¹' φ.1.source) (f := fun φ e => φ.1 (p e))
    (fun e => by
      obtain ⟨φ, hφ, he⟩ := S.exists_mem_atlas (p e)
      exact ⟨⟨φ, hφ⟩, he⟩)
    (fun φ e he g hg => eq_one_of_eventually_smul_chart_eq hG hp hp' he hg)
    (fun φ e he => hD e φ.1 φ.2 he) h

/-- **Holonomy of a continuation.** Let `p : E → M` be a quotient covering map for the action of a
group `Γ` on a connected space `E`, and suppose that an element of `G` is determined by its
action on a nonempty open subset of `X`. If `D : E → X` is, near each point `e`, the map `φ ∘ p`
followed by an element of `G` for each chart `φ` of the structure `S` on `M` whose domain
contains `p e`, then there is a homomorphism `H : Γ →* G` with `D (γ • e) = H γ • D e`. -/
theorem Structure.exists_monoidHom_forall_smul_eq_of_continuation {Γ : Type*} [Group Γ]
    [MulAction Γ E] [ConnectedSpace E] (S : Structure G X M)
    (hG : ∀ g h : G, ∀ U : Set X, IsOpen U → U.Nonempty → (∀ x ∈ U, g • x = h • x) → g = h)
    {p : E → M} (hp : IsQuotientCoveringMap p Γ) {D : E → X}
    (hD : ∀ e : E, ∀ φ ∈ S.atlas, p e ∈ φ.source →
      ∃ g : G, ∀ᶠ e' in 𝓝 e, D e' = g • φ (p e')) :
    ∃ H : Γ →* G, ∀ (γ : Γ) (e : E), D (γ • e) = H γ • D e := by
  have := hp.toContinuousConstSMul
  refine exists_monoidHom_forall_smul_eq (B := E) (Y := X) (G := G) (ι := S.atlas)
    (U := fun φ => p ⁻¹' φ.1.source) (f := fun φ e => φ.1 (p e))
    (fun e => by
      obtain ⟨φ, hφ, he⟩ := S.exists_mem_atlas (p e)
      exact ⟨⟨φ, hφ⟩, he⟩)
    (fun φ e he g hg => eq_one_of_eventually_smul_chart_eq hG hp.isCoveringMap.continuous
      hp.isCoveringMap.isOpenMap he hg)
    (fun φ e he => hD e φ.1 φ.2 he) fun γ φ e he => ?_
  have he' : p (γ • e) ∈ φ.1.source := by
    rw [hp.map_smul]
    exact he
  obtain ⟨g, hg⟩ := hD (γ • e) φ.1 φ.2 he'
  refine ⟨g, ((continuous_const_smul γ).continuousAt.eventually hg).mono fun e' he' => ?_⟩
  rw [he', hp.map_smul]

end GX
