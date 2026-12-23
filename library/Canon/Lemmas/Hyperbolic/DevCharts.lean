/-
Charts induced on the base of a covering by a developing map.
-/
import Canon.Lemmas.Hyperbolic.AffineMatrix
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.IsLocalHomeomorph

/-!
# Charts induced by a developing map

Let `π : E → X` be a map of topological spaces, in the applications a covering map whose fibres
are the orbits of a group `Γ` acting on `E`, and let `dev : E → H³` be a map. The set
`Hyperbolic.devCharts π dev` consists of the open partial homeomorphisms `φ` from `X` to `H³`
such that, near every point `p` of `E` over the source of `φ`, the map `φ ∘ π` is `dev` followed
by an isometry of `H³`.

When `π` is a quotient covering map for `Γ` and `dev` is a local homeomorphism that intertwines
each element of `Γ` with an isometry, these charts form a maximal atlas of `X` whose transition
maps are locally restrictions of isometries of `H³`:

* `Hyperbolic.exists_mem_devCharts_mem_source`: the sources of these charts cover `X`;
* `Hyperbolic.exists_eventually_eq_of_mem_devCharts`: two of them differ near each common point
  by an isometry;
* `Hyperbolic.mem_devCharts_of_forall`: a partial homeomorphism that is compatible with all of
  them is one of them.
-/

open Set Filter Topology

noncomputable section

namespace Hyperbolic

variable {X E Γ : Type*} [TopologicalSpace X] [TopologicalSpace E] [Group Γ] [MulAction Γ E]
  {π : E → X}

/-- The charts of `X` induced by the map `dev : E → H³` through the map `π : E → X`: the open
partial homeomorphisms `φ` from `X` to `H³` such that near every point `p` with `π p` in the
source of `φ` the map `φ ∘ π` is `dev` followed by an isometry of `H³`. -/
def devCharts (π : E → X) (dev : E → UpperHalfSpace) :
    Set (OpenPartialHomeomorph X UpperHalfSpace) :=
  {φ | ∀ p, π p ∈ φ.source → ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace,
    ∀ᶠ q in 𝓝 p, φ (π q) = g (dev q)}

/-- For an open map `π`, a property that holds at the images of the points near `p` holds near
`π p`. -/
theorem eventually_nhds_of_isOpenMap (hπ : IsOpenMap π) {P : X → Prop} {p : E}
    (h : ∀ᶠ q in 𝓝 p, P (π q)) : ∀ᶠ y in 𝓝 (π p), P y := by
  have h1 : π '' {q | P (π q)} ∈ 𝓝 (π p) := hπ.image_mem_nhds h
  refine mem_of_superset h1 ?_
  rintro _ ⟨q, hq, rfl⟩
  exact hq

/-- If `π` is a quotient covering map for the action of `Γ` and `dev` is a local homeomorphism
that intertwines each element of `Γ` with an isometry, the sources of the charts induced by
`dev` cover `X`. -/
theorem exists_mem_devCharts_mem_source (hπ : IsQuotientCoveringMap π Γ)
    {dev : E → UpperHalfSpace} (hdev : IsLocalHomeomorph dev)
    (hol : ∀ γ : Γ, ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ p, dev (γ • p) = g (dev p))
    (x : X) : ∃ φ ∈ devCharts π dev, x ∈ φ.source := by
  obtain ⟨p₀, rfl⟩ := hπ.surjective x
  obtain ⟨e₁, hp₁, he₁⟩ := hπ.isCoveringMap.isLocalHomeomorph p₀
  obtain ⟨e₂, hp₂, he₂⟩ := hdev p₀
  refine ⟨e₁.symm.trans e₂, ?_, ?_⟩
  · intro p hp
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hp
    obtain ⟨hp1, -⟩ := hp
    have h1 : π (e₁.symm (π p)) = π p := (congrFun he₁ _).trans (e₁.right_inv hp1)
    obtain ⟨γ, hγp⟩ := hπ.apply_eq_iff_mem_orbit.1 h1
    have hγp' : γ • p = e₁.symm (π p) := hγp
    obtain ⟨g, hg⟩ := hol γ
    refine ⟨g, ?_⟩
    have h2 : γ • p ∈ e₁.source := by
      rw [hγp']
      exact e₁.map_target hp1
    have h3 : ∀ᶠ q in 𝓝 p, γ • q ∈ e₁.source :=
      (hπ.continuous_const_smul γ).continuousAt.eventually (e₁.open_source.mem_nhds h2)
    filter_upwards [h3] with q hq
    have h4 : π q = e₁ (γ • q) := by
      rw [← he₁]
      exact (hπ.map_smul γ).symm
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, h4, e₁.left_inv hq, ← he₂, hg]
  · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    refine ⟨?_, ?_⟩
    · rw [he₁]
      exact e₁.map_source hp₁
    · show e₁.symm (π p₀) ∈ e₂.source
      rw [he₁, e₁.left_inv hp₁]
      exact hp₂

/-- If `π` is a surjective open map, two charts induced by `dev` differ near each common point of
their sources by an isometry of `H³`. -/
theorem exists_eventually_eq_of_mem_devCharts (hπ : IsOpenMap π) (hsurj : Function.Surjective π)
    {dev : E → UpperHalfSpace} {φ ψ : OpenPartialHomeomorph X UpperHalfSpace}
    (hφ : φ ∈ devCharts π dev) (hψ : ψ ∈ devCharts π dev) {x : X}
    (hx : x ∈ φ.source ∩ ψ.source) :
    ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ᶠ y in 𝓝 x, ψ y = g (φ y) := by
  obtain ⟨p, rfl⟩ := hsurj x
  obtain ⟨g₁, h₁⟩ := hφ p hx.1
  obtain ⟨g₂, h₂⟩ := hψ p hx.2
  refine ⟨g₂ * g₁⁻¹, eventually_nhds_of_isOpenMap hπ ?_⟩
  filter_upwards [h₁, h₂] with q hq₁ hq₂
  rw [hq₁, hq₂]
  show g₂ (dev q) = g₂ (g₁.symm (g₁ (dev q)))
  rw [IsometryEquiv.symm_apply_apply]

/-- If `π` is continuous, a partial homeomorphism that differs from each chart induced by `dev`
by an isometry near each common point of the sources is itself a chart induced by `dev`, provided
these charts cover `X`. -/
theorem mem_devCharts_of_forall (hπ : Continuous π) {dev : E → UpperHalfSpace}
    (hcov : ∀ x : X, ∃ ψ ∈ devCharts π dev, x ∈ ψ.source)
    {φ : OpenPartialHomeomorph X UpperHalfSpace}
    (h : ∀ ψ ∈ devCharts π dev, ∀ x ∈ φ.source ∩ ψ.source,
      ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ᶠ y in 𝓝 x, φ y = g (ψ y)) :
    φ ∈ devCharts π dev := by
  intro p hp
  obtain ⟨ψ, hψ, hxψ⟩ := hcov (π p)
  obtain ⟨g, hg⟩ := h ψ hψ (π p) ⟨hp, hxψ⟩
  obtain ⟨g', hg'⟩ := hψ p hxψ
  refine ⟨g * g', ?_⟩
  filter_upwards [hπ.continuousAt.eventually hg, hg'] with q hq hq'
  rw [hq, hq']
  rfl

end Hyperbolic
