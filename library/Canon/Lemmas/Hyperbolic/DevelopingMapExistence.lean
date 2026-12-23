import Canon.Lemmas.Covering.Continuation
import Canon.Lemmas.Hyperbolic.AffineMatrix
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Covering.Quotient

/-!
# Existence and uniqueness of developing maps, and their holonomy

Let `X` be a space with an atlas of charts into hyperbolic 3-space whose changes of charts are
restrictions of isometries, and let `π : E → X` be a local homeomorphism from a simply connected
space (for example a universal covering of `X`). Then the charts, read on `E`, can be continued
analytically to a single map `dev : E → H³`, a developing map: near each point it is a chart
followed by an isometry. Two developing maps on a connected space differ by one isometry, which
they determine; hence a developing map on the total space of a covering `E → X = E/Γ` is
equivariant for a unique homomorphism from `Γ` to the isometry group, its holonomy.

## Main results

* `Hyperbolic.locallyPathConnectedSpace_of_isLocalHomeomorph`: a space locally homeomorphic to a
  space covered by charts into hyperbolic 3-space is locally path connected.
* `Hyperbolic.exists_dev_of_isLocalHomeomorph`: the existence of developing maps.
* `Hyperbolic.exists_isometry_forall_dev_eq`: two developing maps on a preconnected space differ
  by an isometry.
* `Hyperbolic.eq_of_forall_apply_dev_eq`: an isometry is determined by its values on the image of
  a developing map.
* `Hyperbolic.exists_hol_of_dev`: the holonomy homomorphism of a developing map.
-/

open Set Filter Topology

namespace Hyperbolic

variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] {π : E → X}

/-- Hyperbolic 3-space is locally path connected. -/
instance UpperHalfSpace.instLocallyPathConnectedSpace : LocallyPathConnectedSpace UpperHalfSpace :=
  UpperHalfSpace.isOpenEmbedding_coords.locallyPathConnectedSpace

/-- A space with a local homeomorphism to a space that is covered by charts into hyperbolic 3-space
is locally path connected. -/
theorem locallyPathConnectedSpace_of_isLocalHomeomorph (hπ : IsLocalHomeomorph π)
    {atlas : Set (OpenPartialHomeomorph X UpperHalfSpace)}
    (hcov : ∀ x, ∃ φ ∈ atlas, x ∈ φ.source) : LocallyPathConnectedSpace E := by
  choose e he using hπ
  choose φ hφ using hcov
  let _ : ChartedSpace UpperHalfSpace E :=
    { atlas := range fun p => (e p).trans (φ (π p))
      chartAt := fun p => (e p).trans (φ (π p))
      mem_chart_source := fun p => by
        refine ⟨(he p).1, ?_⟩
        change e p p ∈ (φ (π p)).source
        rw [← (he p).2]
        exact (hφ (π p)).2
      chart_mem_atlas := fun p => ⟨p, rfl⟩ }
  exact ChartedSpace.locallyPathConnectedSpace UpperHalfSpace E

/-- **Existence of developing maps.** Let `atlas` be a set of charts of `X` into hyperbolic
3-space that cover `X` and any two of which differ near each common point by an isometry, and let
`π : E → X` be a local homeomorphism from a simply connected space. Then there is a map
`dev : E → H³` that near each point `p` is `g ∘ φ ∘ π`, for each chart `φ` at `π p` and an isometry
`g` depending on `φ` and `p`. -/
theorem exists_dev_of_isLocalHomeomorph [SimplyConnectedSpace E] (hπ : IsLocalHomeomorph π)
    (atlas : Set (OpenPartialHomeomorph X UpperHalfSpace))
    (hcov : ∀ x, ∃ φ ∈ atlas, x ∈ φ.source)
    (hcompat : ∀ φ ∈ atlas, ∀ ψ ∈ atlas, ∀ x ∈ φ.source ∩ ψ.source,
      ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ᶠ y in 𝓝 x, ψ y = g (φ y)) :
    ∃ dev : E → UpperHalfSpace, ∀ φ ∈ atlas, ∀ p : E, π p ∈ φ.source →
      ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ᶠ q in 𝓝 p, dev q = g (φ (π q)) := by
  have := locallyPathConnectedSpace_of_isLocalHomeomorph hπ hcov
  let _ : MulAction (UpperHalfSpace ≃ᵢ UpperHalfSpace) UpperHalfSpace :=
    { smul := fun g p => g p
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  obtain ⟨dev, hdev⟩ := exists_forall_eventually_eq_smul (B := E) (Y := UpperHalfSpace)
    (G := UpperHalfSpace ≃ᵢ UpperHalfSpace) (ι := atlas) (U := fun φ => π ⁻¹' φ.1.source)
    (f := fun φ p => φ.1 (π p)) (fun φ => φ.1.open_source.preimage hπ.continuous)
    (fun p => by
      obtain ⟨φ, h, hp⟩ := hcov (π p)
      exact ⟨⟨φ, h⟩, hp⟩)
    (fun φ ψ p hp => by
      obtain ⟨g, hg⟩ := hcompat φ.1 φ.2 ψ.1 ψ.2 (π p) hp
      exact ⟨g, hπ.continuous.continuousAt.eventually hg⟩)
    (fun φ p hp g hg => by
      have h1 : ∀ᶠ q in 𝓝 (φ.1 (π p)), g q = q := by
        rw [← φ.1.map_nhds_eq hp, ← hπ.map_nhds_eq p, Filter.map_map]
        exact hg
      obtain ⟨V, hV, hVo, hpV⟩ := mem_nhds_iff.1 h1
      exact eq_one_of_forall_mem_apply_eq_self hVo ⟨_, hpV⟩ fun q hq => hV hq)
  exact ⟨dev, fun φ hφ p hp => hdev ⟨φ, hφ⟩ p hp⟩

/-- A map that near `p` is a chart followed by an isometry sends the neighbourhoods of `p` onto
the neighbourhoods of its value at `p`. -/
theorem map_nhds_eq_of_eventually_eq (hπ : IsLocalHomeomorph π)
    {φ : OpenPartialHomeomorph X UpperHalfSpace} {p : E} (hp : π p ∈ φ.source)
    {dev : E → UpperHalfSpace} {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (h : ∀ᶠ q in 𝓝 p, dev q = g (φ (π q))) : Filter.map dev (𝓝 p) = 𝓝 (dev p) := by
  have h1 : Filter.map dev (𝓝 p) = Filter.map (fun q => g (φ (π q))) (𝓝 p) := Filter.map_congr h
  have h2 : Filter.map (fun q => g (φ (π q))) (𝓝 p) =
      Filter.map g (Filter.map φ (Filter.map π (𝓝 p))) := by
    rw [Filter.map_map, Filter.map_map]
    rfl
  rw [h1, h2, hπ.map_nhds_eq p, φ.map_nhds_eq hp, h.self_of_nhds]
  exact g.toHomeomorph.map_nhds_eq _

/-- Two isometries that agree near a value of a developing map are equal. -/
theorem eq_of_eventually_apply_dev_eq (hπ : IsLocalHomeomorph π)
    {atlas : Set (OpenPartialHomeomorph X UpperHalfSpace)}
    (hcov : ∀ x, ∃ φ ∈ atlas, x ∈ φ.source) {dev : E → UpperHalfSpace}
    (hdev : ∀ φ ∈ atlas, ∀ p : E, π p ∈ φ.source →
      ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ᶠ q in 𝓝 p, dev q = g (φ (π q)))
    {k k' : UpperHalfSpace ≃ᵢ UpperHalfSpace} {p : E}
    (h : ∀ᶠ q in 𝓝 p, k (dev q) = k' (dev q)) : k = k' := by
  obtain ⟨φ, hφ, hp⟩ := hcov (π p)
  obtain ⟨g, hg⟩ := hdev φ hφ p hp
  have h1 : ∀ᶠ y in 𝓝 (dev p), k y = k' y := by
    rw [← map_nhds_eq_of_eventually_eq hπ hp hg]
    exact h
  obtain ⟨V, hV, hVo, hpV⟩ := mem_nhds_iff.1 h1
  exact eq_of_forall_mem_apply_eq hVo ⟨_, hpV⟩ fun y hy => hV hy

/-- An isometry is determined by its values on the image of a developing map. -/
theorem eq_of_forall_apply_dev_eq [Nonempty E] (hπ : IsLocalHomeomorph π)
    {atlas : Set (OpenPartialHomeomorph X UpperHalfSpace)}
    (hcov : ∀ x, ∃ φ ∈ atlas, x ∈ φ.source) {dev : E → UpperHalfSpace}
    (hdev : ∀ φ ∈ atlas, ∀ p : E, π p ∈ φ.source →
      ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ᶠ q in 𝓝 p, dev q = g (φ (π q)))
    {k k' : UpperHalfSpace ≃ᵢ UpperHalfSpace} (h : ∀ p, k (dev p) = k' (dev p)) : k = k' :=
  eq_of_eventually_apply_dev_eq hπ hcov hdev (p := Classical.arbitrary E) (Eventually.of_forall h)

/-- **Uniqueness of developing maps.** Two developing maps on a preconnected space, each of them
near each point a chart of the atlas followed by an isometry, differ by an isometry of hyperbolic
3-space. -/
theorem exists_isometry_forall_dev_eq [PreconnectedSpace E] (hπ : IsLocalHomeomorph π)
    {atlas : Set (OpenPartialHomeomorph X UpperHalfSpace)}
    (hcov : ∀ x, ∃ φ ∈ atlas, x ∈ φ.source) {dev dev' : E → UpperHalfSpace}
    (hdev : ∀ φ ∈ atlas, ∀ p : E, π p ∈ φ.source →
      ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ᶠ q in 𝓝 p, dev q = g (φ (π q)))
    (hdev' : ∀ φ ∈ atlas, ∀ p : E, π p ∈ φ.source →
      ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ᶠ q in 𝓝 p, dev' q = g (φ (π q))) :
    ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ p, dev' p = g (dev p) := by
  rcases isEmpty_or_nonempty E with hE | ⟨⟨p₀⟩⟩
  · exact ⟨1, fun p => isEmptyElim p⟩
  -- near each point the two maps differ by an isometry
  have hloc : ∀ p : E, ∃ k : UpperHalfSpace ≃ᵢ UpperHalfSpace,
      ∀ᶠ q in 𝓝 p, dev' q = k (dev q) := fun p => by
    obtain ⟨φ, hφ, hp⟩ := hcov (π p)
    obtain ⟨g, hg⟩ := hdev φ hφ p hp
    obtain ⟨g', hg'⟩ := hdev' φ hφ p hp
    refine ⟨g' * g⁻¹, ?_⟩
    filter_upwards [hg, hg'] with q h h'
    rw [h, h', IsometryEquiv.mul_apply, IsometryEquiv.inv_apply_self]
  choose k hk using hloc
  -- the isometry is locally constant, hence constant
  have hconst : IsLocallyConstant k := by
    refine (IsLocallyConstant.iff_eventually_eq k).2 fun p => ?_
    filter_upwards [eventually_eventually_nhds.2 (hk p)] with q hq
    refine eq_of_eventually_apply_dev_eq hπ hcov hdev (p := q) ?_
    filter_upwards [hq, hk q] with r h h'
    rw [← h, h']
  refine ⟨k p₀, fun p => ?_⟩
  rw [← hconst.apply_eq_of_preconnectedSpace p p₀]
  exact (hk p).self_of_nhds

/-- **Holonomy of a developing map.** Let a group `Γ` act on a connected space `E` so that
`π : E → X` is the quotient covering map, and let `dev : E → H³` be a developing map for an atlas
of `X`. Then there is a homomorphism `hol` from `Γ` to the isometry group of hyperbolic 3-space
with `dev (γ • p) = hol γ (dev p)`. -/
theorem exists_hol_of_dev {Γ : Type*} [Group Γ] [MulAction Γ E] [ConnectedSpace E]
    (hπ : IsQuotientCoveringMap π Γ) {atlas : Set (OpenPartialHomeomorph X UpperHalfSpace)}
    (hcov : ∀ x, ∃ φ ∈ atlas, x ∈ φ.source) {dev : E → UpperHalfSpace}
    (hdev : ∀ φ ∈ atlas, ∀ p : E, π p ∈ φ.source →
      ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ᶠ q in 𝓝 p, dev q = g (φ (π q))) :
    ∃ hol : Γ →* (UpperHalfSpace ≃ᵢ UpperHalfSpace), ∀ (γ : Γ) (p : E),
      dev (γ • p) = hol γ (dev p) := by
  have hloc : IsLocalHomeomorph π := hπ.isCoveringMap.isLocalHomeomorph
  have hsmul : ∀ γ : Γ, Continuous fun p : E => γ • p := hπ.continuous_const_smul
  -- the translate of the developing map by `γ` is a developing map
  have hdevγ : ∀ γ : Γ, ∀ φ ∈ atlas, ∀ p : E, π p ∈ φ.source →
      ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ᶠ q in 𝓝 p, dev (γ • q) = g (φ (π q)) := by
    intro γ φ hφ p hp
    obtain ⟨g, hg⟩ := hdev φ hφ (γ • p) (by rwa [hπ.map_smul])
    refine ⟨g, ?_⟩
    filter_upwards [(hsmul γ).continuousAt.eventually hg] with q hq
    rw [hq, hπ.map_smul]
  have hex : ∀ γ : Γ, ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ p, dev (γ • p) = g (dev p) :=
    fun γ => exists_isometry_forall_dev_eq hloc hcov hdev (hdevγ γ)
  choose hol hhol using hex
  refine ⟨⟨⟨hol, ?_⟩, fun γ γ' => ?_⟩, hhol⟩
  · refine eq_of_forall_apply_dev_eq hloc hcov hdev fun p => ?_
    rw [← hhol, one_smul]
    rfl
  · refine eq_of_forall_apply_dev_eq hloc hcov hdev fun p => ?_
    rw [← hhol, mul_smul, hhol, hhol]
    rfl

end Hyperbolic
