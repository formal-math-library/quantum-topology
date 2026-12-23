/-
Developing maps and holonomy of spaces with half-space charts.
-/
import Canon.Lemmas.Covering.Continuation
import Canon.Lemmas.GeodesicBoundary.CoverExists
import Canon.Lemmas.Hyperbolic.AffineMatrix
import Canon.Lemmas.Links3.Covering.DeckGroup

/-!
# Developing maps and holonomy of spaces with half-space charts

Let `M` be covered by charts onto relatively open subsets of closed half-spaces of hyperbolic
3-space, any two of which differ near each common point by an isometry.  On a simply connected
covering `p : E → M` the charts can be continued to a developing map `dev : E → H³`, which is near
each point a chart after `p`, followed by an isometry.  Two developing maps differ by an isometry,
and the covering transformations act on a developing map through isometries, its holonomy.

* `ComparisonTheorems.GeodesicBoundary.IsDeveloping`: developing maps.
* `ComparisonTheorems.GeodesicBoundary.exists_isDeveloping`: existence.
* `ComparisonTheorems.GeodesicBoundary.IsDeveloping.exists_isometry`: uniqueness.
* `ComparisonTheorems.GeodesicBoundary.IsDeveloping.existsUnique_hol`: the holonomy.
-/

open Set Metric Filter Topology Hyperbolic Hyperbolic.UpperHalfSpace

namespace ComparisonTheorems.GeodesicBoundary

variable {M E : Type*} [TopologicalSpace M] [TopologicalSpace E] {p : E → M}
  {A : Set (PartialHomeomorph M UpperHalfSpace)}

/-- An isometry that fixes the values of a half-space chart near a point is the identity. -/
theorem IsSideChart.eq_one_of_eventually {φ : PartialHomeomorph M UpperHalfSpace}
    (h : IsSideChart φ) {x : M} (hx : x ∈ φ.source) {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hg : ∀ᶠ y in 𝓝 x, g (φ y) = φ y) : g = 1 := by
  obtain ⟨hopen, V, k, hV, ht⟩ := h
  have h1 : φ.symm ⁻¹' {y | g (φ y) = φ y} ∈ 𝓝[φ.target] (φ x) := by
    refine φ.continuousOn_symm (φ x) (φ.map_source hx) ?_
    rw [φ.left_inv hx]
    exact hg
  obtain ⟨r₁, hr₁, hsub₁⟩ := Metric.mem_nhdsWithin_iff.1 h1
  have hxt : φ x ∈ V ∩ k '' side := ht ▸ φ.map_source hx
  obtain ⟨r₂, hr₂, hsub₂⟩ := Metric.isOpen_iff.1 hV (φ x) hxt.1
  have hfix : ∀ y ∈ k '' side ∩ ball (φ x) (min r₁ r₂), g y = y := fun y hy => by
    have hyt : y ∈ φ.target := by
      rw [ht]
      exact ⟨hsub₂ (ball_subset_ball (min_le_right _ _) hy.2), hy.1⟩
    have : g (φ (φ.symm y)) = φ (φ.symm y) :=
      hsub₁ ⟨ball_subset_ball (min_le_left _ _) hy.2, hyt⟩
    rwa [φ.right_inv hyt] at this
  exact eq_one_of_forall_mem_apply_eq_self isOpen_interior
    (interior_image_side_inter_ball_nonempty k hxt.2 (lt_min hr₁ hr₂))
    fun y hy => hfix y (interior_subset hy)

/-- The map `dev` on a space over `M` is a developing map of the charts in `A`: near each point it
is each of the charts after the projection, followed by an isometry. -/
def IsDeveloping (A : Set (PartialHomeomorph M UpperHalfSpace)) (p : E → M)
    (dev : E → UpperHalfSpace) : Prop :=
  ∀ φ ∈ A, ∀ e, p e ∈ φ.source → ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace,
    ∀ᶠ q in 𝓝 e, dev q = g (φ (p q))

/-- An isometry that fixes the values of a half-space chart after a local homeomorphism near a point
is the identity. -/
theorem eq_one_of_eventually_comp (hp : IsLocalHomeomorph p) (hA : ∀ φ ∈ A, IsSideChart φ) :
    ∀ φ : A, ∀ e ∈ p ⁻¹' φ.1.source, ∀ g : UpperHalfSpace ≃ᵢ UpperHalfSpace,
      (∀ᶠ q in 𝓝 e, g • φ.1 (p q) = φ.1 (p q)) → g = 1 := by
  intro φ e he g hg
  refine (hA φ.1 φ.2).eq_one_of_eventually he ?_
  rw [← hp.map_nhds_eq e, Filter.eventually_map]
  exact hg

/-- **Existence of developing maps** of half-space charts on a simply connected space. -/
theorem exists_isDeveloping [SimplyConnectedSpace E] (hp : IsLocalHomeomorph p)
    (hA : ∀ φ ∈ A, IsSideChart φ) (hcov : ∀ x, ∃ φ ∈ A, x ∈ φ.source)
    (hcompat : ∀ φ ∈ A, ∀ ψ ∈ A, ∀ x ∈ φ.source ∩ ψ.source,
      ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ᶠ y in 𝓝 x, ψ y = g (φ y)) :
    ∃ dev : E → UpperHalfSpace, IsDeveloping A p dev := by
  have := locallyPathConnectedSpace_of_isSideChart hA hcov
  have := hp.locallyPathConnectedSpace
  obtain ⟨dev, hdev⟩ := exists_forall_eventually_eq_smul (B := E) (Y := UpperHalfSpace)
    (G := UpperHalfSpace ≃ᵢ UpperHalfSpace) (ι := A) (U := fun φ => p ⁻¹' φ.1.source)
    (f := fun φ q => φ.1 (p q)) (fun φ => (hA φ.1 φ.2).1.preimage hp.continuous)
    (fun e => by
      obtain ⟨φ, h, he⟩ := hcov (p e)
      exact ⟨⟨φ, h⟩, he⟩)
    (fun φ ψ e he => by
      obtain ⟨g, hg⟩ := hcompat φ.1 φ.2 ψ.1 ψ.2 (p e) he
      exact ⟨g, hp.continuous.continuousAt.eventually hg⟩)
    (eq_one_of_eventually_comp hp hA)
  exact ⟨dev, fun φ hφ e he => hdev ⟨φ, hφ⟩ e he⟩

namespace IsDeveloping

variable {dev dev' : E → UpperHalfSpace}

/-- An isometry is determined by its values on those of a developing map near a point. -/
theorem eq_of_eventually (h : IsDeveloping A p dev) (hp : IsLocalHomeomorph p)
    (hA : ∀ φ ∈ A, IsSideChart φ) (hcov : ∀ x, ∃ φ ∈ A, x ∈ φ.source)
    {k k' : UpperHalfSpace ≃ᵢ UpperHalfSpace} {e : E}
    (hk : ∀ᶠ q in 𝓝 e, k (dev q) = k' (dev q)) : k = k' :=
  eq_of_eventually_smul_eq_smul (B := E) (Y := UpperHalfSpace)
    (G := UpperHalfSpace ≃ᵢ UpperHalfSpace) (ι := A) (U := fun φ => p ⁻¹' φ.1.source)
    (f := fun φ q => φ.1 (p q)) (fun e => by
      obtain ⟨φ, h, he⟩ := hcov (p e)
      exact ⟨⟨φ, h⟩, he⟩) (eq_one_of_eventually_comp hp hA) (fun φ e he => h φ.1 φ.2 e he) hk

/-- **Uniqueness of developing maps.** Two developing maps on a connected space differ by an
isometry. -/
theorem exists_isometry [PreconnectedSpace E] (h : IsDeveloping A p dev)
    (h' : IsDeveloping A p dev') (hp : IsLocalHomeomorph p) (hA : ∀ φ ∈ A, IsSideChart φ)
    (hcov : ∀ x, ∃ φ ∈ A, x ∈ φ.source) :
    ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ e, dev' e = g (dev e) :=
  exists_forall_eq_smul_of_eventually_eq_smul (B := E) (Y := UpperHalfSpace)
    (G := UpperHalfSpace ≃ᵢ UpperHalfSpace) (ι := A) (U := fun φ => p ⁻¹' φ.1.source)
    (f := fun φ q => φ.1 (p q)) (fun e => by
      obtain ⟨φ, h, he⟩ := hcov (p e)
      exact ⟨⟨φ, h⟩, he⟩) (eq_one_of_eventually_comp hp hA) (fun φ e he => h φ.1 φ.2 e he)
    (fun φ e he => h' φ.1 φ.2 e he)

/-- A developing map after a covering transformation is a developing map. -/
theorem comp_deck (h : IsDeveloping A p dev) (T : deckTransformations p) :
    IsDeveloping A p fun e => dev ((T : E ≃ₜ E) e) := by
  have hT : ∀ e, p ((T : E ≃ₜ E) e) = p e := congrFun T.2
  intro φ hφ e he
  obtain ⟨g, hg⟩ := h φ hφ ((T : E ≃ₜ E) e) (by rwa [hT])
  refine ⟨g, ((T : E ≃ₜ E).continuous.continuousAt.eventually hg).mono fun q hq => ?_⟩
  exact hq.trans (by rw [hT])

/-- **The holonomy.** The covering transformations act on a developing map through isometries, by
exactly one homomorphism. -/
theorem existsUnique_hol [ConnectedSpace E] (h : IsDeveloping A p dev) (hp : IsLocalHomeomorph p)
    (hA : ∀ φ ∈ A, IsSideChart φ) (hcov : ∀ x, ∃ φ ∈ A, x ∈ φ.source) :
    ∃! hol : deckTransformations p →* (UpperHalfSpace ≃ᵢ UpperHalfSpace),
      ∀ (T : deckTransformations p) (e : E), dev ((T : E ≃ₜ E) e) = hol T (dev e) := by
  obtain ⟨e₀⟩ := (inferInstance : Nonempty E)
  have huniq : ∀ {k k' : UpperHalfSpace ≃ᵢ UpperHalfSpace}, (∀ e, k (dev e) = k' (dev e)) →
      k = k' := fun hk => h.eq_of_eventually hp hA hcov (e := e₀) (Eventually.of_forall hk)
  choose hol hhol using fun T : deckTransformations p =>
    h.exists_isometry (h.comp_deck T) hp hA hcov
  refine ⟨⟨⟨hol, huniq fun e => (hhol 1 e).symm⟩, fun T T' => huniq fun e => ?_⟩, hhol,
    fun hol' hhol' => MonoidHom.ext fun T => huniq fun e => (hhol' T e).symm.trans (hhol T e)⟩
  rw [← hhol (T * T') e, IsometryEquiv.mul_apply, ← hhol T' e, ← hhol T]
  rfl

end IsDeveloping

/-- The universal covering of a connected space with half-space charts is the quotient by its group
of covering transformations. -/
theorem isQuotientCoveringMap_deck [ConnectedSpace M] [SimplyConnectedSpace E]
    (hp : IsCoveringMap p) (hA : ∀ φ ∈ A, IsSideChart φ) (hcov : ∀ x, ∃ φ ∈ A, x ∈ φ.source) :
    IsQuotientCoveringMap p (deckTransformations p) := by
  have := locallyPathConnectedSpace_of_isSideChart hA hcov
  have := hp.isLocalHomeomorph.locallyPathConnectedSpace
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  refine Published3.isQuotientCoveringMap_deck ⟨hp, fun e e' h => ?_⟩
    hp.surjective_of_pathConnectedSpace
  obtain ⟨f, hf, hfe⟩ := hp.exists_homeomorph_of_simplyConnected hp e e' h
  exact ⟨f, hf, hfe⟩

end ComparisonTheorems.GeodesicBoundary
