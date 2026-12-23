/-
The half-space atlas of a covering space.
-/
import Canon.Lemmas.GeodesicBoundary.CoverComplete
import Canon.Lemmas.GeodesicBoundary.CoverExists
import Canon.Lemmas.GeodesicBoundary.PathMetric

/-!
# Half-space atlases of covering spaces

Let `A` be an atlas of `M` by charts onto relatively open subsets of closed half-spaces of
hyperbolic 3-space, and `p : E → M` a local homeomorphism.  Then `E` has such an atlas, whose charts
are near each point charts of `A` after `p`, followed by an isometry.

* `ComparisonTheorems.GeodesicBoundary.liftAtlas A p`: the atlas of `E`.
* `ComparisonTheorems.GeodesicBoundary.IsHalfSpaceAtlas.liftAtlas`: it is a half-space atlas.
* `ComparisonTheorems.GeodesicBoundary.IsPathDistance.apply_le`: `p` does not increase path distances.
* `ComparisonTheorems.GeodesicBoundary.IsPathDistance.completeSpace_of_isCoveringMap`: a covering space of
  a complete space is complete.
-/

open Set Filter Topology Hyperbolic Metric
open scoped ENNReal

namespace ComparisonTheorems.GeodesicBoundary

variable {M E : Type*} [TopologicalSpace M] {A : Set (PartialHomeomorph M UpperHalfSpace)}

/-- The charts of a half-space atlas are charts onto open pieces of half-spaces. -/
theorem IsHalfSpaceAtlas.isSideChart (hA : IsHalfSpaceAtlas A) : ∀ φ ∈ A, IsSideChart φ :=
  fun φ hφ => ⟨hA.isOpen_source φ hφ, by
    obtain ⟨k, V, hV, h⟩ := hA.exists_target_eq φ hφ
    exact ⟨V, k, hV, h⟩⟩

section Topology

variable [TopologicalSpace E]

/-- The charts of the space `E` over `M` that belong to the atlas `A` of `M`: the charts onto
relatively open subsets of closed half-spaces that are, near each point, each of the charts of `A`
after the projection, followed by an isometry. -/
def liftAtlas (A : Set (PartialHomeomorph M UpperHalfSpace)) (p : E → M) :
    Set (PartialHomeomorph E UpperHalfSpace) :=
  {ψ | IsSideChart ψ ∧ ∀ φ ∈ A, ∀ e ∈ ψ.source, p e ∈ φ.source →
    ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ᶠ q in 𝓝 e, ψ q = g (φ (p q))}

variable {p : E → M}

/-- Each chart of `M` after a local homeomorphism is a chart near a given point. -/
theorem IsHalfSpaceAtlas.exists_mem_liftAtlas (hA : IsHalfSpaceAtlas A) (hp : IsLocalHomeomorph p)
    {φ : PartialHomeomorph M UpperHalfSpace} (hφ : φ ∈ A) {e : E} (he : p e ∈ φ.source) :
    ∃ ψ ∈ liftAtlas A p, e ∈ ψ.source ∧ ∀ q ∈ ψ.source, p q ∈ φ.source ∧ ψ q = φ (p q) := by
  obtain ⟨f, hef, rfl⟩ := hp e
  obtain ⟨k, V, hV, hφt⟩ := hA.exists_target_eq φ hφ
  have hφo := hA.isOpen_source φ hφ
  -- the image of the new chart is open in the image of `φ`
  obtain ⟨O, hO, hOf⟩ := (continuousOn_iff'.1 φ.continuousOn_symm) f.target f.open_target
  let ψ : PartialHomeomorph E UpperHalfSpace :=
    { toPartialEquiv := f.toPartialEquiv.trans φ.toPartialEquiv
      continuousOn_toFun := φ.continuousOn.comp (f.continuousOn.mono inter_subset_left)
        fun q hq => hq.2
      continuousOn_invFun := f.continuousOn_symm.comp (φ.continuousOn_symm.mono inter_subset_left)
        fun q hq => hq.2 }
  have hψo : IsOpen ψ.source := f.continuousOn.isOpen_inter_preimage f.open_source hφo
  refine ⟨ψ, ⟨⟨hψo, O ∩ V, k, hO.inter hV, ?_⟩, fun φ' hφ' q hq hq' => ?_⟩, ⟨hef, he⟩,
    fun q hq => ⟨hq.2, rfl⟩⟩
  · calc φ.target ∩ φ.symm ⁻¹' f.target = φ.symm ⁻¹' f.target ∩ φ.target := inter_comm _ _
      _ = O ∩ φ.target := hOf
      _ = O ∩ V ∩ k '' side := by rw [hφt, inter_assoc]
  · obtain ⟨g, hg⟩ := hA.transition φ' hφ' φ hφ (f q) ⟨hq', hq.2⟩
    exact ⟨g, (f.continuousAt hq.1).eventually hg⟩

/-- **The atlas of a space over `M`** is a half-space atlas. -/
theorem IsHalfSpaceAtlas.liftAtlas (hA : IsHalfSpaceAtlas A) (hp : IsLocalHomeomorph p) :
    IsHalfSpaceAtlas (liftAtlas A p) where
  isOpen_source ψ hψ := hψ.1.1
  exists_target_eq ψ hψ := by
    obtain ⟨V, k, hV, h⟩ := hψ.1.2
    exact ⟨k, V, hV, h⟩
  exists_mem_source e := by
    obtain ⟨φ, hφ, he⟩ := hA.exists_mem_source (p e)
    obtain ⟨ψ, hψ, heψ, -⟩ := hA.exists_mem_liftAtlas hp hφ he
    exact ⟨ψ, hψ, heψ⟩
  transition ψ hψ ψ' hψ' e he := by
    obtain ⟨φ, hφ, hφe⟩ := hA.exists_mem_source (p e)
    obtain ⟨g, hg⟩ := hψ.2 φ hφ e he.1 hφe
    obtain ⟨g', hg'⟩ := hψ'.2 φ hφ e he.2 hφe
    refine ⟨g.symm.trans g', ?_⟩
    filter_upwards [hg, hg'] with q hq hq'
    rw [hq, hq']
    exact congrArg (fun x => g' x) (g.symm_apply_apply _).symm

/-- **The projection does not increase path distances.** -/
theorem IsPathDistance.apply_le (hA : IsHalfSpaceAtlas A) (hp : Continuous p) {d : M → M → ℝ≥0∞}
    {d' : E → E → ℝ≥0∞} (hd : IsPathDistance A d) (hd' : IsPathDistance (liftAtlas A p) d')
    (x y : E) : d (p x) (p y) ≤ d' x y := by
  refine hd'.greatest (fun x y => d (p x) (p y)) (fun _ _ _ => hd.triangle _ _ _)
    (fun ψ hψ e he => ?_) x y
  obtain ⟨φ, hφ, hφe⟩ := hA.exists_mem_source (p e)
  obtain ⟨g, hg⟩ := hψ.2 φ hφ e he hφe
  obtain ⟨W, hW, hle⟩ := hd.isLocallyLE φ hφ (p e) hφe
  refine ⟨_, inter_mem hg (hp.continuousAt.preimage_mem_nhds hW), fun y hy z hz => ?_⟩
  rw [show ψ y = _ from hy.1, show ψ z = _ from hz.1, g.edist_eq]
  exact hle _ hy.2 _ hz.2

end Topology

/-- **A covering space of a complete space is complete** for the path distance. -/
theorem IsPathDistance.completeSpace_of_isCoveringMap {M E : Type*} [MetricSpace M] [MetricSpace E]
    [CompleteSpace M] {A : Set (PartialHomeomorph M UpperHalfSpace)} {p : E → M}
    (hA : IsHalfSpaceAtlas A) (hp : IsCoveringMap p)
    (hd : IsPathDistance A fun x y => edist x y)
    (hd' : IsPathDistance (GeodesicBoundary.liftAtlas A p) fun x y => edist x y) :
    CompleteSpace E := by
  refine GeodesicBoundary.completeSpace_of_isCoveringMap hp (fun x y => ?_) fun x y r hr => ?_
  · have h := hd.apply_le hA hp.continuous hd' x y
    rwa [edist_dist, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at h
  · obtain ⟨γ, hγ⟩ := hd'.exists_path_mem_ball (hA.liftAtlas hp.isLocalHomeomorph) hr
    exact ⟨γ, fun t => by
      rw [dist_comm]
      exact hγ t⟩

end ComparisonTheorems.GeodesicBoundary
