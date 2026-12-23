import Canon.Lemmas.Manifold.Subdomain
import Canon.Published2.RegularDomain.Basic

/-!
# Flattening charts of a subset and boundary slice charts

The library has two accounts of a subset `K` of a smooth manifold of dimension `n` that is itself a
manifold with boundary of dimension `n`.  One works with flattening charts, that is with local
homeomorphisms, smooth in both directions, that carry `K` to a half-space; it needs no closedness.
The other works with the boundary slice charts of a regular domain, which is a closed subset.

## Main results

* `Published2.Links.RegularDomain.sliceChartEquiv`: flattening charts are the same as boundary slice
  charts.
* `Published2.Links.RegularDomain.isRegularDomain_iff`: a regular domain is a closed subset with a
  flattening chart at each of its points.
* `Published2.Links.RegularDomain.chart_eqOnSource`: the two charts of `K` that come from one chart
  of the manifold agree.
* `Published2.Links.RegularDomain.maximalAtlas_eq`: the two smooth structures on `K` are the same.
-/

open Set Manifold
open scoped ContDiff Manifold

noncomputable section

namespace Published2.Links.RegularDomain

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] {K : Set M}

variable (n K) in
/-- A flattening chart of the subset `K`, a local homeomorphism that is smooth in both directions
and carries `K` to the half-space of non-negative first coordinate, is the same as a boundary slice
chart of `K` for the first coordinate in which no further coordinate has to vanish.  The underlying
chart of the manifold does not change. -/
def sliceChartEquiv : SubdomainChart n K ≃
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)) //
      Submanifold.IsBoundarySliceChart e K 0 ∅} where
  toFun c := ⟨c.toFlat, c.toFlat.mem_maximalAtlas_of_contMDiffOn c.contMDiffOn c.contMDiffOn_symm,
    notMem_empty _, fun x hx => by simpa using c.mem_iff x hx⟩
  invFun e := ⟨e.1, contMDiffOn_of_mem_maximalAtlas e.2.mem_maximalAtlas,
    contMDiffOn_symm_of_mem_maximalAtlas e.2.mem_maximalAtlas,
    fun x hx => by simpa using e.2.mem_iff x hx⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The equivalence between flattening charts and boundary slice charts keeps the chart. -/
theorem coe_sliceChartEquiv (c : SubdomainChart n K) : (sliceChartEquiv n K c).1 = c.toFlat := rfl

/-- A regular domain is a closed subset that has a flattening chart at each of its points. -/
theorem isRegularDomain_iff : IsRegularDomain n K ↔
    IsClosed K ∧ ∀ x : K, ∃ c : SubdomainChart n K, (x : M) ∈ c.toFlat.source := by
  refine and_congr_right fun _ => ⟨fun h x => ?_, fun h x hx => ?_⟩
  · obtain ⟨e, hx, he⟩ := h x x.2
    exact ⟨(sliceChartEquiv n K).symm ⟨e, he⟩, hx⟩
  · obtain ⟨c, hc⟩ := h ⟨x, hx⟩
    exact ⟨_, hc, (sliceChartEquiv n K c).2⟩

/-- The chart of `K` that a flattening chart gives and the half-space chart of `K` that the same
chart gives as a boundary slice chart agree: they have the same domain and the same values on it,
hence also the same range and the same inverse on it.  The points `p` and `x₀` of `K` are only the
values of the inverse maps outside the range. -/
theorem chart_eqOnSource (c : SubdomainChart n K) (p x₀ : K) :
    c.chart p ≈ IsRegularDomain.halfSpaceChart (sliceChartEquiv n K c).2 x₀ :=
  ⟨rfl, fun _ _ => rfl⟩

/-- Two atlases whose charts agree up to their values outside the domains are compatible with the
same charts. -/
private theorem maximalAtlas_subset {H X : Type*} [TopologicalSpace H] [TopologicalSpace X]
    (G : StructureGroupoid H) (C C' : ChartedSpace H X)
    (h : ∀ e ∈ C'.atlas, ∃ e' ∈ C.atlas, e ≈ e') :
    @StructureGroupoid.maximalAtlas H X _ _ C G ⊆ @StructureGroupoid.maximalAtlas H X _ _ C' G := by
  intro φ hφ e he
  obtain ⟨e', he', hee'⟩ := h e he
  exact ⟨G.mem_of_eqOnSource (hφ e' he').1 (φ.symm.eqOnSource_refl.trans' hee'),
    G.mem_of_eqOnSource (hφ e' he').2 (hee'.symm'.trans' φ.eqOnSource_refl)⟩

/-- The flattening charts and the boundary slice charts make a closed subset `K` the same smooth
manifold with boundary: both atlases have the same maximal atlas. -/
theorem maximalAtlas_eq (hK : IsClosed K)
    (h : ∀ x : K, ∃ c : SubdomainChart n K, (x : M) ∈ c.toFlat.source) :
    @IsManifold.maximalAtlas ℝ _ _ _ _ _ _ (𝓡∂ n) ∞ K _ (SubdomainChart.chartedSpace h) =
      @IsManifold.maximalAtlas ℝ _ _ _ _ _ _ (𝓡∂ n) ∞ K _
        (isRegularDomain_iff.2 ⟨hK, h⟩).chartedSpace := by
  refine (maximalAtlas_subset _ _ _ ?_).antisymm (maximalAtlas_subset _ _ _ ?_)
  · rintro _ ⟨e, he, x₀, rfl⟩
    exact ⟨_, ⟨(sliceChartEquiv n K).symm ⟨e, he⟩, x₀, rfl⟩,
      Setoid.symm (chart_eqOnSource ((sliceChartEquiv n K).symm ⟨e, he⟩) x₀ x₀)⟩
  · rintro _ ⟨c, p, rfl⟩
    exact ⟨_, ⟨_, (sliceChartEquiv n K c).2, p, rfl⟩, chart_eqOnSource c p p⟩

end Published2.Links.RegularDomain
