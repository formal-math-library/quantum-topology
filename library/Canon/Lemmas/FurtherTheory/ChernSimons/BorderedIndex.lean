/-
Relative fundamental cycles of bordered fields.
-/
import Canon.ChernSimons.Classical.BorderedField
import Canon.ChernSimons.Classical.Line
import Canon.Lemmas.ChernSimons.BorderedFieldCut
import Canon.Lemmas.ChernSimons.BorderedMaps
import Canon.Lemmas.ChernSimons.SumCycles
import Canon.Lemmas.ChernSimons.SurfaceModel
import Canon.Lemmas.Manifold.LocalCyclePush

/-!
# Relative fundamental cycles of bordered fields

An index of a bordered field is a smooth fundamental cycle of the surface whose boundary is the
image of a smooth fundamental cycle of the boundary circles. Indices exist and any two differ by
a boundary and a chain of the circles.

## Main results

* `ChernSimons.BorderedField.nonempty_index`
* `ChernSimons.BorderedField.exists_relation`
-/

open Bundle MulOpposite Manifold AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M N : Type} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]

/-- The push-forward of smooth chains by an injective map is injective. -/
theorem pushChain_injective {f : M → N} (hf : ContMDiff I J ∞ f) (hinj : Function.Injective f)
    (k : ℕ) : Function.Injective (pushChain hf k) :=
  Finsupp.mapDomain_injective fun _ _ h => Subtype.ext (funext fun x =>
    hinj (congrFun (congrArg Subtype.val h) x))

end Manifold

namespace ChernSimons.BorderedField

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  (W : BorderedField I G)

/-- Relative fundamental cycles of a bordered field. -/
structure Index where
  /-- The cycle of the surface. -/
  surface : SmoothFundamentalCycle W.orientation 2
  /-- The cycle of the circles. -/
  boundary : SmoothFundamentalCycle W.circles.orientation 1
  /-- The boundary of the first is the image of the second. -/
  chainBoundary_surface :
    chainBoundary 1 surface.chain = pushChain W.contMDiff_incl 1 boundary.chain

/-- The surface of a bordered field is second countable. -/
theorem secondCountableTopology_carrier : SecondCountableTopology W.carrier :=
  haveI : SecondCountableTopology W.HY := W.IY.isClosedEmbedding.isEmbedding.secondCountableTopology
  ChartedSpace.secondCountable_of_sigmaCompact W.HY W.carrier

/-- Every fundamental cycle of the circles is the boundary part of an index. -/
theorem exists_index (z : SmoothFundamentalCycle W.circles.orientation 1) :
    ∃ i : W.Index, i.boundary = z := by
  obtain ⟨y, hy⟩ :=
    SmoothFundamentalCycle.exists_chainBoundary_eq_push_curve_of_finrank W.contMDiff_incl
      W.isBoundary z
  exact ⟨⟨y, z, hy⟩, rfl⟩

/-- Indices exist. -/
theorem nonempty_index : Nonempty W.Index := by
  obtain ⟨z⟩ := SmoothFundamentalCycle.nonempty_curve W.circles.orientation
  obtain ⟨i, -⟩ := W.exists_index z
  exact ⟨i⟩

/-- Smooth three-cycles of the surface bound. -/
theorem exists_chainBoundary_eq_three (u : SmoothSimplex W.IY W.carrier 3 →₀ ℤ)
    (hu : chainBoundary 2 u = 0) : ∃ v, chainBoundary 3 v = u :=
  exists_chainBoundary_eq_bordered_three_of_finrank W.contMDiff_incl W.isBoundary u hu

/-- Two indices differ by a boundary and a chain of the circles. -/
theorem exists_relation (i i' : W.Index) :
    ∃ (w : SmoothSimplex W.IY W.carrier 3 →₀ ℤ) (v : SmoothSimplex (𝓡 1) W.circles.carrier 2 →₀ ℤ),
      chainBoundary 2 w + pushChain W.contMDiff_incl 2 v = i'.surface.chain - i.surface.chain ∧
        chainBoundary 1 v = i'.boundary.chain - i.boundary.chain := by
  obtain ⟨v, hv⟩ := i.boundary.exists_chainBoundary_eq_sub_curve i'.boundary
  obtain ⟨w, hw⟩ :=
    SmoothFundamentalCycle.exists_chainBoundary_eq_relative_curve_of_finrank W.contMDiff_incl
      W.isBoundary hv i.chainBoundary_surface i'.chainBoundary_surface
  exact ⟨w, v, by rw [hw]; abel, hv⟩

/-- The negative of an index is one of the field with the opposite orientations. -/
def Index.neg (i : W.Index) : W.reverse.Index where
  surface := ⟨-i.surface.chain, by
    rw [map_neg]; exact i.surface.isFundamentalCycle.neg_orientation⟩
  boundary := ⟨-i.boundary.chain, by
    rw [map_neg]; exact i.boundary.isFundamentalCycle.neg_orientation⟩
  chainBoundary_surface := by
    show chainBoundary 1 (-i.surface.chain) = pushChain W.contMDiff_incl 1 (-i.boundary.chain)
    rw [map_neg, map_neg, i.chainBoundary_surface]

/-- A boundary section is injective. -/
theorem boundarySection_injective : Function.Injective W.boundarySection := fun x y h =>
  W.isBoundary.2.1.injective (by rw [← W.proj_boundarySection, h, W.proj_boundarySection])

variable {W}

/-- A chain over a cycle of the circles that is a local cycle at each interior point is the
surface part of an index. -/
theorem exists_index_of_forall {y : SmoothSimplex W.IY W.carrier 2 →₀ ℤ}
    (z : SmoothFundamentalCycle W.circles.orientation 1)
    (hb : chainBoundary 1 y = pushChain W.contMDiff_incl 1 z.chain)
    (hloc : ∀ x, W.IY.IsInteriorPoint x →
      IsLocalCycleAt W.orientation (toSingularChain 2 y) x) :
    ∃ i : W.Index, i.surface.chain = y ∧ i.boundary.chain = z.chain := by
  refine ⟨⟨⟨y, isFundamentalCycle_iff.2 ⟨W.finrank_eq, ?_, hloc⟩⟩, z, hb⟩, rfl, rfl⟩
  rw [singularChainBoundary_toSingularChain, hb, toSingularChain_pushChain]
  exact singularChainPush_mem_singularChainsIn_of_forall 1 _
    (fun p => W.range_incl ▸ Set.mem_range_self p) _

/-- An isomorphism of bordered fields as a map of bordered fields. -/
@[reducible] def Iso.toHom {W' : BorderedField I G} (h : W'.Iso W) : W'.Hom W where
  base := h.base
  contMDiff_base := h.base.contMDiff
  injective_base := h.base.injective
  preserves := h.preserves
  map := h.map
  mem_connectionMaps := h.mem_connectionMaps
  proj_map := h.proj_map
  map_boundarySection x := by
    obtain ⟨y, hy⟩ := h.image_boundarySection.subset
      (Set.mem_image_of_mem h.map (Set.mem_range_self x))
    exact ⟨y, by rw [← W.proj_boundarySection, hy, h.proj_map, W'.proj_boundarySection], hy⟩

variable {W' : BorderedField I G} (h : W'.Hom W)

/-- A map of bordered fields takes boundary points to boundary points. -/
theorem Hom.base_mem_boundary {x : W'.carrier} (hx : x ∈ W'.IY.boundary W'.carrier) :
    h.base x ∈ W.IY.boundary W.carrier := by
  rw [← W'.range_incl] at hx
  obtain ⟨b, rfl⟩ := hx
  obtain ⟨b', hb', -⟩ := h.map_boundarySection b
  rw [← W.range_incl, ← hb']
  exact Set.mem_range_self b'

/-- The image of a fundamental cycle under a map of bordered fields is a local cycle at the
images of points over interior points. -/
theorem Hom.isLocalCycleAt_push (y : SmoothFundamentalCycle W'.orientation 2) {x : W'.carrier}
    (hx : W.IY.IsInteriorPoint (h.base x)) :
    IsLocalCycleAt W.orientation (toSingularChain 2 (pushChain h.contMDiff_base 2 y.chain))
      (h.base x) := by
  have : IsManifold W'.IY 1 W'.carrier := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold W.IY 1 W.carrier := IsManifold.of_le (n := ∞) (by simp)
  have hx' : W'.IY.IsInteriorPoint x :=
    (W'.IY.isInteriorPoint_or_isBoundaryPoint x).resolve_right fun hb =>
      Set.disjoint_left.1 (W.IY.disjoint_interior_boundary (M := W.carrier)) hx
        (h.base_mem_boundary hb)
  rw [toSingularChain_pushChain]
  exact IsLocalCycleAt.push W'.finrank_eq ⟨h.base, h.contMDiff_base.continuous⟩ hx' hx
    ((h.contMDiff_base x).mdifferentiableAt (by simp)) (h.preserves x)
    (fun _ e => h.injective_base e)
    ((isFundamentalCycle_iff.1 y.isFundamentalCycle).2.2 x hx')

end ChernSimons.BorderedField
