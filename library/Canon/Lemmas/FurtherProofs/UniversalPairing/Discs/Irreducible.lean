/-
Irreducible manifolds, cut along a properly embedded disc.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Discs.DiscCut
import Canon.Lemmas.TopManifold.Boundary
import Canon.Manifold3.Irreducible
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Cutting irreducible manifolds along discs

An irreducible manifold bounded by a surface stays irreducible when it is cut along a properly
embedded disc and completed: a sphere of the result misses the new boundary points, so it bounds a
ball in the old manifold, and the disc, which meets the boundary, is outside this ball.  If every
component of the manifold meets its boundary then so does every component of the result.

## Main results

* `UniversalPairing.IsDiscCut.isIrreducible`
* `UniversalPairing.IsDiscCut.exists_mem_connectedComponent`
-/

open Set Metric Function Topology Manifold BordismB TopManifold
open scoped Manifold ContDiff

noncomputable section

namespace UniversalPairing

/-- The sphere times the line is an open subset of space. -/
theorem exists_isOpenEmbedding_sphere_prod :
    ∃ φ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → EuclideanSpace ℝ (Fin 3),
      IsOpenEmbedding φ :=
  ⟨_, isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp
    (((Homeomorph.refl _).prodCongr Real.expOrderIso.toHomeomorph).trans
      (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3))).symm).isOpenEmbedding⟩

/-- The interior of a ball in a three-manifold contains no boundary points. -/
theorem disjoint_boundary_of_isEmbedding {M : Type*} [TopologicalSpace M]
    {g : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → M} (hg : IsEmbedding g)
    (hgo : IsOpen (g '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1})) :
    Disjoint (g '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}) (boundary 3 M) := by
  let ι : ball (0 : EuclideanSpace ℝ (Fin 3)) 1 → closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    inclusion ball_subset_closedBall
  have hr : range (g ∘ ι) = g '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1} := by
    rw [range_comp, range_inclusion]
    congr 1
    ext x
    exact mem_ball_zero_iff
  have hφ : IsOpenEmbedding (g ∘ ι) :=
    ⟨hg.comp (IsEmbedding.inclusion ball_subset_closedBall), hr ▸ hgo⟩
  rw [← hr]
  refine disjoint_left.2 ?_
  rintro _ ⟨x, rfl⟩ hx
  rw [mem_boundary_iff_of_isOpenEmbedding hφ,
    ← mem_boundary_iff_of_isOpenEmbedding isOpen_ball.isOpenEmbedding_subtypeVal,
    boundary_eq_empty_of_chartedSpace] at hx
  exact hx

variable {S S' : ClosedOrientedManifold 2} {A : SigmaManifold S} {A' : SigmaManifold S'}
  {k : Circle × ℝ → S.carrier} {d : Disc × ℝ → A.carrier}
  {i : EuclideanSpace ℝ (Fin 2) ⊕ EuclideanSpace ℝ (Fin 2) → S'.carrier}
  {e : S.carrier → S'.carrier} {j : EuclideanHalfSpace 3 ⊕ EuclideanHalfSpace 3 → A'.carrier}
  {f : A.carrier → A'.carrier}

/-- The boundary of a manifold bounded by a surface. -/
theorem boundary_eq_range (A : SigmaManifold S) : boundary 3 A.carrier = range A.boundaryMap := by
  rw [A.isBoundary_boundaryMap.2.2.1, boundary_eq_modelBoundary]

namespace IsThickDisc

variable (h : IsThickDisc A k d)
include h

/-- The middle disc is compact. -/
theorem isCompact : IsCompact (d '' {q | q.2 = 0}) := by
  have : {q : Disc × ℝ | q.2 = 0} = univ ×ˢ {0} := by ext; simp
  rw [this]
  exact (isCompact_univ.prod isCompact_singleton).image h.isOpenEmbedding.continuous

/-- The middle disc is connected. -/
theorem isPreconnected : IsPreconnected (d '' {q | q.2 = 0}) := by
  have : {q : Disc × ℝ | q.2 = 0} = univ ×ˢ {0} := by ext; simp
  have : PreconnectedSpace Disc := Subtype.preconnectedSpace (convex_closedBall 0 1).isPreconnected
  rw [‹{q : Disc × ℝ | q.2 = 0} = _›]
  exact (isPreconnected_univ.prod isPreconnected_singleton).image _
    h.isOpenEmbedding.continuous.continuousOn

/-- The middle disc meets the boundary. -/
theorem apply_mem_boundary (u : Circle) (t : ℝ) : d (rimPoint u, t) ∈ boundary 3 A.carrier := by
  rw [h.apply_rimPoint, boundary_eq_range]
  exact ⟨_, rfl⟩

end IsThickDisc

namespace IsDiscCut

variable (h : IsDiscCut A A' k d i e j f)
include h

/-- The new points are boundary points. -/
theorem apply_mem_boundary {z : EuclideanHalfSpace 3 ⊕ EuclideanHalfSpace 3} (hz : z ∈ centres 0) :
    j z ∈ boundary 3 A'.carrier := by
  obtain ⟨b, x, rfl⟩ := exists_onSide z
  rw [onSide_mem_centres_iff] at hz
  have h0 : floor 0 = (0 : EuclideanHalfSpace 3) := by
    ext t
    fin_cases t <;> rfl
  rw [hz, ← h0, ← h.boundaryMap_onSide, boundary_eq_range]
  exact ⟨_, rfl⟩

/-- A subset of the result without boundary points comes from the complement of the cut. -/
theorem subset_image {V : Set A'.carrier} (hV : Disjoint V (boundary 3 A'.carrier)) :
    V ⊆ f '' (d '' {q | q.2 = 0})ᶜ := by
  rw [h.isCapped.image_compl]
  rintro y hy ⟨z, hz, rfl⟩
  exact disjoint_left.1 hV hy (h.apply_mem_boundary hz)

/-- **Cutting along a disc keeps a manifold irreducible.** -/
theorem isIrreducible (hA : Manifold3.IsIrreducible A.carrier) :
    Manifold3.IsIrreducible A'.carrier := by
  intro c hc
  have hK : IsClosed (d '' {q | q.2 = 0}) := h.isThickDisc.isCompact.isClosed
  have hf := h.isCapped.isOpenEmbedding hK
  -- the sphere with its collar comes from the complement of the disc
  have hcb : Disjoint (range c) (boundary 3 A'.carrier) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨q, rfl⟩ hq
    obtain ⟨φ, hφ⟩ := exists_isOpenEmbedding_sphere_prod
    rw [mem_boundary_iff_of_isOpenEmbedding hc, ← mem_boundary_iff_of_isOpenEmbedding hφ,
      boundary_eq_empty_of_chartedSpace] at hq
    exact hq
  have hcf : range c ⊆ range ((d '' {q | q.2 = 0})ᶜ.domRestrict f) := by
    rw [range_domRestrict]
    exact h.subset_image hcb
  choose c' hc' using fun q => hcf ⟨q, rfl⟩
  have hce : IsOpenEmbedding c' := by
    refine IsOpenEmbedding.of_comp _ hf ?_
    convert hc using 1
    exact funext hc'
  -- it bounds a ball of the old manifold
  obtain ⟨g, hg, hgo, hgs⟩ :=
    hA (fun q => c' q) (hK.isOpen_compl.isOpenEmbedding_subtypeVal.comp hce)
  -- the ball misses the disc
  have hball := disjoint_boundary_of_isEmbedding hg hgo
  have hcover : d '' {q | q.2 = 0} ⊆
      (range g)ᶜ ∪ g '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1} := by
    intro y hy
    by_contra hn
    rw [mem_union, not_or, mem_compl_iff, not_not] at hn
    obtain ⟨⟨x, rfl⟩, hx⟩ := hn
    have hx1 : ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 :=
      (mem_closedBall_zero_iff.1 x.2).antisymm (not_lt.1 fun h => hx ⟨x, h, rfl⟩)
    obtain ⟨v, hv⟩ := hgs.subset ⟨x, hx1, rfl⟩
    have hv' : (c' (v, 0) : A.carrier) = g x := hv
    exact (c' (v, 0)).2 (hv'.symm ▸ hy)
  have hoff : d '' {q | q.2 = 0} ⊆ (range g)ᶜ := by
    refine h.isThickDisc.isPreconnected.subset_left_of_subset_union
      (isCompact_range hg.continuous).isClosed.isOpen_compl hgo ?_ hcover ?_
    · exact disjoint_left.2 fun y hy ⟨x, _, hx⟩ => hy ⟨x, hx⟩
    · have hy : d (rimPoint 1, 0) ∈ d '' {q | q.2 = 0} := ⟨_, rfl, rfl⟩
      exact ⟨_, hy, (hcover hy).resolve_right fun h' =>
        disjoint_left.1 hball h' (h.isThickDisc.apply_mem_boundary 1 0)⟩
  let g' : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → ↥(d '' {q | q.2 = 0})ᶜ :=
    fun x => ⟨g x, fun hx => hoff hx ⟨x, rfl⟩⟩
  have hg' : IsEmbedding g' := .of_comp (hg.continuous.subtype_mk _) continuous_subtype_val hg
  refine ⟨fun x => f (g x), hf.isEmbedding.comp hg', ?_, ?_⟩
  · convert hf.isOpenMap _ (hgo.preimage continuous_subtype_val) using 1
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨g' x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, hxy⟩, rfl⟩
      exact ⟨x, hx, congrArg f hxy⟩
  · have := congrArg (f '' ·) hgs
    simp only [image_image, ← range_comp] at this
    rw [this]
    exact congrArg range (funext fun v => hc' (v, 0))

/-- If every component of the manifold meets the surface then so does every component of the
result. -/
theorem exists_mem_connectedComponent (hA : ∀ x, ∃ p, A.boundaryMap p ∈ connectedComponent x)
    (y : A'.carrier) : ∃ p, A'.boundaryMap p ∈ connectedComponent y := by
  by_cases hy : Disjoint (connectedComponent y) (boundary 3 A'.carrier)
  · have hK : IsClosed (d '' {q | q.2 = 0}) := h.isThickDisc.isCompact.isClosed
    have hf := h.isCapped.isOpenEmbedding hK
    have hsub : connectedComponent y ⊆ range ((d '' {q | q.2 = 0})ᶜ.domRestrict f) := by
      rw [range_domRestrict]
      exact h.subset_image hy
    obtain ⟨x, hx⟩ := hsub mem_connectedComponent
    have : LocallyConnectedSpace A'.carrier :=
      ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) A'.carrier
    have hC : IsClopen (Subtype.val '' ((d '' {q | q.2 = 0})ᶜ.domRestrict f ⁻¹'
        connectedComponent y) : Set A.carrier) :=
      ⟨((hf.isInducing.isCompact_preimage' isClosed_connectedComponent.isCompact hsub).image
          continuous_subtype_val).isClosed,
        hK.isOpen_compl.isOpenEmbedding_subtypeVal.isOpenMap _
          (isOpen_connectedComponent.preimage hf.continuous)⟩
    obtain ⟨p, hp⟩ := hA x
    obtain ⟨z, hz, hzp⟩ := hC.connectedComponent_subset ⟨x, hx ▸ mem_connectedComponent, rfl⟩ hp
    have hpK : p ∉ k '' {q | q.2 = 0} := by
      rintro ⟨q, hq, rfl⟩
      refine z.2 ⟨(rimPoint q.1, q.2), hq, ?_⟩
      rw [hzp, h.isThickDisc.apply_rimPoint]
    have hz' : f z ∈ connectedComponent y := hz
    rw [hzp, h.apply_boundaryMap p hpK] at hz'
    exact ⟨_, hz'⟩
  · obtain ⟨z, hz, hzb⟩ := not_disjoint_iff.1 hy
    rw [boundary_eq_range] at hzb
    obtain ⟨p, rfl⟩ := hzb
    exact ⟨p, hz⟩

end IsDiscCut

end UniversalPairing
