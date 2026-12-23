/-
Three-manifolds over a surface that are cut along tori, and the vertices of their trees.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Recognition.Proofs.VertexGroups
import Canon.Lemmas.FurtherProofs.UniversalPairing.Tori.Proofs.OuterCusps
import Canon.Lemmas.FurtherProofs.UniversalPairing.Tori.Proofs.SeifertVertex
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.Products
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.SurfaceVertices
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.VertexAssembly

/-!
# Three-manifolds over a surface, cut along tori

An irreducible three-manifold with incompressible boundary is cut along a least family of tori, and
arcs lead from a base point to the components of its boundary.  Each component belongs to a vertex
of the tree of the cut, a leaf or an outer piece.  All other vertices are lattice vertices, Seifert
vertices or Klein vertices, and two Klein vertices are not adjacent.

## Main definitions

* `UniversalPairing.IsTorusSide`: these manifolds.
* `UniversalPairing.IsTorusSide.tree`, `UniversalPairing.IsTorusSide.vertex`: the tree, and the
  vertices of the boundary components.
* `UniversalPairing.IsTorusSide.inner`: the vertices off the boundary that are no Klein vertices.

## Main results

* `UniversalPairing.IsTorusSide.mem_boundaryVertices_or`: the kinds of the vertices.
* `UniversalPairing.IsTorusSide.separatesEdges`: vertices with separated edges.
* `UniversalPairing.IsTorusSide.isCuspVertex`: the vertices at the boundary.
-/

noncomputable section

open Set Function Metric Topology MulAction BordismB FieldTheoryResults.UniversalPairing
open scoped Manifold ContDiff
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece TwoSidedCut)
open NormalSurfaces NormalSurfaces.TorusUniqueness
open LowDimensionalTopology.Chambers

namespace UniversalPairing

variable {S : BordismB.ClosedOrientedManifold 2} {A : SigmaManifold S} {C : TwoSidedCut A.carrier}
  {a : A.carrier} {ι : Type*} {s : ι → S.carrier} {g : ∀ k, Path a (boundaryInclusion A (s k))}

/-- An irreducible three-manifold over `S` with incompressible boundary and a group that is not
commutative, which is cut along a least family of tori, and arcs from a base point to all components
of its boundary. -/
structure IsTorusSide (C : TwoSidedCut A.carrier) (g : ∀ k, Path a (boundaryInclusion A (s k))) :
    Prop where
  isLeastCut : IsLeastCut C
  isIrreducible : Manifold3.IsIrreducible A.carrier
  exists_mem x : ∃ k, x ∈ connectedComponent (s k)
  injective k : Injective (FundamentalGroup.map (boundaryInclusion A) (s k))
  exists_not_commute : ∃ x y : FundamentalGroup A.carrier a, ¬ Commute x y

namespace IsTorusSide

variable (h : IsTorusSide C g)
include h

theorem range_subset_interior : range C.collar ⊆ (𝓡∂ 3).interior A.carrier :=
  h.isLeastCut.range_subset_interior

/-- The tree of the cut. -/
abbrev tree : SimpleGraph (Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)) :=
  torusTree C a (torusBoundary_subset_compl h.range_subset_interior)

/-- The vertex of a component of the boundary. -/
abbrev vertex (k : ι) : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier) :=
  boundaryVertex (cutSet_subset_compl C (h.isLeastCut.boundaryInclusion_mem (s k))) (g k)

/-- The vertices off the boundary that are not Klein vertices. -/
def inner : Set (Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)) :=
  {v | v ∉ boundaryVertices (FundamentalGroup A.carrier a) h.vertex ∧
    ¬ IsKleinVertex (FundamentalGroup A.carrier a) h.tree v}

/-- **The vertices at the boundary** are leaves, or they belong to pieces with a boundary component
that is not a torus. -/
theorem exists_of_mem_boundaryVertices {v : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)}
    (hv : v ∈ boundaryVertices (FundamentalGroup A.carrier a) h.vertex) :
    (∃ b, v = .inr b) ∨ ∃ (x : A.carrier) (hx : x ∈ cutSet C.collar) (γ : Path a x),
      ¬ piece C x ∩ Canon.manifoldBoundary 3 A.carrier ⊆ torusBoundary A.carrier ∧
        v = .inl (Piece.of (cutSet_subset_compl C hx) (qmk γ)) := by
  obtain ⟨k, x, hv⟩ := hv
  by_cases hs : boundaryInclusion A (s k) ∈ torusBoundary A.carrier
  · exact .inl ⟨_, hv.symm.trans (congrArg (x • ·) (boundaryVertex_of_mem _ hs (g k)))⟩
  · have hx := h.isLeastCut.boundaryInclusion_mem (s k)
    obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (x⁻¹.toPath.trans (qmk (g k)))
    refine .inr ⟨_, hx, γ, fun h => hs (h ⟨mem_connectedComponentIn hx,
      (range_boundaryMap A).subset ⟨s k, rfl⟩⟩), hv.symm.trans
        ((congrArg (x • ·) (boundaryVertex_of_notMem _ hs (g k))).trans (congrArg Sum.inl ?_))⟩
    rw [hγ]
    rfl

/-- The vertices of all points of the boundary. -/
theorem boundaryVertex_mem {t : S.carrier} (ht : boundaryInclusion A t ∈ C.surfaceᶜ)
    (d : Path a (boundaryInclusion A t)) :
    boundaryVertex ht d ∈ boundaryVertices (FundamentalGroup A.carrier a) h.vertex := by
  have : LocallyPathConnectedSpace S.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  obtain ⟨k, hk⟩ := h.exists_mem t
  refine ⟨k, ?_⟩
  have hsk := cutSet_subset_compl C (h.isLeastCut.boundaryInclusion_mem (s k))
  rw [← pathComponent_eq_connectedComponent] at hk
  obtain ⟨β⟩ := hk
  show ∃ x : FundamentalGroup A.carrier a, x • boundaryVertex hsk (g k) = _
  by_cases hs : boundaryInclusion A (s k) ∈ torusBoundary A.carrier
  · have h1 := apply_mem_torusBoundary (range_boundaryMap A) β hs
    have h2 : boundaryInclusion A t ∈ torusBoundary A.carrier := by simpa using h1 1
    rw [boundaryVertex_of_mem _ hs, boundaryVertex_of_mem _ h2]
    obtain ⟨x, hx⟩ := exists_smul_of_joinedIn ⟨β.map (boundaryInclusion A).continuous, h1⟩ hs h2
      (qmk (g k)) (qmk d)
    exact ⟨x, congrArg Sum.inr hx⟩
  · have h2 : boundaryInclusion A t ∉ torusBoundary A.carrier := fun h2 => hs <| by
      simpa using apply_mem_torusBoundary (range_boundaryMap A) β.symm h2 1
    rw [boundaryVertex_of_notMem _ hs, boundaryVertex_of_notMem _ h2]
    obtain ⟨x, hx⟩ := exists_smul_of_joinedIn ⟨β.map (boundaryInclusion A).continuous, fun r =>
      cutSet_subset_compl C (h.isLeastCut.boundaryInclusion_mem (β r))⟩ hsk ht (qmk (g k)) (qmk d)
    exact ⟨x, congrArg Sum.inl hx⟩

/-- The group of a component of the boundary keeps its vertex. -/
theorem peripheral_smul_vertex (k : ι) (c : FundamentalGroup S.carrier (s k)) :
    peripheral (boundaryInclusion A) (g k) c • h.vertex k = h.vertex k := by
  have hsk := cutSet_subset_compl C (h.isLeastCut.boundaryInclusion_mem (s k))
  obtain ⟨β, rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
  show peripheral _ (g k) _ • boundaryVertex hsk (g k) = boundaryVertex hsk (g k)
  by_cases hs : boundaryInclusion A (s k) ∈ torusBoundary A.carrier
  · rw [boundaryVertex_of_mem _ hs]
    exact congrArg Sum.inr ((smul_of_eq_of_iff hs hs (g k) (g k) _).2
      ⟨β.map (boundaryInclusion A).continuous,
        apply_mem_torusBoundary (range_boundaryMap A) β hs, rfl⟩)
  · rw [boundaryVertex_of_notMem _ hs]
    exact congrArg Sum.inl ((smul_of_eq_of_iff hsk hsk (g k) (g k) _).2
      ⟨β.map (boundaryInclusion A).continuous, fun r =>
        cutSet_subset_compl C (h.isLeastCut.boundaryInclusion_mem (β r)), rfl⟩)

theorem injective_map (t : S.carrier) :
    Injective (FundamentalGroup.map (boundaryInclusion A) t) := by
  have : LocallyPathConnectedSpace S.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  obtain ⟨k, hk⟩ := h.exists_mem t
  rw [← pathComponent_eq_connectedComponent] at hk
  obtain ⟨β⟩ := hk
  exact injective_map_of_path (boundaryInclusion A) β (h.injective k)

theorem isPi1Injective : Canon.IsPi1Injective (Canon.manifoldBoundary 3 A.carrier) :=
  isPi1Injective_boundary h.exists_mem h.injective

variable [ConnectedSpace A.carrier]

/-- No component of the boundary is a sphere. -/
theorem isEmpty_homeomorph_sphere {x : A.carrier} (hx : x ∈ Canon.manifoldBoundary 3 A.carrier) :
    IsEmpty (connectedComponentIn (Canon.manifoldBoundary 3 A.carrier) x ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  refine (h.isIrreducible.toOther
    (.ofOther isOrientableManifold_carrier.1)).isEmpty_boundaryComponent_homeomorph_sphere
      ⟨fun f => ?_⟩ x hx
  have := (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).contractibleSpace ⟨0, by simp⟩
  have := (Canon.fundamentalGroup_map_bijective_of_homeomorph f a).1.subsingleton
  obtain ⟨x, y, hxy⟩ := h.exists_not_commute
  exact hxy (Subsingleton.elim _ _)

/-- No component of the surface is a sphere. -/
theorem isEmpty_sphere (x : S.carrier) :
    IsEmpty (connectedComponent x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  let y := boundaryHomeomorph A x
  let e : connectedComponentIn (Canon.manifoldBoundary 3 A.carrier) y ≃ₜ connectedComponent y :=
    (Homeomorph.setCongr (connectedComponentIn_eq_image y.2)).trans
      (IsEmbedding.subtypeVal.homeomorphImage _).symm
  exact ⟨fun f => (h.isEmpty_homeomorph_sphere y.2).false
    ((e.trans ((boundaryHomeomorph A).subtype fun z =>
      (apply_mem_connectedComponent_iff (boundaryHomeomorph A)).symm).symm).trans f)⟩

variable [Nonempty S.carrier]

omit h [ConnectedSpace A.carrier] in
theorem nonempty_boundary : (Canon.manifoldBoundary 3 A.carrier).Nonempty :=
  range_boundaryMap A ▸ range_nonempty _

theorem infinite : Infinite (FundamentalGroup A.carrier a) :=
  Haken.infinite_fundamentalGroup_of_boundary isOrientableManifold_carrier nonempty_boundary
    (fun _ hx => h.isEmpty_homeomorph_sphere hx) a

theorem isTorusTree : IsTorusTree (FundamentalGroup A.carrier a) h.tree := by
  have := h.infinite
  exact h.isLeastCut.isTorusTree ⟨A.orientation⟩ h.isIrreducible h.isPi1Injective a

/-- **The kinds of the vertices.** -/
theorem mem_boundaryVertices_or (v : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)) :
    v ∈ boundaryVertices (FundamentalGroup A.carrier a) h.vertex ∨
      IsLatticeVertex (FundamentalGroup A.carrier a) h.tree v ∨
      (∃ t : FundamentalGroup A.carrier a, IsSeifertVertex h.tree v t) ∨
      IsKleinVertex (FundamentalGroup A.carrier a) h.tree v := by
  have := secondCountableTopology_carrier A
  have key := fun t => cutSet_subset_compl C (h.isLeastCut.boundaryInclusion_mem t)
  have hb : range (boundaryInclusion A) = Canon.manifoldBoundary 3 A.carrier := range_boundaryMap A
  rcases v with v | b
  · obtain ⟨x, hx, γ, rfl⟩ := exists_rep v
    by_cases hout : piece C x ∩ Canon.manifoldBoundary 3 A.carrier ⊆ torusBoundary A.carrier
    · right
      obtain ⟨p, q, hpq⟩ := h.isLeastCut.exists_not_commute ⟨A.orientation⟩ h.isIrreducible
        h.isPi1Injective nonempty_boundary h.exists_not_commute hx
      rcases h.isLeastCut.vertex ⟨A.orientation⟩ h.isIrreducible h.isPi1Injective nonempty_boundary
        hx γ (fun h => hpq (h p q)) with h1 | h1 | ⟨_, _, _, h1⟩ | h1
      exacts [(h1.1 hout).elim, .inl h1, .inr (.inl ⟨_, h1⟩), .inr (.inr h1)]
    · left
      obtain ⟨z, ⟨hz, hzb⟩, hzt⟩ := not_subset.1 hout
      obtain ⟨t, rfl⟩ := hb.superset hzb
      have hP := h.isLeastCut.isTorusPiece ⟨A.orientation⟩ h.isIrreducible h.isPi1Injective
        nonempty_boundary hx
      have := hP.connectedSpace
      have := hP.isOrientableManifold.1.locallyPathConnectedSpace
      have : PathConnectedSpace ↥(piece C x) :=
        pathConnectedSpace_iff_connectedSpace.2 inferInstance
      let l : Path (pieceBase hx) ⟨_, hz⟩ := PathConnectedSpace.somePath _ _
      have h1 := h.boundaryVertex_mem (key t) (γ.trans (l.map continuous_subtype_val))
      rw [boundaryVertex_of_notMem _ hzt] at h1
      have h2 : Piece.of (cutSet_subset_compl C hx) (qmk γ) =
          Piece.of (key t) (qmk (γ.trans (l.map continuous_subtype_val))) :=
        (Piece.of_trans _ _ _ _ fun r => cutSet_subset_compl C
          (connectedComponentIn_subset _ _ (l r).2)).symm
      rwa [h2]
  · left
    obtain ⟨y, hy, q, rfl⟩ := b.exists_of
    obtain ⟨t, rfl⟩ := hb.superset hy.1
    obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
    have h1 := h.boundaryVertex_mem (key t) q
    rwa [boundaryVertex_of_mem _ hy] at h1

/-- The inner vertices are lattice vertices and Seifert vertices. -/
theorem isLatticeVertex_or {v : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)}
    (hv : v ∈ h.inner) : IsLatticeVertex (FundamentalGroup A.carrier a) h.tree v ∨
      ∃ t : FundamentalGroup A.carrier a, IsSeifertVertex h.tree v t :=
  ((h.mem_boundaryVertices_or v).resolve_left hv.1).imp_right fun h => h.resolve_right hv.2

omit [ConnectedSpace A.carrier] [Nonempty S.carrier] in
/-- The vertices that are neither inner nor at the boundary are Klein vertices. -/
theorem isKleinVertex {v : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)}
    (hv : v ∉ h.inner ∪ boundaryVertices (FundamentalGroup A.carrier a) h.vertex) :
    IsKleinVertex (FundamentalGroup A.carrier a) h.tree v :=
  not_not.1 fun h1 => hv (.inl ⟨fun h2 => hv (.inr h2), h1⟩)

/-- The actions keep the inner vertices. -/
theorem smul_mem_inner (x : FundamentalGroup A.carrier a)
    {v : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)} (hv : v ∈ h.inner) :
    x • v ∈ h.inner :=
  ⟨fun h1 => hv.1 (inv_smul_smul x v ▸ smul_mem_boundaryVertices x⁻¹ h1), fun h1 =>
    hv.2 (inv_smul_smul x v ▸ h1.smul (fun x _ _ => h.isTorusTree.smul_adj x) x⁻¹)⟩

/-- Every edge has an end that is inner or belongs to the boundary. -/
theorem mem_or_mem {v w : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)}
    (hvw : h.tree.Adj v w) :
    v ∈ h.inner ∪ boundaryVertices (FundamentalGroup A.carrier a) h.vertex ∨
      w ∈ h.inner ∪ boundaryVertices (FundamentalGroup A.carrier a) h.vertex := by
  have hint := h.range_subset_interior
  have := h.infinite
  have := secondCountableTopology_carrier A
  obtain ⟨𝒯, h𝒯, -, hC⟩ := h.isLeastCut
  by_contra! h1
  exact not_isKleinVertex_of_adj h𝒯 hC hint ⟨A.orientation⟩ h.isIrreducible h.isPi1Injective
    nonempty_boundary _ hvw (h.isKleinVertex h1.1) (h.isKleinVertex h1.2)

/-- **The edges are separated** at the inner vertices and at those at the boundary, in every
completion. -/
theorem separatesEdges {X : Type} [Group X] {j : FundamentalGroup A.carrier a →* permLimit X}
    (hj : IsCompletionMap j) {v : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)}
    (hv : v ∈ h.inner ∪ boundaryVertices (FundamentalGroup A.carrier a) h.vertex) :
    SeparatesEdges j h.tree v := by
  have := h.infinite
  have := secondCountableTopology_carrier A
  have := fg_fundamentalGroup A a
  have := residuallyFinite_of_isIrreducible_carrier h.isIrreducible a
  have key : ∀ b, SeparatesEdges j h.tree (.inr b) := fun b =>
    h.isLeastCut.separatesEdges_inr ⟨A.orientation⟩ h.isIrreducible h.isPi1Injective b
  rcases hv with hv | hv
  · rcases h.isLatticeVertex_or hv with h1 | ⟨t, h1⟩
    · rcases v with v | b
      · obtain ⟨x, hx, γ, rfl⟩ := exists_rep v
        exact h.isLeastCut.separatesEdges ⟨A.orientation⟩ h.isIrreducible h.isPi1Injective
          nonempty_boundary hj hx γ (.inr h1)
      · exact key b
    · exact h1.separatesEdges h.isTorusTree (h.isLeastCut.eventually_isPowerSubgroup
        ⟨A.orientation⟩ h.isIrreducible h.isPi1Injective nonempty_boundary) hj
  · obtain ⟨b, rfl⟩ | ⟨x, hx, γ, hout, rfl⟩ := h.exists_of_mem_boundaryVertices hv
    · exact key b
    · exact h.isLeastCut.separatesEdges ⟨A.orientation⟩ h.isIrreducible h.isPi1Injective
        nonempty_boundary hj hx γ (.inl hout)

/-- **The vertices at the boundary are cusp vertices.** -/
theorem isCuspVertex {v : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)}
    (hv : v ∈ boundaryVertices (FundamentalGroup A.carrier a) h.vertex) :
    IsCuspVertex (FundamentalGroup A.carrier a) h.tree v := by
  have := h.infinite
  have := secondCountableTopology_carrier A
  obtain ⟨b, rfl⟩ | ⟨x, hx, γ, hout, rfl⟩ := h.exists_of_mem_boundaryVertices hv
  · exact h.isTorusTree.isCuspVertex_of_leaf fun _ => torusTree_adj_inr
  · exact h.isLeastCut.isCuspVertex ⟨A.orientation⟩ h.isIrreducible h.isPi1Injective
      nonempty_boundary hx γ hout

end IsTorusSide

end UniversalPairing
