/-
The tree of a least cut along tori has separated edges at its hyperbolic and outer vertices.
-/
import Canon.Bridge.Proofs.Manifold3.ResiduallyFinite.AtoroidalPiece
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.NoNormalCyclic
import Canon.Lemmas.FurtherProofs.UniversalPairing.Tori.Proofs.AtoroidalPieces
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.LeastCut
import Canon.Manifold3.Hyperbolisation.Proofs

/-!
# Separated edges in the tree of a least cut along tori

A compact orientable irreducible three-manifold with incompressible boundary is cut along tori.  At
every vertex of the tree of this cut there are finite quotients that see the edges modulo powers.
So the edges are separated in the profinite completion at every vertex whose piece is not Seifert
fibred.

## Main results

* `UniversalPairing.IsLeastCut.eventually_isPowerSubgroup`: the quotients at all vertices.
* `UniversalPairing.IsLeastCut.hasSeparatedEdges`, `UniversalPairing.IsLeastCut.separatesEdges`:
  outer vertices and lattice vertices.
-/

noncomputable section

open Set Function Topology MulAction Hyperbolic
open scoped Manifold ContDiff
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece TwoSidedCut manifoldBoundary)
open Manifold3 (IsTorusDecomposition SeifertFibration IsAtoroidal)
open NormalSurfaces NormalSurfaces.TorusUniqueness
open LowDimensionalTopology.Chambers

namespace UniversalPairing

/-- Quotients of toral pieces. -/
theorem hasPairPowerQuotients_of_isToralPiece {X : Type} [TopologicalSpace X] (hX : IsToralPiece X)
    (hk : Nonempty (SeifertFibration X) ∨ IsAtoroidal X) (x : X) : Group.HasPairPowerQuotients
      fun w : Piece x (manifoldBoundary 3 X) => stabilizer (FundamentalGroup X x) w := by
  have := hX.compactSpace
  have := hX.connectedSpace
  have hM := TopManifold.IsTopologicalManifold.ofOther hX.isOrientableManifold.1
  have := hM.pathConnectedSpace
  obtain ⟨y, hy⟩ := Manifold3.exists_hasBoundaryQuotients_of_seifert_or_isAtoroidal
    Manifold3.homeomorph_torusProduct_or_kleinBundle_or_carriesFiniteVolumeStructure_proved hX hk
  exact hasPairPowerQuotients_planes
    (Manifold3.hasBoundaryQuotients_of_path (PathConnectedSpace.somePath y x) hy)

variable {M : Type} [TopologicalSpace M] {C : TwoSidedCut M} {x₀ x : M}

/-- The neighbour of a leaf. -/
theorem torusTree_adj_inr {hB : torusBoundary M ⊆ C.surfaceᶜ} {b : Piece x₀ (torusBoundary M)}
    {a : Piece x₀ C.surfaceᶜ ⊕ Piece x₀ (torusBoundary M)} :
    (torusTree C x₀ hB).Adj (.inr b) a ↔ a = .inl (leafVertex x₀ hB b) := by
  rcases a with v | c
  · exact ⟨fun h => congrArg Sum.inl (Eq.symm h), fun h => (Sum.inl_injective h).symm⟩
  · exact ⟨fun h => h.elim, fun h => (Sum.inr_ne_inl h).elim⟩

variable [ChartedSpace (EuclideanHalfSpace 3) M] [T2Space M] [SecondCountableTopology M]

/-- The boundary tori of a piece are the ends of the collar and the boundary tori of the
manifold. -/
theorem IsTorusPiece.torusBoundary_eq (hP : IsTorusPiece C x) {𝒯 : Set (Set M)}
    (h : IsTorusDecomposition (𝓡∂ 3) 𝒯) (hC : C.surface = ⋃₀ 𝒯)
    (hint : range C.collar ⊆ (𝓡∂ 3).interior M) (hx : x ∈ cutSet C.collar) :
    torusBoundary ↥(piece C x) = pieceEnds C x ∪ Subtype.val ⁻¹' torusBoundary M := by
  have hbd := hP.boundary_eq
  obtain ⟨S, c, hS, hc, h0⟩ := C
  subst hC
  have hfin := TorusFamily.finite h
  have hd := TorusFamily.pairwiseDisjoint h
  have hinc := fun T (hT : T ∈ 𝒯) => TorusFamily.isIncompressibleTorus_of_mem h hT
  have hb : manifoldBoundary 3 M = (𝓡∂ 3).boundary M := Canon.manifoldBoundary_eq_boundary
  have key : ∀ z ∈ manifoldBoundary 3 ↥(connectedComponentIn (cutSet c) x),
      (z : M) ∈ manifoldBoundary 3 M →
        (z ∈ torusBoundary ↥(connectedComponentIn (cutSet c) x) ↔ (z : M) ∈ torusBoundary M) :=
    fun z hz hzM => by
      obtain ⟨e⟩ := nonempty_homeomorph_component_boundary hfin hinc hc hint hx ⟨z, hz⟩ (hb ▸ hzM)
      rw [← hb] at e
      exact ⟨fun ⟨_, ⟨f⟩⟩ => ⟨hzM, ⟨e.symm.trans f⟩⟩, fun ⟨_, ⟨f⟩⟩ => ⟨hz, ⟨e.trans f⟩⟩⟩
  refine Subset.antisymm (fun z hz => ?_) fun z hz => ?_
  · exact (hbd.subset hz.1).imp_right fun hzM => (key z hz.1 hzM).1 hz
  · rcases hz with hz | hz
    · exact ⟨hbd.superset (.inl hz), nonempty_torus_component_end hfin hd hinc hc h0 hint hx
        ⟨z, hbd.superset (.inl hz)⟩ hz⟩
    · exact (key z (hbd.superset (.inr hz.1)) hz.1).2 hz

/-- The groups of the outer pieces of a cut, with their tori. -/
theorem IsTorusPiece.isCuspedRetract (hP : IsTorusPiece C x) {𝒯 : Set (Set M)}
    (h : IsTorusDecomposition (𝓡∂ 3) 𝒯) (hC : C.surface = ⋃₀ 𝒯)
    (hint : range C.collar ⊆ (𝓡∂ 3).interior M) (hx : x ∈ cutSet C.collar)
    (hout : ¬ piece C x ∩ manifoldBoundary 3 M ⊆ torusBoundary M) :
    IsCuspedRetract (FundamentalGroup ↥(piece C x) (pieceBase hx))
        (Piece (pieceBase hx) (pieceEnds C x ∪ Subtype.val ⁻¹' torusBoundary M)) ∧
      Group.HasPairPowerQuotients
        fun w : Piece (pieceBase hx) (pieceEnds C x ∪ Subtype.val ⁻¹' torusBoundary M) =>
          stabilizer (FundamentalGroup ↥(piece C x) (pieceBase hx)) w := by
  have := hP.compactSpace
  have := hP.connectedSpace
  rw [← hP.torusBoundary_eq h hC hint hx]
  refine isCuspedRetract_of_isGeomAtoroidal hP.isOrientableManifold hP.isIrreducible.toManifold3
    (hP.isGeomAtoroidal h hC hint hx hout) (fun hsub => hout ?_) (pieceBase hx)
  rintro z ⟨hzP, hzM⟩
  have h1 : (⟨z, hzP⟩ : ↥(piece C x)) ∈ pieceEnds C x ∪ Subtype.val ⁻¹' torusBoundary M :=
    hP.torusBoundary_eq h hC hint hx ▸ hsub (hP.boundary_eq.superset (.inr hzM))
  refine h1.resolve_left fun ⟨p, _, hp⟩ => ?_
  exact (𝓡∂ 3).disjoint_interior_boundary.le_bot ⟨(show C.collar p = z from hp) ▸ hint ⟨p, rfl⟩,
    Canon.manifoldBoundary_eq_boundary.subset hzM⟩

/-- Quotients of the pieces of a cut. -/
theorem IsTorusPiece.hasPairPowerQuotients (hP : IsTorusPiece C x) {𝒯 : Set (Set M)}
    (h : IsTorusDecomposition (𝓡∂ 3) 𝒯) (hC : C.surface = ⋃₀ 𝒯)
    (hint : range C.collar ⊆ (𝓡∂ 3).interior M) (hx : x ∈ cutSet C.collar) :
    Group.HasPairPowerQuotients
      fun w : Piece (pieceBase hx) (pieceEnds C x ∪ Subtype.val ⁻¹' torusBoundary M) =>
        stabilizer (FundamentalGroup ↥(piece C x) (pieceBase hx)) w := by
  by_cases hout : piece C x ∩ manifoldBoundary 3 M ⊆ torusBoundary M
  · obtain ⟨hX, hbd⟩ := hP.isToralPiece_of_boundary h hC hint hx hout
    rw [← hbd]
    exact hasPairPowerQuotients_of_isToralPiece hX hP.seifertFibration_or_isAtoroidal _
  · exact (hP.isCuspedRetract h hC hint hx hout).2

/-- A group that is represented onto a lattice is not that of a Seifert fibred piece. -/
theorem isEmpty_seifertFibration_of_isLatticeVertex {X : Type} [TopologicalSpace X]
    (hX : IsToralPiece X) {x : X} {G α : Type*} [Group G] [MulAction G α] {T : SimpleGraph α}
    {a : α} {ψ : FundamentalGroup X x →* G} (hψ : Injective ψ) (hr : ψ.range = stabilizer G a)
    (ha : IsLatticeVertex G T a) : IsEmpty (SeifertFibration X) := ⟨fun S => by
  obtain ⟨ρ, -, hρ, hΓ, -⟩ := ha
  have := hX.isOrientableManifold.1.t2Space
  have := hX.isOrientableManifold.1.locallyPathConnectedSpace
  obtain ⟨u, hu⟩ := exists_isOrbitClass S x
  have hfin := not_isOfFinOrder_of_isOrbitClass hX hu
  let e : FundamentalGroup X x ≃* stabilizer G a :=
    (MonoidHom.ofInjective hψ).trans (MulEquiv.subgroupCongr hr)
  have hrange : (⊤ : Subgroup (FundamentalGroup X x)).map (ρ.comp e.toMonoidHom) = ρ.range := by
    rw [← MonoidHom.range_eq_map, MonoidHom.range_comp, MonoidHom.range_eq_top.2 e.surjective,
      ← MonoidHom.range_eq_map]
  have h1 := LowDimensionalTopology.eq_one_of_zpowers_invariant two_ne_zero
    (ρ := ρ.comp e.toMonoidHom) (hρ.comp e.injective) ⊤ (hrange ▸ hΓ) hfin
    fun g _ z hz => (Manifold3.normal_zpowers_of_isOrbitClass hu).conj_mem z hz g
  exact hfin (h1 ▸ IsOfFinOrder.one)⟩

variable [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [ConnectedSpace M]

omit [SecondCountableTopology M] in
/-- The tree of a least cut is a tree of tori. -/
theorem IsLeastCut.isTorusTree (h : IsLeastCut C) (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M) (hinj : Canon.IsPi1Injective (manifoldBoundary 3 M))
    (x₀ : M) [Infinite (FundamentalGroup M x₀)] : IsTorusTree (FundamentalGroup M x₀)
      (torusTree C x₀ (torusBoundary_subset_compl h.range_subset_interior)) :=
  have hint := h.range_subset_interior
  have ⟨_, h, _, hC⟩ := h
  isTorusTree_torusTree hM hirr hinj h hC (torusBoundary_subset_compl hint) x₀

/-- **Quotients at all vertices** of the tree of a least cut. -/
theorem IsLeastCut.eventually_isPowerSubgroup (h : IsLeastCut C)
    (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : Manifold3.IsIrreducible M)
    (hinj : Canon.IsPi1Injective (manifoldBoundary 3 M)) (hne : (manifoldBoundary 3 M).Nonempty)
    [Infinite (FundamentalGroup M x₀)] (a : Piece x₀ C.surfaceᶜ ⊕ Piece x₀ (torusBoundary M)) :
    ∀ᶠ n in Nat.primePairs, ∃ K, IsPowerSubgroup
      (torusTree C x₀ (torusBoundary_subset_compl h.range_subset_interior))
      (⊤ : Subgroup (FundamentalGroup M x₀)) n a K := by
  have hint := h.range_subset_interior
  rcases a with v | b
  · obtain ⟨x, hx, γ, rfl⟩ := exists_rep v
    have hP := h.isTorusPiece hM hirr hinj hne hx
    obtain ⟨f, -, hf, hsurj, hsmul⟩ := exists_torusTree_planes hP hint hx γ
    obtain ⟨𝒯, h, -, hC⟩ := h
    exact UniversalPairing.eventually_isPowerSubgroup (hP.pieceHom_injective hx γ)
      (range_pieceHom_inl hx γ) hf hsurj hsmul (hP.hasPairPowerQuotients h hC hint hx)
  · exact (h.isTorusTree hM hirr hinj x₀).eventually_isPowerSubgroup (torusTree_adj_inr.2 rfl)
      fun _ => torusTree_adj_inr.1

/-- **Outer vertices and lattice vertices have separated edges.** -/
theorem IsLeastCut.hasSeparatedEdges (h : IsLeastCut C)
    (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : Manifold3.IsIrreducible M)
    (hinj : Canon.IsPi1Injective (manifoldBoundary 3 M)) (hne : (manifoldBoundary 3 M).Nonempty)
    [Infinite (FundamentalGroup M x₀)] (hx : x ∈ cutSet C.collar) (γ : Path x₀ x)
    (hv : ¬ piece C x ∩ manifoldBoundary 3 M ⊆ torusBoundary M ∨
      IsLatticeVertex (FundamentalGroup M x₀)
        (torusTree C x₀ (torusBoundary_subset_compl h.range_subset_interior))
        (.inl (Piece.of (cutSet_subset_compl C hx) (qmk γ)))) :
    HasSeparatedEdges (FundamentalGroup M x₀)
      (torusTree C x₀ (torusBoundary_subset_compl h.range_subset_interior))
      (.inl (Piece.of (cutSet_subset_compl C hx) (qmk γ))) := by
  have hint := h.range_subset_interior
  have hP := h.isTorusPiece hM hirr hinj hne hx
  have := hP.compactSpace
  have := hP.connectedSpace
  have := ChartedSpace.fundamentalGroup_fg_of_modelWithCorners
    (modelWithCornersEuclideanHalfSpace 3) M x₀
  obtain ⟨f, -, hf, hsurj, hsmul⟩ := exists_torusTree_planes hP hint hx γ
  refine (h.isTorusTree hM hirr hinj x₀).hasSeparatedEdges
    (h.eventually_isPowerSubgroup hM hirr hinj hne) ?_ (hP.pieceHom_injective hx γ)
    (range_pieceHom_inl hx γ) hf hsurj hsmul
  have ⟨_, h𝒯, _, hC⟩ := h
  by_cases hout : piece C x ∩ manifoldBoundary 3 M ⊆ torusBoundary M
  · obtain ⟨hX, hbd⟩ := hP.isToralPiece_of_boundary h𝒯 hC hint hx hout
    have hS := isEmpty_seifertFibration_of_isLatticeVertex hX (hP.pieceHom_injective hx γ)
      (range_pieceHom_inl hx γ) (hv.resolve_left fun h => h hout)
    obtain ⟨S, hvol⟩ := (Manifold3.seifert_or_finiteVolume_of_isGeomAtoroidal hX
      (Manifold3.GeometricDecompositionUniqueness.isGeomAtoroidal_of_isAtoroidal
        hP.isOrientableManifold hP.isIrreducible (hP.seifertFibration_or_isAtoroidal.resolve_left
          (not_nonempty_iff.2 hS)))).resolve_left (not_nonempty_iff.2 hS)
    rw [← hbd]
    exact isCuspedRetract_of_isToralPiece hX S hvol _
  · exact (hP.isCuspedRetract h𝒯 hC hint hx hout).1

variable {X : Type} [Group X] {j : FundamentalGroup M x₀ →* permLimit X}

/-- **Outer vertices and lattice vertices separate their edges** in every completion. -/
theorem IsLeastCut.separatesEdges (h : IsLeastCut C) (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M) (hinj : Canon.IsPi1Injective (manifoldBoundary 3 M))
    (hne : (manifoldBoundary 3 M).Nonempty) [Infinite (FundamentalGroup M x₀)]
    (hj : IsCompletionMap j) (hx : x ∈ cutSet C.collar) (γ : Path x₀ x)
    (hv : ¬ piece C x ∩ manifoldBoundary 3 M ⊆ torusBoundary M ∨
      IsLatticeVertex (FundamentalGroup M x₀)
        (torusTree C x₀ (torusBoundary_subset_compl h.range_subset_interior))
        (.inl (Piece.of (cutSet_subset_compl C hx) (qmk γ)))) :
    SeparatesEdges j (torusTree C x₀ (torusBoundary_subset_compl h.range_subset_interior))
      (.inl (Piece.of (cutSet_subset_compl C hx) (qmk γ))) :=
  (h.isTorusTree hM hirr hinj x₀).separatesEdges hj (h.hasSeparatedEdges hM hirr hinj hne hx γ hv)

omit [SecondCountableTopology M] in
/-- Leaves separate their edges. -/
theorem IsLeastCut.separatesEdges_inr (h : IsLeastCut C) (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M) (hinj : Canon.IsPi1Injective (manifoldBoundary 3 M))
    [Infinite (FundamentalGroup M x₀)] (b : Piece x₀ (torusBoundary M)) :
    SeparatesEdges j (torusTree C x₀ (torusBoundary_subset_compl h.range_subset_interior))
      (.inr b) :=
  (h.isTorusTree hM hirr hinj x₀).separatesEdges_of_leaf (torusTree_adj_inr.2 rfl)
    fun _ => torusTree_adj_inr.1

end UniversalPairing
