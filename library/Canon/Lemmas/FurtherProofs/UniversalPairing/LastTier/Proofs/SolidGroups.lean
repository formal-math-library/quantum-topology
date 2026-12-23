/-
The solid pieces of a closed three-manifold are lattices.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.ClosedUnion

/-!
# Solid pieces are lattices

A closed three-manifold with an incompressible torus is cut along tori.  Its solid pieces are the
groups of the hyperbolic vertices of the tree of these tori.  So they are finitely generated
lattices in the isometries of hyperbolic space.

## Main results

* `UniversalPairing.IsToral.isLatticeGroup`: the solid pieces are lattice groups.
-/

noncomputable section

open Set Function Topology BordismB MulAction FieldTheoryResults.UniversalPairing
open NormalSurfaces NormalSurfaces.TorusUniqueness
open LowDimensionalTopology.Chambers
open Canon (Piece TwoSidedCut)
open scoped Manifold ContDiff

namespace UniversalPairing

section Closed

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]

/-- **The solid pieces of a closed three-manifold** with an incompressible torus are lattices. -/
theorem isLatticeGroup_of_isSolidPiece (hor : Manifold.IsOrientableB (𝓡 3) M)
    (hirr : Manifold3.IsIrreducible M) {F : Set M} (hF : IsInnerTorus F) (x : M)
    (hsol : ¬ Group.IsSolvable (FundamentalGroup M x)) {K : Subgroup (FundamentalGroup M x)}
    (hK : IsSolidPiece K) : IsLatticeGroup K := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨_, _, hM, hbdM⟩ := exists_halfSpaceModel hor
  clear hor
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := infinite_of_isInnerTorus hF x
  obtain ⟨𝒯, h, hne, hleast⟩ := exists_isTorusDecomposition_nonempty hM hirr hbdM hF
  obtain ⟨C, hC⟩ := exists_cut_of_isTorusDecomposition h
  have hb : Canon.manifoldBoundary 3 M = ∅ := by rw [Canon.manifoldBoundary_eq_boundary, hbdM]
  obtain ⟨hT, hV⟩ := isTorusTree_of_closed hM hirr hbdM h hne hC (empty_subset 𝒯)
    (exists_not_commute_of_sUnion_empty hsol) (fun 𝒮 h h' _ => hleast 𝒮 h h') hsol
  obtain ⟨v, hv, rfl⟩ := (hT.isSolidPiece_iff hV).1 hK
  refine ⟨?_, ?_⟩
  · obtain ⟨z, hz, γ, rfl⟩ := exists_rep v
    have hP := isTorusPiece hM hirr (fun y => (notMem_empty y.1 (hb ▸ y.2)).elim) h ?_ hC ?_ hz
    · have := hP.compactSpace
      have := hP.connectedSpace
      have hPt := TopManifold.IsTopologicalManifold.ofOther hP.isOrientableManifold.1
      have := hPt.pathConnectedSpace
      have := hPt.locallyPathConnectedSpace
      have : Group.FG (FundamentalGroup ↥(piece C z) (pieceBase hz)) :=
        hPt.semilocallySimplyConnected.fundamentalGroup_fg _
      rw [← range_pieceHom hz γ]
      infer_instance
    · obtain ⟨T, hT⟩ := hne
      obtain ⟨y, hy⟩ :=
        (TorusFamily.isConnected (TorusFamily.isIncompressibleTorus_of_mem h hT)).nonempty
      exact ⟨y, .inl (hC ▸ ⟨T, hT, hy⟩)⟩
    · rw [← ModelWithCorners.compl_boundary, hbdM, compl_empty]
      exact subset_univ _
  · obtain ⟨ρ, c, hρ, hΓ, -⟩ := hv
    exact ⟨ρ, hρ, hΓ⟩

end Closed

/-- **The solid pieces of a toral manifold** are lattices. -/
theorem IsToral.isLatticeGroup {X : ClosedOrientedManifold 3} (h : IsToral X) {x : X.carrier}
    {K : Subgroup (FundamentalGroup X.carrier x)} (hK : IsSolidPiece K) : IsLatticeGroup K := by
  have := h.connectedSpace
  obtain ⟨F, hF⟩ := h.exists_isInnerTorus
  exact isLatticeGroup_of_isSolidPiece ⟨X.orientation⟩ h.isIrreducible hF x (h.not_isSolvable x) hK

end UniversalPairing
