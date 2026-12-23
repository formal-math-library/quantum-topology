/-
The tori of Seifert vertices whose fibre moves into the boundary are visible.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.SeifertPieces.CutVertex
import Canon.Lemmas.FurtherProofs.UniversalPairing.Tori.Proofs.OuterCusps
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.BoundaryVertex
import Canon.Lemmas.FurtherProofs.UniversalPairing.VisibleTorus.Proofs.Neighbours
import Canon.Lemmas.FurtherProofs.UniversalPairing.VisibleTorus.Proofs.OuterPiece

/-!
# Visible tori of Seifert vertices

A compact orientable irreducible three-manifold with incompressible boundary is cut along tori.  Let
a power of the fibre of a Seifert vertex be freely homotopic to a loop in a boundary component, and
let the vertex of this component be a neighbour.  Then the torus between them is visible: the finite
quotients of the Seifert group that are trivial on the fibre and on the other tori extend to the
whole group.

## Main results

* `UniversalPairing.IsLeastCut.seesTorus`: visible tori.
-/

noncomputable section

open Set Function Topology MulAction
open scoped Manifold ContDiff
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece TwoSidedCut manifoldBoundary)
open NormalSurfaces.TorusUniqueness (cutSet)
open LowDimensionalTopology.Chambers

namespace UniversalPairing

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [T2Space M]
  [SecondCountableTopology M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [ConnectedSpace M]
  {C : TwoSidedCut M} {x₀ y : M}

/-- **Visible tori.**  Let a power of the fibre of a Seifert vertex keep a lifted component of the
boundary, and let the vertex of this component be a neighbour.  Then the torus between the two
vertices is visible. -/
theorem IsLeastCut.seesTorus (h : IsLeastCut C) (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M) (hinj : Canon.IsPi1Injective (manifoldBoundary 3 M))
    [Infinite (FundamentalGroup M x₀)] {v : Piece x₀ C.surfaceᶜ ⊕ Piece x₀ (torusBoundary M)}
    {t : FundamentalGroup M x₀}
    (hv : IsSeifertVertex (torusTree C x₀ (torusBoundary_subset_compl h.range_subset_interior)) v t)
    (hy : y ∈ manifoldBoundary 3 M) (hyC : y ∈ C.surfaceᶜ) {g : Path x₀ y} {m : ℤ} (hm : m ≠ 0)
    (ht : t ^ m • Piece.of hy (qmk g) = Piece.of hy (qmk g))
    (hadj : (torusTree C x₀ (torusBoundary_subset_compl h.range_subset_interior)).Adj v
      (boundaryVertex hyC g)) :
    SeesTorus (FundamentalGroup M x₀)
      (torusTree C x₀ (torusBoundary_subset_compl h.range_subset_interior)) v
      (boundaryVertex hyC g) t := by
  intro n hn f hft hf
  have : NeZero n := ⟨hn⟩
  have hT := h.isTorusTree hM hirr hinj x₀
  obtain ⟨c, hc⟩ := (smul_of_eq_iff_exists_loop hy g _).1 ht
  replace hf := fun c hc (hk : ∀ k ∈ stabilizer (FundamentalGroup M x₀) v, k • _ ≠ c) =>
    hf c hc fun x => hk x x.2
  by_cases hyt : y ∈ torusBoundary M
  · rw [boundaryVertex_of_mem hyC hyt] at hadj hf
    have hadj' := torusTree_adj_inr.1 hadj.symm
    refine hT.exists_normal_of_leaf (fun g => ?_)
      (fun c hc => (torusTree_adj_inr.1 hc).trans hadj'.symm) (fun g hg => ?_) f hf
    · rw [hadj', Sum.smul_inl]
      exact Sum.inl_ne_inr
    · have h1 := hT.smul_adj g hadj.symm
      rw [show g • Sum.inr (Piece.of hyt (qmk _)) = _ from hg] at h1
      exact (torusTree_adj_inr.1 h1).trans hadj'.symm
  · rw [boundaryVertex_of_notMem hyC hyt] at hadj hf
    have hint := h.range_subset_interior
    have hcut : manifoldBoundary 3 M ⊆ cutSet C.collar := fun z hz ⟨q, _, hq⟩ =>
      (𝓡∂ 3).disjoint_interior_boundary.le_bot
        ⟨hq ▸ hint ⟨q, rfl⟩, Canon.manifoldBoundary_eq_boundary.subset hz⟩
    have hyc := hcut hy
    have hP := h.isTorusPiece hM hirr hinj ⟨y, hy⟩ hyc
    have := hP.compactSpace
    have := hP.connectedSpace
    have hout : ¬ piece C y ∩ manifoldBoundary 3 M ⊆ torusBoundary M := fun hs =>
      hyt (hs ⟨mem_connectedComponentIn hyc, hy⟩)
    have hcusp := h.isCuspVertex hM hirr hinj ⟨y, hy⟩ hyc g hout
    have hpl := exists_torusTree_planes hP hint hyc g
    have ⟨_, h𝒯, _, hC⟩ := h
    have htor := hP.torusBoundary_eq h𝒯 hC hint hyc
    rw [← htor] at hpl
    obtain ⟨pl, hpadj, hpinj, hpsurj, hpsmul⟩ := hpl
    -- the loop in the piece
    have hmem : ∀ s, (c s : M) ∈ piece C y := mem_piece_of_path (mem_connectedComponentIn hyc)
      (c.map continuous_subtype_val) fun s => hcut (c s).2
    have hc0 : (c 0 : M) = y := congrArg Subtype.val c.source
    have hc1 : (c 1 : M) = y := congrArg Subtype.val c.target
    have hyP : pieceBase hyc ∈ manifoldBoundary 3 ↥(piece C y) := hP.boundary_eq.superset (.inr hy)
    let c' : Path (⟨pieceBase hyc, hyP⟩ : manifoldBoundary 3 ↥(piece C y)) ⟨pieceBase hyc, hyP⟩ :=
      ⟨⟨fun s => ⟨⟨c s, hmem s⟩, hP.boundary_eq.superset (.inr (c s).2)⟩, by fun_prop⟩,
        Subtype.ext (Subtype.ext hc0), Subtype.ext (Subtype.ext hc1)⟩
    obtain ⟨u, hu⟩ : ∃ u, FundamentalGroup.fromPath (qmk (c'.map continuous_subtype_val)) = u :=
      ⟨_, rfl⟩
    have hut : pieceHom hyc g u = t ^ m := by
      rw [← hu, ← hc]
      rfl
    have htm : t ^ m ≠ 1 := fun h1 => hT.not_isOfFinOrder hv.ne_one
      (isOfFinOrder_iff_zpow_eq_one.2 ⟨m, hm, h1⟩)
    obtain ⟨w, rfl⟩ := hpsurj v hadj.symm
    obtain ⟨χ, hχu, ⟨k, hkw, hχk⟩, hχ⟩ := exists_character_of_smul_eq hP.isOrientableManifold hyP
      (fun hs => (htor.subset hs).elim (fun ⟨p, _, hp⟩ => (𝓡∂ 3).disjoint_interior_boundary.le_bot
        ⟨(show C.collar p = y from hp) ▸ hint ⟨p, rfl⟩,
          Canon.manifoldBoundary_eq_boundary.subset hy⟩) hyt)
      c' hu (fun h1 => htm (by rw [← hut, h1, map_one])) (hpinj ((hpsmul u w).trans
        (by rw [hut]; exact mem_stabilizer_iff.1 (zpow_mem (mem_stabilizer_iff.2 hv.smul_eq) m))))
    let e := (MonoidHom.ofInjective (hP.pieceHom_injective hyc g)).trans (MulEquiv.subgroupCongr
      (range_pieceHom_inl (B := torusBoundary M) hyc g))
    have he : ∀ x, pieceHom hyc g (e.symm x) = x := fun x =>
      congrArg Subtype.val (e.apply_symm_apply x)
    refine hT.exists_normal_of_character hv hadj (hv.smul_ne hT hcusp)
      (χ.comp e.symm.toMonoidHom) (fun x hx => ?_) ⟨e k, ?_, ?_⟩ (fun a ha hva x hx => ?_) f hft hf
    · have hxu : e.symm x ^ m = u := hP.pieceHom_injective hyc g (by rw [map_zpow, he, hx, hut])
      refine (IsMulTorsionFree.zpow_eq_one_iff_left hm).1 (?_ : χ (e.symm x) ^ m = 1)
      rw [← map_zpow, hxu, hχu]
    · exact (hpsmul k w).symm.trans (congrArg pl hkw)
    · exact fun h1 => hχk ((congrArg χ (e.symm_apply_apply k)).symm.trans h1)
    · obtain ⟨w', rfl⟩ := hpsurj a ha
      refine hχ w' (fun l hl => hva (e l) (e l).2 ((hpsmul l w).symm.trans (congrArg pl hl)))
        (e.symm x) (hpinj ?_)
      rw [hpsmul, he, hx]

end UniversalPairing
