/-
Edges of the tree of a surface that belong to different outer pieces.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.OuterPieces.Proofs.BoundaryPart
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.BandTree
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusCount.Proofs.PartModel
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.Tree

/-!
# Outer pieces are separated by tori

A three-manifold with boundary is cut along bands of tori, and it is a part of a larger space, in
whose fundamental group its own one injects.  Two lifts of components of the boundary to one lift of
the manifold belong to different lifts of the pieces at the boundary.  Then a lifted torus lies
between them: the path from one piece to the other one in the tree of the bands begins with an edge,
whose group contains all elements that keep both lifts.

## Main results

* `UniversalPairing.isTorusGroup_of_mulEquiv`: free abelian groups of rank two are torus groups.
* `UniversalPairing.exists_tree_middle`: the groups of the edges of the tree of the bands.
* `UniversalPairing.exists_isTorusGroup_of_ofSubset_ne`: the torus between two outer pieces.
-/

open BordismB Function MulAction NormalSurfaces.TorusUniqueness Set Topology
open LowDimensionalTopology.Chambers LowDimensionalTopology.Splitting FieldTheoryResults.UniversalPairing
open Canon (Piece TwoSidedCut)
open Path.Homotopic.Quotient renaming mk → qmk
open scoped Manifold

noncomputable section

namespace UniversalPairing

/-- **Free abelian groups of rank two** are torus groups. -/
theorem isTorusGroup_of_mulEquiv {G : Type*} [Group G] {L : Subgroup G}
    (e : L ≃* Multiplicative (ℤ × ℤ)) : IsTorusGroup L where
  commute x hx y hy := by
    have h := (Commute.all (e ⟨x, hx⟩) (e ⟨y, hy⟩)).map e.symm
    rw [e.symm_apply_apply, e.symm_apply_apply] at h
    exact congrArg Subtype.val h
  exists_ne := by
    have h0 : ∀ p : ℤ × ℤ, p ≠ 0 → (e.symm (.ofAdd p) : G) ≠ 1 := fun p hp h =>
      hp (by simpa using congrArg e (Subtype.ext h : e.symm (.ofAdd p) = 1))
    refine ⟨_, (e.symm (.ofAdd (1, 0))).2, _, (e.symm (.ofAdd (0, 1))).2, h0 _ (by simp),
      h0 _ (by simp), fun h => ?_⟩
    obtain ⟨i, j, hi, -, hij⟩ := PowerClass.mk_eq_mk.1 h
    have h1 : e.symm (.ofAdd (1, 0)) ^ i = e.symm (.ofAdd (0, 1)) ^ j := Subtype.ext hij
    rw [← map_zpow e.symm, ← map_zpow e.symm, e.symm.injective.eq_iff, ← ofAdd_zsmul,
      ← ofAdd_zsmul] at h1
    exact hi (by simpa using congrArg (fun q => (Multiplicative.toAdd q).1) h1)

section Middle

variable {X : Type} [TopologicalSpace X] [T2Space X] (F : TopBandFamily X)

/-- **The tree of the bands**: the groups of its edges are free abelian of rank two. -/
theorem exists_tree_middle [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (hloc : ∀ x : X, ∃ N ∈ 𝓝 x, ∀ (a : X) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a)) (x₀ : X) :
    ∃ C : TwoSidedCut X, cutSet C.collar = F.cut ∧ ∀ ⦃a b⦄, (C.graph x₀).Adj a b →
      Nonempty (↥(stabilizer (FundamentalGroup X x₀) a ⊓ stabilizer (FundamentalGroup X x₀) b) ≃*
        Multiplicative (ℤ × ℤ)) := by
  obtain ⟨c, hc, h0, hcut, -⟩ := F.exists_collar
  let C : TwoSidedCut X := ⟨F.middle, c, F.isCompact_middle, hc, h0⟩
  refine ⟨C, hcut, fun a b hab => ?_⟩
  have key : ∀ e : Piece x₀ C.surface, Nonempty (↥(stabilizer (FundamentalGroup X x₀) (C.minus e) ⊓
      stabilizer (FundamentalGroup X x₀) (C.plus e)) ≃* Multiplicative (ℤ × ℤ)) := fun e => by
    obtain ⟨f⟩ := nonempty_stabilizer_mulEquiv F.isPi1Injective_middle
      (nonempty_mulEquiv_middle F) e
    refine ⟨(MulEquiv.subgroupCongr (Subgroup.ext fun g => ?_)).trans f⟩
    rw [Subgroup.mem_inf, mem_stabilizer_iff, mem_stabilizer_iff, mem_stabilizer_iff,
      ← C.minus_smul, ← C.plus_smul]
    exact ⟨fun hg => C.ends_injective hloc hg.1 hg.2, fun hg => by simp [hg]⟩
  rcases (C.graph_adj_iff hloc).1 hab with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  · exact key e
  · exact inf_comm (stabilizer (FundamentalGroup X x₀) (C.minus e)) _ ▸ key e

end Middle

variable {S : ClosedOrientedManifold 2} {A : SigmaManifold S} [ConnectedSpace A.carrier]
  {F : TopBandFamily A.carrier}

omit [ConnectedSpace A.carrier] in
/-- A path in the cut manifold between points of the boundary runs through the pieces there. -/
theorem mem_boundaryPart_of_path {x y : A.carrier} (η : Path x y) (hη : ∀ t, η t ∈ F.cut)
    (hx : x ∈ range (boundaryInclusion A)) (t) : η t ∈ boundaryPart A F := by
  obtain ⟨s, rfl⟩ := hx
  exact mem_iUnion.2 ⟨s, (isPreconnected_range η.continuous).subset_connectedComponentIn
    ⟨0, η.source⟩ (range_subset_iff.2 hη) ⟨t, rfl⟩⟩

/-- **Different outer pieces are separated by a torus.**  Two lifted components `e` and `e'` of the
boundary belong to one lift of the manifold, but not to one lift of a piece at the boundary.  Then
there is a torus group in the stabiliser of the lifted manifold that contains all elements which
keep `e` and `e'`, and keeps the lifted piece of `e`. -/
theorem exists_isTorusGroup_of_ofSubset_ne {M : Type} [TopologicalSpace M] {i : C(A.carrier, M)}
    (hi : IsEmbedding i) (hinj : ∀ p, Injective (FundamentalGroup.map i p)) {R : Set M}
    (hR : R = i '' range (boundaryInclusion A)) (hRi : R ⊆ range i)
    (hRO : R ⊆ i '' boundaryPart A F) {x₀ : M} {e e' : Piece x₀ R}
    (hv : Piece.ofSubset hRi e = Piece.ofSubset hRi e')
    (hne : Piece.ofSubset hRO e ≠ Piece.ofSubset hRO e') :
    ∃ L : Subgroup (FundamentalGroup M x₀), IsTorusGroup L ∧
      L ≤ stabilizer (FundamentalGroup M x₀) (Piece.ofSubset hRi e) ∧
      (∀ k : FundamentalGroup M x₀, k • e = e → k • e' = e' → k ∈ L) ∧
      ∀ y ∈ L, Piece.ofSubset hRO (y • e) = Piece.ofSubset hRO e := by
  subst hR
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) A.carrier
  have : PathConnectedSpace A.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨x, ⟨x, hx, rfl⟩, q, rfl⟩ := e.exists_of
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  let ε : Piece x (range (boundaryInclusion A)) → Piece x₀ (i '' range (boundaryInclusion A)) :=
    pieceMap i γ (mapsTo_image i _)
  have hε : Injective ε := by
    refine pieceMap_injective γ hi hinj _ (fun a ha => hi.injective.mem_set_image.1 ha) ?_
    intro x y η ζ hx hy hη hζ h
    exact ⟨ζ, fun t => ⟨image_subset_range _ _ (hζ t), hζ t⟩, h.symm⟩
  let e₀ : Piece x (range (boundaryInclusion A)) := Piece.of hx (.refl x)
  have he₀ : ε e₀ = Piece.of (mem_image_of_mem i hx) (qmk γ) :=
    congrArg (Piece.of (mem_image_of_mem i hx)) (Path.Homotopic.Quotient.trans_refl (qmk γ))
  obtain ⟨e₁, rfl⟩ : ∃ e₁, ε e₁ = e' := by
    obtain ⟨_, ⟨y, hy, rfl⟩, q, rfl⟩ := e'.exists_of
    replace hv : Piece.of (mem_range_self x) (qmk γ) = Piece.of (mem_range_self y) q := hv
    obtain ⟨η, hη, rfl⟩ := Piece.of_eq_of_iff.1 hv
    obtain ⟨η, rfl⟩ := exists_map_path_eq hi η hη
    exact ⟨Piece.of hy (qmk η), rfl⟩
  rw [← he₀] at hv hne ⊢
  -- the tree of the bands
  have hloc := exists_nhds_loops_null (M := A.carrier)
  obtain ⟨C, hC, hT⟩ := exists_tree_middle F hloc x
  have hW : range (boundaryInclusion A) ⊆ cutSet C.collar := by
    rintro _ ⟨s, rfl⟩
    exact hC ▸ boundaryInclusion_mem_cut A F s
  let u : Piece x (range (boundaryInclusion A)) → Piece x C.surfaceᶜ :=
    Piece.ofSubset (hW.trans (cutSet_subset_compl C))
  have hu : ∀ {v w}, u v = u w → Piece.ofSubset hRO (ε v) = Piece.ofSubset hRO (ε w) := by
    intro v w h
    obtain ⟨y, hy, q, rfl⟩ := v.exists_of
    obtain ⟨z, hz, r, rfl⟩ := w.exists_of
    replace h : Piece.of (cutSet_subset_compl C (hW hy)) q =
      Piece.of (cutSet_subset_compl C (hW hz)) r := h
    obtain ⟨η, hη, rfl⟩ := Piece.of_eq_of_iff.1 h
    obtain ⟨η', hη', h'⟩ := exists_pushed C η hη (hW hy) (hW hz)
    have hO := mem_boundaryPart_of_path η' (fun t => hC ▸ hη' t) hy
    rw [← Path.Homotopic.Quotient.eq.2 h']
    exact congrArg (pieceMap i γ (mapsTo_image i (boundaryPart A F)))
      (Piece.of_trans (η'.source ▸ hO 0) (η'.target ▸ hO 1) q η' hO).symm
  obtain ⟨w, hw, hbw⟩ := exists_adj_between (C.isTree_graph hloc) fun h => hne (hu h)
  have hadj := C.preservesAdj (x₀ := x)
  have hΦ := (peripheral_injective_iff i γ).2 (hinj x)
  have hstab : stabilizer (FundamentalGroup M x₀) (Piece.ofSubset hRi (ε e₀)) =
      (peripheral i γ).range := he₀ ▸ stabilizer_of_range hi x γ
  obtain ⟨f⟩ := hT hw
  refine ⟨(stabilizer (FundamentalGroup A.carrier x) (u e₀) ⊓
    stabilizer (FundamentalGroup A.carrier x) w).map (peripheral i γ),
    isTorusGroup_of_mulEquiv ((Subgroup.equivMapOfInjective _ _ hΦ).symm.trans f), ?_, ?_, ?_⟩
  · rw [hstab]
    exact Subgroup.map_le_range _ _
  · intro k h0 h1
    obtain ⟨c, rfl⟩ : k ∈ (peripheral i γ).range := hstab ▸ mem_stabilizer_iff.2 (by
      rw [← Piece.ofSubset_smul, h0])
    rw [← pieceMap_smul] at h0 h1
    have key : ∀ {v}, ε (c • v) = ε v → c • u v = u v := fun {v} h => by
      rw [← Piece.ofSubset_smul, hε h]
    exact ⟨c, ⟨key h0, smul_eq_of_between (C.isTree_graph hloc) hadj (key h0) (key h1) hbw⟩, rfl⟩
  · rintro _ ⟨c, hc, rfl⟩
    rw [← pieceMap_smul]
    exact hu ((Piece.ofSubset_smul _ c e₀).trans hc.1)

end UniversalPairing
