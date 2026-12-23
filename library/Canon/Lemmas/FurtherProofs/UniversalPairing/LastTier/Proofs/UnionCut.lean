/-
Trees of tori of closed unions that contain the tori of a part.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.ClosedUnion
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.Side
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.UnionRegions

/-!
# The tori of a part in the tree of a union

Let a closed union of two three-manifolds `A` and `B` along an incompressible surface contain
incompressible tori, and let `A` be cut along a least family of tori.  These tori, and those in the
boundary of `A`, are incompressible tori of the union.  No component of their complement has a
commutative group, as it contains a piece of `A` or the manifold `B`.  So they belong to a family of
tori whose tree has the same kinds of vertices as the trees of tori of the two parts.

## Main results

* `UniversalPairing.exists_not_commute_of_part`: loops of a part in a region of a larger space.
* `UniversalPairing.IsTorusSide.exists_not_commute_of_piece`: the groups of the pieces of `A`.
* `UniversalPairing.IsTorusSide.exists_tori`: the tori of `A` in the union.
* `UniversalPairing.IsTorusSide.exists_not_commute_of_region`: their complement.
* `UniversalPairing.IsTorusSide.exists_cut`: the tree.
-/

noncomputable section

open BordismB Function MulAction Set Topology FieldTheoryResults.UniversalPairing
open Canon (Piece TwoSidedCut)
open LowDimensionalTopology.Chambers NormalSurfaces NormalSurfaces.TorusUniqueness
open Manifold3 (IsTorusDecomposition)
open Path.Homotopic.Quotient renaming mk → qmk
open scoped Manifold ContDiff

namespace UniversalPairing

/-- Loops in a set that do not commute give elements that keep a lift of the set and do not
commute. -/
theorem exists_not_commute_of_loops {M : Type*} [TopologicalSpace M] {W : Set M} {x y : M}
    (hy : y ∈ W) {p q : Path y y} (hp : ∀ t, p t ∈ W) (hq : ∀ t, q t ∈ W)
    (hpq : ¬ Commute (FundamentalGroup.fromPath (qmk p)) (FundamentalGroup.fromPath (qmk q)))
    (γ : Path x y) : ∃ g k : FundamentalGroup M x, g • Piece.of hy (qmk γ) = Piece.of hy (qmk γ) ∧
      k • Piece.of hy (qmk γ) = Piece.of hy (qmk γ) ∧ ¬ Commute g k := by
  let e := (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm
  have key {l : Path y y} (hl : ∀ t, l t ∈ W) :
      e (.fromPath (qmk l)) • Piece.of hy (qmk γ) = Piece.of hy (qmk γ) :=
    (Piece.smul_mk_eq_iff _ _ γ).2 ⟨.fromPath (qmk ⟨⟨fun t => ⟨l t, hl t⟩, by fun_prop⟩,
      Subtype.ext l.source, Subtype.ext l.target⟩), rfl⟩
  exact ⟨_, _, key hp, key hq, fun h => hpq (by simpa [e] using h.map e.symm)⟩

variable {S : ClosedOrientedManifold 2} {A B : SigmaManifold S}

/-- **Loops are pushed off the boundary**, and they stay off a closed set in the interior. -/
theorem exists_loop_off_boundary {K : Set A.carrier} (hK : IsClosed K)
    (hKb : ∀ s, boundaryInclusion A s ∉ K) {x : A.carrier} {l : Path x x} (hl : ∀ t, l t ∉ K) :
    ∃ l' : Path x x, qmk l' = qmk l ∧
      ∀ t, l' t ∉ K ∧ (l' t = x ∨ ∀ s, l' t ≠ boundaryInclusion A s) := by
  obtain ⟨f, H, hHK, hHb⟩ := exists_boundaryPush hK hKb
  have hx : x ∉ K := l.source ▸ hl 0
  obtain ⟨τ, hτ, hl'⟩ : ∃ τ : Path x (f x),
      (∀ u, τ u ∉ K ∧ (τ u = x ∨ ∀ s, τ u ≠ boundaryInclusion A s)) ∧
        (qmk τ).trans ((qmk l).map f) = (qmk l).trans (qmk τ) := by
    refine ⟨H.evalAt x, fun u => ⟨hHK x hx u, ?_⟩, Canon.evalAt_trans_map H (qmk l)⟩
    obtain rfl | hu := eq_or_ne u 0
    exacts [.inl (H.apply_zero x), .inr (hHb u hu x)]
  refine ⟨τ.trans ((l.map f.continuous).trans τ.symm), ?_, fun t => ?_⟩
  · refine (Path.Homotopic.Quotient.trans_assoc (qmk τ) ((qmk l).map f) (qmk τ).symm).symm.trans ?_
    rw [hl', Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
  · have ht := mem_range_self (f := τ.trans ((l.map f.continuous).trans τ.symm)) t
    rw [Path.trans_range, Path.trans_range, Path.symm_range] at ht
    rcases ht with ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩ <;> rw [← hu]
    · exact hτ u
    · exact H.apply_one (l u) ▸ ⟨hHK _ (hl u) 1, .inr (hHb 1 one_ne_zero (l u))⟩
    · exact hτ u

/-- **Loops in a part** that do not commute, seen in a larger space: they keep a lift of the
complement of a closed set that meets the part in a surface and in the boundary. -/
theorem exists_not_commute_of_part {M : Type*} [TopologicalSpace M] {f : C(A.carrier, M)}
    {x : A.carrier} (hf : Injective (FundamentalGroup.map f x)) {K : Set A.carrier}
    (hK : IsClosed K) (hKb : ∀ s, boundaryInclusion A s ∉ K) {N : Set M}
    (hN : ∀ z, f z ∈ N → z ∈ K ∨ ∃ s, z = boundaryInclusion A s) {p q : Path x x}
    (hp : ∀ t, p t ∉ K) (hq : ∀ t, q t ∉ K)
    (hpq : ¬ Commute (FundamentalGroup.fromPath (qmk p)) (FundamentalGroup.fromPath (qmk q)))
    (hx : f x ∈ Nᶜ) {y : M} (γ : Path y (f x)) : ∃ g k : FundamentalGroup M y,
      g • Piece.of hx (qmk γ) = Piece.of hx (qmk γ) ∧
        k • Piece.of hx (qmk γ) = Piece.of hx (qmk γ) ∧ ¬ Commute g k := by
  obtain ⟨p', hpp', hp'⟩ := exists_loop_off_boundary hK hKb hp
  obtain ⟨q', hqq', hq'⟩ := exists_loop_off_boundary hK hKb hq
  have key {l : Path x x} (hl : ∀ t, l t ∉ K ∧ (l t = x ∨ ∀ s, l t ≠ boundaryInclusion A s)) (t) :
      l.map f.continuous t ∈ Nᶜ := fun ht => by
    rcases hN _ ht with h | ⟨s, hs⟩
    · exact (hl t).1 h
    · exact (hl t).2.elim (fun h => hx (h ▸ ht)) fun h => h s hs
  refine exists_not_commute_of_loops hx (key hp') (key hq') (fun h => hpq ?_) γ
  rw [← hpp', ← hqq']
  refine hf ?_
  rw [map_mul, map_mul]
  exact h

section Side

variable {C : TwoSidedCut A.carrier} {a : A.carrier} {ι : Type*} {s : ι → S.carrier}
  {g : ∀ k, Path a (boundaryInclusion A (s k))}

/-- **Loops off a least cut** that do not commute. -/
theorem IsTorusSide.exists_loops [Nonempty S.carrier] [ConnectedSpace A.carrier]
    (hA : IsTorusSide C g) {x : A.carrier} (hx : x ∈ C.surfaceᶜ) :
    ∃ p q : Path x x, (∀ t, p t ∉ C.surface) ∧ (∀ t, q t ∉ C.surface) ∧
      ¬ Commute (FundamentalGroup.fromPath (qmk p)) (FundamentalGroup.fromPath (qmk q)) := by
  have := secondCountableTopology_carrier A
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) A.carrier
  have : PathConnectedSpace A.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨z, hz, γ, hv⟩ := exists_rep (Piece.of hx (qmk (Path.refl x)))
  have hor : Manifold.IsOrientableB (𝓡∂ 3) A.carrier := ⟨A.orientation⟩
  have hP := hA.isLeastCut.isTorusPiece hor hA.isIrreducible hA.isPi1Injective
    IsTorusSide.nonempty_boundary hz
  have hnc : ∃ c d : FundamentalGroup A.carrier x, ¬ Commute c d := by
    obtain ⟨c, d, hcd⟩ := hA.exists_not_commute
    let e := FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath a x)
    exact ⟨e c, e d, fun h => hcd (by simpa using h.map e.symm)⟩
  obtain ⟨c, d, hcd⟩ := hA.isLeastCut.exists_not_commute hor hA.isIrreducible hA.isPi1Injective
    IsTorusSide.nonempty_boundary hnc hz
  have key (c) : ∃ p : Path x x, (∀ t, p t ∉ C.surface) ∧
      pieceHom hz γ c = FundamentalGroup.fromPath (qmk p) := by
    have h1 := pieceHom_smul hz γ c
    rw [← hv] at h1
    obtain ⟨η, hη, h2⟩ := (smul_of_eq_of_iff hx hx _ _ _).1 h1
    exact ⟨η, hη, h2.trans (by simp [Path.Homotopic.Quotient.mk_trans])⟩
  obtain ⟨p, hp, hcp⟩ := key c
  obtain ⟨q, hq, hdq⟩ := key d
  refine ⟨p, q, hp, hq, fun h => hcd (hP.pieceHom_injective hz γ ?_)⟩
  rw [map_mul, map_mul, hcp, hdq]
  exact h

/-- **The groups of the pieces** of a least cut are not commutative. -/
theorem IsTorusSide.exists_not_commute_of_piece [Nonempty S.carrier] [ConnectedSpace A.carrier]
    (hA : IsTorusSide C g) (v : Piece a C.surfaceᶜ) :
    ∃ c d : FundamentalGroup A.carrier a, c • v = v ∧ d • v = v ∧ ¬ Commute c d := by
  obtain ⟨x, hx, q, rfl⟩ := v.exists_of
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  obtain ⟨p, q, hp, hq, hpq⟩ := hA.exists_loops hx
  exact exists_not_commute_of_loops hx hp hq hpq γ

end Side

section Tori

/-- The tori of a decomposition are incompressible tori off the boundary. -/
theorem isInnerTorus_of_mem {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {𝒯 : Set (Set M)}
    (h : IsTorusDecomposition (𝓡∂ 3) 𝒯) {T : Set M} (hT : T ∈ 𝒯) : IsInnerTorus T := by
  have hinc := fun T hT => TorusFamily.isIncompressibleTorus_of_mem (T := T) h hT
  obtain ⟨c, hc, h0, -⟩ := TorusFamily.exists_collar h
  obtain ⟨φ⟩ := TorusFamily.nonempty_homeomorph (hinc T hT)
  have hφ : range (Subtype.val ∘ φ) = T := (φ.surjective.range_comp _).trans Subtype.range_coe
  obtain ⟨j, hj, hjφ, -⟩ := exists_isOpenEmbedding_torus (TorusFamily.finite h)
    (TorusFamily.pairwiseDisjoint h) hinc hT (continuous_subtype_val.comp φ.continuous)
    (Subtype.val_injective.comp φ.injective) hφ
  refine ⟨⟨c ∘ Prod.map j id, hc.comp (hj.prodMap .id), ?_, ?_⟩,
    TorusFamily.isPi1Injective (hinc T hT)⟩
  · rw [TopManifold.other_manifoldInterior_eq_modelInterior]
    exact (range_comp_subset_range _ _).trans
      (Manifold3.GeometricDecompositionUniqueness.range_subset_interior (TorusFamily.finite h)
        (TorusFamily.pairwiseDisjoint h) hinc hc)
  · exact (congrArg range (funext fun k => (h0 (j k)).trans (hjφ k))).trans hφ

variable {C : TwoSidedCut A.carrier} {a : A.carrier} {ι : Type*} {s : ι → S.carrier}
  {g : ∀ k, Path a (boundaryInclusion A (s k))}
  {α : EuclideanHalfSpace 1 × S.carrier → A.carrier}
  {β : EuclideanHalfSpace 1 × S.carrier → B.carrier} {X : ClosedOrientedManifold 3}
  {i : A.carrier → X.carrier} {j : B.carrier → X.carrier} (h : A.IsUnionAlong B α β X i j)
  (hA : IsTorusSide C g) (hSB : ∀ p, Injective (FundamentalGroup.map (boundaryInclusion B) p))
include h hA hSB

/-- **The tori of a part of a union**, those of a least cut and those in the boundary. -/
theorem IsTorusSide.exists_tori : ∃ 𝒰 : Set (Set X.carrier), 𝒰.Finite ∧ 𝒰.PairwiseDisjoint id ∧
    (∀ T ∈ 𝒰, IsInnerTorus T) ∧ ⋃₀ 𝒰 = i '' (C.surface ∪ torusBoundary A.carrier) := by
  have := secondCountableTopology_carrier A
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  obtain ⟨𝒯, h𝒯, -, hC⟩ := hA.isLeastCut
  let K (p : S.carrier) : Set A.carrier := boundaryInclusion A '' connectedComponent p
  let 𝒦 : Set (Set A.carrier) := K '' {p | Nonempty (connectedComponent p ≃ₜ Circle × Circle)}
  have h𝒦 : ⋃₀ 𝒦 = torusBoundary A.carrier := by
    ext y
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, z, hz, rfl⟩
      exact boundaryInclusion_mem_torusBoundary_iff.2 (connectedComponent_eq hz ▸ hp)
    · intro hy
      obtain ⟨p, rfl⟩ := (range_boundaryMap A).superset hy.1
      exact ⟨K p, ⟨p, boundaryInclusion_mem_torusBoundary_iff.1 hy, rfl⟩, p,
        mem_connectedComponent, rfl⟩
  have hinj := h.2.2.2.2.1
  refine ⟨image i '' (𝒯 ∪ 𝒦), ?_, ?_, ?_, ?_⟩
  · have : Finite (ConnectedComponents S.carrier) := finite_of_compact_of_discrete
    refine ((TorusFamily.finite h𝒯).union ((finite_range fun k : ConnectedComponents S.carrier =>
      boundaryInclusion A '' ((↑) ⁻¹' {k})).subset ?_)).image _
    rintro _ ⟨p, -, rfl⟩
    exact ⟨p, congrArg _ connectedComponents_preimage_singleton⟩
  · have hd : (𝒯 ∪ 𝒦).PairwiseDisjoint id := by
      refine pairwiseDisjoint_union.2 ⟨TorusFamily.pairwiseDisjoint h𝒯, ?_, ?_⟩
      · rintro _ ⟨p, -, rfl⟩ _ ⟨q, -, rfl⟩ hne
        exact disjoint_image_of_injective A.isBoundary_boundaryMap.2.1.injective
          (connectedComponent_disjoint fun e => hne (congrArg (boundaryInclusion A '' ·) e))
      · exact fun T hT L hL _ => disjoint_left.2 fun y hy hyL =>
          torusBoundary_subset_compl hA.range_subset_interior (h𝒦.subset ⟨L, hL, hyL⟩)
            (hC.superset ⟨T, hT, hy⟩)
    rintro _ ⟨T, hT, rfl⟩ _ ⟨T', hT', rfl⟩ hne
    exact disjoint_image_of_injective hinj (hd hT hT' (ne_of_apply_ne _ hne))
  · rintro _ ⟨T, hT | ⟨p, ⟨e⟩, rfl⟩, rfl⟩
    exacts [isInnerTorus_image h hA.injective_map hSB (isInnerTorus_of_mem h𝒯 hT),
      isInnerTorus_component h hA.injective_map hSB e]
  · rw [← image_sUnion, sUnion_union, h𝒦, hC]

/-- **The regions of a union** off the tori of a part have groups that are not commutative. -/
theorem IsTorusSide.exists_not_commute_of_region [Nonempty S.carrier] [ConnectedSpace A.carrier]
    [ConnectedSpace B.carrier] {b : B.carrier}
    (hB : ∃ c d : FundamentalGroup B.carrier b, ¬ Commute c d) {x : X.carrier}
    (w : Piece x (i '' (C.surface ∪ torusBoundary A.carrier))ᶜ) :
    ∃ c d : FundamentalGroup X.carrier x, c • w = w ∧ d • w = w ∧ ¬ Commute c d := by
  obtain ⟨y, hy, q, rfl⟩ := w.exists_of
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  have hinj := injective_map_union h hA.injective_map hSB
  rcases h.2.2.2.2.2.2.1.symm.subset (mem_univ y) with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · obtain ⟨p, q, hp, hq, hpq⟩ := hA.exists_loops fun hz : z ∈ C.surface => hy ⟨z, .inl hz, rfl⟩
    refine exists_not_commute_of_part (f := unionLeft h) (hinj.1 z) C.isCompact.isClosed
      (fun s => cutSet_subset_compl C (hA.isLeastCut.boundaryInclusion_mem s)) (fun z hz => ?_)
      hp hq hpq hy γ
    refine ((h.2.2.2.2.1.mem_set_image (a := z)).1 hz).imp_right fun hz => ?_
    obtain ⟨s, hs⟩ := (range_boundaryMap A).superset hz.1
    exact ⟨s, hs.symm⟩
  · have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) B.carrier
    have : PathConnectedSpace B.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    obtain ⟨c, d, hcd⟩ := hB
    let e := FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath b z)
    obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (e c).toPath
    obtain ⟨q, hq⟩ := Path.Homotopic.Quotient.mk_surjective (e d).toPath
    refine exists_not_commute_of_part (f := unionRight h) (hinj.2 z) isClosed_empty
      (fun _ => notMem_empty _) (fun z hz => .inr ?_) (p := p) (q := q) (fun _ => notMem_empty _)
      (fun _ => notMem_empty _) (fun h => hcd ?_) hy γ
    · obtain ⟨y, -, hyz⟩ := hz
      obtain ⟨s, -, hs⟩ := (h.2.2.2.2.2.2.2.1 _ _).1 hyz
      exact ⟨s, hs⟩
    · rw [hp, hq] at h
      exact (by simpa using h.map e.symm : Commute c d)

/-- **A tree of tori of a union that contains the tori of a part.** -/
theorem IsTorusSide.exists_cut [Nonempty S.carrier] [ConnectedSpace A.carrier]
    [ConnectedSpace B.carrier] {b : B.carrier}
    (hB : ∃ c d : FundamentalGroup B.carrier b, ¬ Commute c d) (hX : IsToral X) (x : X.carrier) :
    ∃ D : TwoSidedCut X.carrier, i '' (C.surface ∪ torusBoundary A.carrier) ⊆ D.surface ∧
      IsClopen (Subtype.val ⁻¹' (i '' (C.surface ∪ torusBoundary A.carrier)) : Set D.surface) ∧
      IsTorusTree (FundamentalGroup X.carrier x) (D.graph x) ∧
      (∀ v, IsLatticeVertex (FundamentalGroup X.carrier x) (D.graph x) v ∨
        (∃ t : FundamentalGroup X.carrier x, IsSeifertVertex (D.graph x) v t) ∨
          IsKleinVertex (FundamentalGroup X.carrier x) (D.graph x) v) ∧
      ∀ ⦃v w⦄, (D.graph x).Adj v w → IsKleinVertex (FundamentalGroup X.carrier x) (D.graph x) v →
        ¬ IsKleinVertex (FundamentalGroup X.carrier x) (D.graph x) w := by
  have := hX.connectedSpace
  obtain ⟨F, hF⟩ := hX.exists_isInnerTorus
  obtain ⟨𝒰, hfin, hd, hU, hN⟩ := hA.exists_tori h hSB
  rw [← hN]
  exact exists_cut_isTorusTree ⟨X.orientation⟩ hX.isIrreducible hF (hX.not_isSolvable x) hfin hd hU
    (hN ▸ hA.exists_not_commute_of_region h hSB hB)

end Tori

end UniversalPairing
