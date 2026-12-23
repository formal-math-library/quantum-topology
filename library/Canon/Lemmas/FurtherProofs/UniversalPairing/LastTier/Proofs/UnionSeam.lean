/-
The boundary of a part of a closed three-manifold and the tree of its tori.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.SideUnion
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.UnionMirrorTree
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.Crossing
import Canon.Lemmas.FurtherProofs.UniversalPairing.VisibleTorus.Proofs.Side

/-!
# The boundary of a part in a union

A closed three-manifold is the union of two parts.  The first part is cut along a least family of
tori, and the second one belongs to one region.  We show that this is an instance of
`UniversalPairing.IsSeamMap`: a torus of the first part does not belong to its boundary, except for
the boundary tori.

## Main results

* `UniversalPairing.IsTorusSide.exists_leaf_of_le`: tori in the boundary are leaves.
* `UniversalPairing.exists_isSeamMap`: the components of the boundary and their vertices.
-/

open Set Function Topology MulAction BordismB FieldTheoryResults.UniversalPairing LowDimensionalTopology.Splitting
open scoped Manifold ContDiff
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece TwoSidedCut manifoldBoundary)

namespace UniversalPairing

/-- The points of a lifted component of the boundary have one vertex. -/
theorem exists_boundaryVertex {M : Type*} [TopologicalSpace M] {C : TwoSidedCut M} {x₀ : M}
    {W : Set M} (hW : W ⊆ manifoldBoundary 3 M) (hC : W ⊆ C.surfaceᶜ) (e : Piece x₀ W) :
    ∃ v, ∀ {y} (hy : y ∈ W) (γ : Path x₀ y), Piece.of hy (qmk γ) = e →
      boundaryVertex (hC hy) γ = v := by
  obtain ⟨z, hz, q, rfl⟩ := e.exists_of
  obtain ⟨δ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  refine ⟨boundaryVertex (hC hz) δ, fun {y} hy γ e => ?_⟩
  obtain ⟨η, hη, e⟩ := Piece.of_eq_of_iff.1 e
  have key (h : y ∈ torusBoundary M) (t) : η t ∈ torusBoundary M := subset_torusBoundary
    (isPreconnected_range η.continuous) (range_subset_iff.2 fun r => hW (hη r))
      ⟨y, ⟨0, η.source⟩, h⟩ ⟨t, rfl⟩
  have key' (h : z ∈ torusBoundary M) : y ∈ torusBoundary M := subset_torusBoundary
    (isPreconnected_range η.continuous) (range_subset_iff.2 fun r => hW (hη r))
      ⟨z, ⟨1, η.target⟩, h⟩ ⟨0, η.source⟩
  by_cases h : y ∈ torusBoundary M
  · have hz' : z ∈ torusBoundary M := by simpa using key h 1
    rw [boundaryVertex_of_mem _ h, boundaryVertex_of_mem _ hz']
    exact congrArg Sum.inr (Piece.of_eq_of_iff.2 ⟨η, key h, e⟩)
  · rw [boundaryVertex_of_notMem _ h, boundaryVertex_of_notMem _ (mt key' h)]
    exact congrArg Sum.inl (Piece.of_eq_of_iff.2 ⟨η, fun t => hC (hη t), e⟩)

namespace IsTorusSide

variable {S : BordismB.ClosedOrientedManifold 2} {A : SigmaManifold S} {C : TwoSidedCut A.carrier}
  {a : A.carrier} {ι : Type*} {s : ι → S.carrier} {g : ∀ k, Path a (boundaryInclusion A (s k))}
  (h : IsTorusSide C g) [ConnectedSpace A.carrier] [Nonempty S.carrier]
  {t : S.carrier} (hfin : ¬ (FundamentalGroup.map (boundaryInclusion A) t).range.FiniteIndex)
include h

/-- The groups of the leaves are commutative. -/
theorem commute_of_leaf {b : Piece a (torusBoundary A.carrier)} {k l : FundamentalGroup A.carrier a}
    (hk : k • b = b) (hl : l • b = b) : Commute k l := by
  have hT := h.isTorusTree
  have hb : h.tree.Adj (.inr b) _ := torusTree_adj_inr.2 rfl
  have key {k : FundamentalGroup A.carrier a} (hk : k • b = b) : k • _ = _ :=
    torusTree_adj_inr.1 (by simpa only [Sum.smul_inr, hk] using hT.smul_adj k hb)
  exact hT.isCommutativeTree.commute hb k l (congrArg Sum.inr hk) (key hk) (congrArg Sum.inr hl)
    (key hl)

include hfin

/-- **Tori in the boundary.**  If the group of an edge keeps a lifted component of the boundary,
then this component is a torus, and its leaf is an end of the edge. -/
theorem exists_leaf_of_le {v w : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)}
    (hvw : h.tree.Adj v w) {y : A.carrier} (hy : y ∈ range (boundaryInclusion A)) {γ : Path a y}
    (hle : stabilizer (FundamentalGroup A.carrier a) v ⊓ stabilizer _ w ≤
      stabilizer _ (Piece.of hy (qmk γ))) : ∃ hy' : y ∈ torusBoundary A.carrier,
        .inr (Piece.of hy' (qmk γ)) = v ∨ .inr (Piece.of hy' (qmk γ)) = w := by
  have hr : range (boundaryInclusion A) = manifoldBoundary 3 A.carrier := range_boundaryMap A
  have hT := h.isTorusTree
  have hle' : stabilizer (FundamentalGroup A.carrier a) v ⊓ stabilizer _ w ≤
      stabilizer (FundamentalGroup A.carrier a) (Piece.of (hr.subset hy) (qmk γ)) := fun g hg =>
    (Piece.ofSubset_smul hr.subset g _).symm.trans (congrArg _ (hle hg))
  obtain ⟨e⟩ := hT.edge hvw
  have hy' : y ∈ torusBoundary A.carrier := mem_torusBoundary_of_range_le
    isOrientableManifold_carrier h.isPi1Injective (hr.subset hy) γ
    (f := (Subgroup.subtype _).comp e.symm.toMonoidHom)
    ((Subgroup.subtype_injective _).comp e.symm.injective) (by
      rintro _ ⟨p, rfl⟩
      exact hle' (e.symm p).2)
  refine ⟨hy', ?_⟩
  by_contra! hne
  set b := Piece.of hy' (qmk γ) with hb
  have hleb : ∀ g ∈ stabilizer (FundamentalGroup A.carrier a) v ⊓ stabilizer _ w, g • b = b :=
    fun g hg => (stabilizer_of_torusBoundary hy' (qmk γ)).ge (hle' hg)
  obtain ⟨x, hx, x', hx', hx1, hx1', hxx⟩ := (hT.isTorusGroup hvw).exists_ne
  -- an end of the edge that is not next to the leaf
  obtain ⟨q, hLq, hqb, hq⟩ : ∃ q, (∀ g ∈ stabilizer (FundamentalGroup A.carrier a) v ⊓
      stabilizer _ w, g • q = q) ∧ .inr b ≠ q ∧ ¬ h.tree.Adj (.inr b) q := by
    by_cases hv : h.tree.Adj (.inr b) v
    · refine ⟨w, fun g hg => hg.2, hne.2, fun hw => hvw.ne ?_⟩
      rw [torusTree_adj_inr.1 hv, torusTree_adj_inr.1 hw]
    · exact ⟨v, fun g hg => hg.1, hne.1, hv⟩
  obtain ⟨z, hz, hzb⟩ := exists_adj_between hT.isTree hqb
  obtain ⟨u, hu, hub⟩ := exists_adj_between hT.isTree (p := z) (q := q) fun e => hq (e ▸ hz)
  have hne' : .inr b ≠ u := by
    rintro rfl
    have h1 : h.tree.dist (.inr b) z + h.tree.dist z q = h.tree.dist (.inr b) q := hzb
    have h2 : h.tree.dist z (.inr b) + h.tree.dist (.inr b) q = h.tree.dist z q := hub
    rw [SimpleGraph.dist_eq_one_iff_adj.2 hz] at h1
    rw [SimpleGraph.dist_eq_one_iff_adj.2 hu] at h2
    omega
  have hfix : ∀ g ∈ stabilizer (FundamentalGroup A.carrier a) v ⊓ stabilizer _ w, g • z = z ∧
      g • (.inr b : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)) = .inr b ∧ g • u = u :=
    fun g hg => by
      have hadj : Canon.TreeSplitting.PreservesAdj (FundamentalGroup A.carrier a) h.tree :=
        fun g _ _ => hT.smul_adj g
      have h1 := smul_eq_of_between hT.isTree hadj (congrArg Sum.inr (hleb g hg)) (hLq g hg) hzb
      exact ⟨h1, congrArg Sum.inr (hleb g hg), smul_eq_of_between hT.isTree hadj h1 (hLq g hg) hub⟩
  obtain ⟨hxz, hxb, hxu⟩ := hfix x hx
  obtain ⟨hxz', hxb', hxu'⟩ := hfix x' hx'
  rcases h.mem_boundaryVertices_or z with h1 | h1 | ⟨t, h1⟩ | h1
  · exact hne' ((h.isCuspVertex h1).eq_of_smul_eq hz.symm hu hx1 hxz hxb hxu)
  · exact hne' (h1.eq_of_smul_eq hz.symm hu hx1 hxz hxb hxu)
  · exact hxx ((h1.mk_eq_mk hz.symm hu hne' hx1 hxz hxb hxu).trans
      (h1.mk_eq_mk hz.symm hu hne' hx1' hxz' hxb' hxu').symm)
  · obtain ⟨⟨k, -, rfl, -⟩, -⟩ := h1.exists_swap hT hz.symm hu hne'
    exact hxx (h.mk_eq_mk_of_tori hfin (c := k • b) (fun e => hne' (congrArg Sum.inr e)) hx1 hx1'
      (hleb x hx) (Sum.inr_injective hxu) (hleb x' hx') (Sum.inr_injective hxu'))

end IsTorusSide

section Union

variable {S : ClosedOrientedManifold 2} {A : Bool → SigmaManifold S} {x y : Bool}
  {a' : EuclideanHalfSpace 1 × S.carrier → (A x).carrier}
  {b' : EuclideanHalfSpace 1 × S.carrier → (A y).carrier} {X : ClosedOrientedManifold 3}
  {i : (A x).carrier → X.carrier} {j : (A y).carrier → X.carrier}
  (h : (A x).IsUnionAlong (A y) a' b' X i j) [ConnectedSpace X.carrier]
  [∀ x, ConnectedSpace (A x).carrier] [Nonempty S.carrier]
  (hinj : ∀ x s, Injective (FundamentalGroup.map (boundaryInclusion (A x)) s))
  {C : TwoSidedCut (A x).carrier} {p : (A x).carrier} {ι : Type*} {s : ι → S.carrier}
  {g : ∀ k, Path p (boundaryInclusion (A x) (s k))} (hA : IsTorusSide C g) {t : S.carrier}
  (hfin : ¬ (FundamentalGroup.map (boundaryInclusion (A x)) t).range.FiniteIndex)
  (htree : IsSurfaceTree (FundamentalGroup X.carrier (unionLeft h p))
    (seamGraph (range (unionLeft h)) (range (unionRight h)) (unionLeft h p)))
include hinj hfin htree

/-- **The boundary of a part of a closed manifold**, and the regions of the other parts. -/
theorem exists_isSeamMap {Q : Type*} [MulAction (FundamentalGroup X.carrier (unionLeft h p)) Q]
    {r : Piece p C.surfaceᶜ ⊕ Piece p (torusBoundary (A x).carrier) → Q}
    {ρ : Piece (unionLeft h p) (range (unionRight h)) → Q}
    (hρ : ∀ (g : FundamentalGroup X.carrier (unionLeft h p)) v, ρ (g • v) = g • ρ v)
    (hr : ∀ (s : S.carrier) (γ : Path p (boundaryInclusion (A x) s)),
      r (boundaryVertex (hA.range_subset_compl (mem_range_self s)) γ) =
        ρ (Piece.of ((unionLeft_mem_range h).2 (mem_range_self s))
          (qmk (γ.map (unionLeft h).continuous)))) :
    ∃ τ : Piece p (range (boundaryInclusion (A x))) →
        Piece p C.surfaceᶜ ⊕ Piece p (torusBoundary (A x).carrier),
      (∀ {y} (hy : y ∈ range (boundaryInclusion (A x))) (γ : Path p y),
        τ (Piece.of hy (qmk γ)) = boundaryVertex (hA.range_subset_compl hy) γ) ∧
      IsSeamMap (FundamentalGroup.map (unionLeft h) p) hA.tree r
        (seamGraph (range (unionLeft h)) (range (unionRight h)) (unionLeft h p)) (leftVertex h p)
        (edgeLeft h (.refl _)) τ := by
  have hb : range (boundaryInclusion (A x)) ⊆ manifoldBoundary 3 (A x).carrier :=
    (range_boundaryMap (A x)).subset
  choose τ hτ using exists_boundaryVertex (x₀ := p) hb hA.range_subset_compl
  have hm := isVertexModel_leftVertex (h := h) hinj (p := p)
  have hrep (e : Piece p (range (boundaryInclusion (A x)))) : ∃ (s : S.carrier)
      (γ : Path p (boundaryInclusion (A x) s)), Piece.of (mem_range_self s) (qmk γ) = e := by
    obtain ⟨_, ⟨s, rfl⟩, q, rfl⟩ := e.exists_of
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
    exact ⟨s, γ, rfl⟩
  have key (e) : ∃ v, edgeLeft h (.refl _) e = .inr v ∧ r (τ e) = ρ v := by
    obtain ⟨s, γ, rfl⟩ := hrep e
    refine ⟨_, rfl, ?_⟩
    rw [← hτ _ _ γ rfl, hr]
    exact congrArg ρ (congrArg (Piece.of _) (Path.Homotopic.Quotient.refl_trans _).symm)
  refine ⟨τ, fun hy γ => (hτ _ hy γ rfl).symm, hm, htree.isTree, htree.adj_smul, ?_, ?_, ?_, ?_⟩
  · intro e e' g hg
    obtain ⟨v, hv, hv'⟩ := key e
    obtain ⟨w, hw, hw'⟩ := key e'
    rw [hv, hw] at hg
    exact hv'.trans ((congrArg ρ (Sum.inr_injective hg)).trans
      ((hρ g w).trans (congrArg (g • ·) hw'.symm)))
  · intro g e he
    exact Sum.inl_ne_inr he
  · intro e z hz
    obtain ⟨v, hv, -⟩ := key e
    rw [hv] at hz
    obtain ⟨_, _, _, _, -, rfl⟩ := seamGraph_adj_inr.1 hz
    exact exists_smul_leftVertex _
  · intro v w z hvw hz
    have hzo : (stabilizer (FundamentalGroup (A x).carrier p) v ⊓ stabilizer _ w).map
        (FundamentalGroup.map (unionLeft h) p) ≤ stabilizer _ (leftVertex h p) :=
      (Subgroup.map_le_range _ _).trans hm.range_eq.le
    by_cases hne : leftVertex h p = z
    · exact .inl hne.symm
    obtain ⟨_, hu, hub⟩ := exists_adj_between htree.isTree hne
    obtain ⟨e, rfl⟩ := hm.adj_iff.1 hu
    have hzu : (stabilizer (FundamentalGroup (A x).carrier p) v ⊓ stabilizer _ w).map
        (FundamentalGroup.map (unionLeft h) p) ≤
          stabilizer _ (edgeLeft h (.refl (unionLeft h p)) e) := fun g hg =>
      smul_eq_of_between htree.isTree htree.adj_smul (hzo hg) (hz hg) hub
    have hL := (isTorusGroup_map_iff hm.injective).2 (hA.isTorusTree.isTorusGroup hvw)
    have hadj := hm.adj e
    refine .inr ⟨e, ?_, ?_⟩
    · by_contra hez
      obtain ⟨u, hu', hub'⟩ := exists_adj_between htree.isTree hez
      have huo : leftVertex h p ≠ u := by
        rintro rfl
        have h1 := SimpleGraph.dist_eq_one_iff_adj.2 hadj
        have h2 := SimpleGraph.dist_eq_one_iff_adj.2 hu'
        unfold Between at hub hub'
        omega
      obtain ⟨g, hg, k, hk, hg1, hk1, hgk⟩ := hL.exists_ne
      have hfix : ∀ g ∈ (stabilizer (FundamentalGroup (A x).carrier p) v ⊓ stabilizer _ w).map
          (FundamentalGroup.map (unionLeft h) p), g ∈ stabilizer _ (edgeLeft h (.refl _) e) ⊓
            stabilizer _ (leftVertex h p) ⊓ stabilizer _ u := fun g hg =>
        ⟨⟨hzu hg, hzo hg⟩, smul_eq_of_between htree.isTree htree.adj_smul (hzu hg) (hz hg) hub'⟩
      refine hgk (htree.mk_eq_mk hadj.symm hu' huo ?_ hg1 hk1 (hfix g hg) (hfix k hk))
      exact (htree.isTorusGroup_or hadj.symm).resolve_right fun h1 =>
        hL.not_isCyclic (h1 _ (le_inf hzu hzo) fun x hx y hy => hL.commute hx hy)
    · obtain ⟨s, γ, rfl⟩ := hrep e
      obtain ⟨hs, h1⟩ := hA.exists_leaf_of_le hfin hvw (mem_range_self s) (γ := γ) fun g hg =>
        hm.map_mem_stabilizer.1 (hzu ⟨g, hg, rfl⟩)
      rw [← hτ _ _ γ rfl, boundaryVertex_of_mem _ hs]
      exact ⟨h1, fun k hk l hl => hA.commute_of_leaf (Sum.inr_injective hk) (Sum.inr_injective hl)⟩

end Union

end UniversalPairing
