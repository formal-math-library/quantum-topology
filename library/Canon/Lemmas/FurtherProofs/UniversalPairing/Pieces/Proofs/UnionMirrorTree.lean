/-
The tree of a union of two manifolds that look the same from their boundary has mirror images.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.ClosedUnion
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.OuterArcs
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.MirrorTree
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.OuterSides
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.SeamTies
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusCount.Proofs.CommonClass
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusCount.Proofs.EdgeLarge
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusCount.Proofs.UnionTori
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.ExistsSide

/-!
# The tree of a union of similar manifolds

A closed three-manifold is the union of two irreducible manifolds with the same incompressible
boundary, whose pieces at the boundary have corresponding path classes.  The tree of the common
boundary has mirror images: a path through one side at the boundary is continued by its image on the
other side.  So the tree is a surface tree, as for the double of one manifold.

## Main results

* `UniversalPairing.exists_torus_union`: different outer pieces are separated by a torus.
* `UniversalPairing.isMirrorTree_union`: the tree of one union.
* `UniversalPairing.isSurfaceTree_union`: the trees of all unions of two manifolds.
-/

open BordismB Function MulAction NormalSurfaces.TorusUniqueness Set Topology
open FieldTheoryResults.UniversalPairing
open Canon (Piece TwoSidedCut)

open scoped Manifold

noncomputable section

namespace UniversalPairing

/-- **Tori between outer pieces at a vertex**, from subgroups that belong to the edges there: the
edge `e` has the ends `s e` and `t e`, and it is in the outer piece `o e` at `s e`. -/
theorem exists_torus_of_edges {G V E W : Type*} [Group G] [MulAction G V] [MulAction G E]
    {out : V → V → W} {s t : E → V} {o : E → W}
    (hs : ∀ (g : G) e, s (g • e) = g • s e) (ht : ∀ (g : G) e, t (g • e) = g • t e)
    (hst : ∀ e e', s e = s e' → t e = t e' → e = e') (hout : ∀ e, out (s e) (t e) = o e) {e e' : E}
    (hv : s e = s e') {L : Subgroup G} (hLv : L ≤ stabilizer G (s e))
    (hL : ∀ k : G, k • e = e → k • e' = e' → k ∈ L) (ho : ∀ y ∈ L, o (y • e) = o e) :
    stabilizer G (s e) ⊓ stabilizer G (t e) ⊓ stabilizer G (t e') ≤ L ∧
      ∀ y ∈ L, out (s e) (y • t e) = out (s e) (t e) := by
  refine ⟨fun k hk => hL k (hst _ _ ((hs k e).trans hk.1.1) ((ht k e).trans hk.1.2))
    (hst _ _ ((hs k e').trans ?_) ((ht k e').trans hk.2)), fun y hy => ?_⟩
  · rw [← hv]
    exact hk.1.1
  · have h := hout (y • e)
    rwa [hs, ht, mem_stabilizer_iff.1 (hLv hy), ho y hy, ← hout e] at h

variable {S : ClosedOrientedManifold 2} {A B : SigmaManifold S}
  {a : EuclideanHalfSpace 1 × S.carrier → A.carrier}
  {b : EuclideanHalfSpace 1 × S.carrier → B.carrier} {X : ClosedOrientedManifold 3}
  {i : A.carrier → X.carrier} {j : B.carrier → X.carrier} (h : A.IsUnionAlong B a b X i j)
  {F : TopBandFamily A.carrier} {F' : TopBandFamily B.carrier}

/-- **Different outer pieces of a union** are separated by a torus. -/
theorem exists_torus_union [ConnectedSpace A.carrier] [ConnectedSpace B.carrier]
    [ConnectedSpace X.carrier]
    (hSA : ∀ p, Injective (FundamentalGroup.map (boundaryInclusion A) p))
    (hSB : ∀ p, Injective (FundamentalGroup.map (boundaryInclusion B) p)) {x₀ : X.carrier}
    {v w u : Piece x₀ (range i) ⊕ Piece x₀ (range j)}
    (hvw : (seamGraph (range i) (range j) x₀).Adj v w)
    (hvu : (seamGraph (range i) (range j) x₀).Adj v u)
    (hne : outerSide (seam_subset_left h F) (seam_subset_right h F') v w ≠
      outerSide (seam_subset_left h F) (seam_subset_right h F') v u) :
    ∃ L : Subgroup (FundamentalGroup X.carrier x₀), IsTorusGroup L ∧ L ≤ stabilizer _ v ∧
      stabilizer _ v ⊓ stabilizer _ w ⊓ stabilizer _ u ≤ L ∧
        ∀ y ∈ L, outerSide (seam_subset_left h F) (seam_subset_right h F') v (y • w) =
          outerSide (seam_subset_left h F) (seam_subset_right h F') v w := by
  have hends := ofSubset_injective_union h (x₀ := x₀)
  have hinj := injective_map_union h hSA hSB
  have hR := range_unionLeft_comp h
  have hR' := range_unionRight_comp h
  have hi := ((unionLeft h).continuous.isClosedEmbedding h.2.2.2.2.1).isEmbedding
  have hj := ((unionRight h).continuous.isClosedEmbedding h.2.2.2.2.2.1).isEmbedding
  -- the ends of a lift of the seam
  let s : Piece x₀ (range i ∩ range j) → Piece x₀ (range i) ⊕ Piece x₀ (range j) := fun e =>
    .inl (Piece.ofSubset inter_subset_left e)
  let t : Piece x₀ (range i ∩ range j) → Piece x₀ (range i) ⊕ Piece x₀ (range j) := fun e =>
    .inr (Piece.ofSubset inter_subset_right e)
  have hs : ∀ (g : FundamentalGroup X.carrier x₀) e, s (g • e) = g • s e := fun g e =>
    congrArg Sum.inl (Piece.ofSubset_smul inter_subset_left g e)
  have ht : ∀ (g : FundamentalGroup X.carrier x₀) e, t (g • e) = g • t e := fun g e =>
    congrArg Sum.inr (Piece.ofSubset_smul inter_subset_right g e)
  rcases v with P | Q <;> rcases w with P' | Q'
  · exact (not_seamGraph_adj_inl_inl hvw).elim
  · rcases u with P' | Q''
    · exact (not_seamGraph_adj_inl_inl hvu).elim
    obtain ⟨e, rfl, rfl⟩ := seamGraph_adj_inl_inr.1 hvw
    obtain ⟨e', he', rfl⟩ := seamGraph_adj_inl_inr.1 hvu
    have h1 : outerSide (seam_subset_left h F) (seam_subset_right h F') (s e) (t e) = _ :=
      outerSide_inl_inr hends e
    have h2 := (congrArg (fun P => outerSide (seam_subset_left h F) (seam_subset_right h F')
      (.inl P) (t e')) he').symm.trans (outerSide_inl_inr hends e')
    obtain ⟨L, hL, hLv, hLk, hLo⟩ := exists_isTorusGroup_of_ofSubset_ne hi hinj.1
      (hR.symm.trans (range_comp (unionLeft h) _)) inter_subset_left (seam_subset_left h F) he'.symm
      fun ho => hne (h1.trans (ho ▸ h2.symm))
    exact ⟨L, hL, fun y hy => congrArg Sum.inl (hLv hy),
      exists_torus_of_edges (s := s) (t := t)
        (o := fun e => {Sum.inl (Piece.ofSubset (seam_subset_left h F) e)}) hs ht
        (fun e e' h1 h2 => hends e e' (Sum.inl_injective h1) (Sum.inr_injective h2))
        (outerSide_inl_inr hends) (congrArg Sum.inl he'.symm)
        (fun y hy => congrArg Sum.inl (hLv hy)) hLk fun y hy =>
          congrArg (fun P => {Sum.inl P}) (hLo y hy)⟩
  · rcases u with P' | Q'
    swap
    · exact (not_seamGraph_adj_inr_inr hvu).elim
    obtain ⟨e, rfl, rfl⟩ := seamGraph_adj_inl_inr.1 hvw.symm
    obtain ⟨e', rfl, he'⟩ := seamGraph_adj_inl_inr.1 hvu.symm
    have h1 : outerSide (seam_subset_left h F) (seam_subset_right h F') (t e) (s e) = _ :=
      outerSide_inr_inl hends e
    have h2 := (congrArg (fun Q => outerSide (seam_subset_left h F) (seam_subset_right h F')
      (.inr Q) (s e')) he').symm.trans (outerSide_inr_inl hends e')
    obtain ⟨L, hL, hLv, hLk, hLo⟩ := exists_isTorusGroup_of_ofSubset_ne hj hinj.2
      (hR'.symm.trans (range_comp (unionRight h) _)) inter_subset_right (seam_subset_right h F')
      he'.symm fun ho => hne (h1.trans (ho ▸ h2.symm))
    exact ⟨L, hL, fun y hy => congrArg Sum.inr (hLv hy),
      exists_torus_of_edges (s := t) (t := s)
        (o := fun e => {Sum.inr (Piece.ofSubset (seam_subset_right h F') e)}) ht hs
        (fun e e' h1 h2 => hends e e' (Sum.inl_injective h2) (Sum.inr_injective h1))
        (outerSide_inr_inl hends) (congrArg Sum.inr he'.symm)
        (fun y hy => congrArg Sum.inr (hLv hy)) hLk fun y hy =>
          congrArg (fun Q => {Sum.inr Q}) (hLo y hy)⟩
  · exact (not_seamGraph_adj_inr_inr hvw).elim

variable [Nonempty S.carrier]

/-- **The tree of a union of two manifolds that look the same from their boundary.** -/
theorem isMirrorTree_union [ConnectedSpace A.carrier] [ConnectedSpace B.carrier] (hX : IsToral X)
    {C : TwoSidedCut A.carrier} {D : TwoSidedCut B.carrier} {p : A.carrier} {q : B.carrier}
    {ι κ : Type*} {s : ι → S.carrier} {r : κ → S.carrier}
    {g : ∀ k, Path p (boundaryInclusion A (s k))} {d : ∀ k, Path q (boundaryInclusion B (r k))}
    (hA : IsTorusSide C g) (hB : IsTorusSide D d) {t t' : S.carrier}
    (hfA : ¬ (FundamentalGroup.map (boundaryInclusion A) t).range.FiniteIndex)
    (hfB : ¬ (FundamentalGroup.map (boundaryInclusion B) t').range.FiniteIndex)
    (φ : ArcEquiv (boundaryPartMap A F) (boundaryPartMap B F')) (x₀ : X.carrier) :
    IsMirrorTree (FundamentalGroup X.carrier x₀) (seamGraph (range i) (range j) x₀)
      (outerSide (seam_subset_left h F) (seam_subset_right h F')) :=
  have := hX.connectedSpace
  have hSA := hA.injective_map
  have hSB := hB.injective_map
  have hT := isTree_union h x₀
  { isTree := hT
    adj_smul := preservesAdj_seamGraph _ _ _
    even_dist := fun g v => (even_dist_seamGraph_iff hT.connected v (g • v)).2 (by
      rw [isLeft_smul])
    eq_one := fun g => by
      obtain ⟨V, _, T, hT, -, -⟩ := hX.exists_isTorusTree x₀
      exact hT.torsionFree g
    eq_of_isLarge := fun _ _ => hX.eq_of_isLarge x₀
    eq_of_isFlat := fun _ _ hP hQ _ => hX.eq_of_isFlat x₀ hP hQ
    isLarge := fun _ _ hvw _ hv hw _ hx _ hy => isLarge_of_adj h hSA hSB hvw hv hw hx hy
    isTorusGroup_or := fun _ _ hvw => isTorusGroup_or_of_adj h hSA hSB hvw
    commute := fun _ _ hvw _ hc hm _ hx _ hy hxv hxw hyv hyw =>
      commute_of_adj h hSA hSB hvw hc hm hx hy hxv hxw hyv hyw
    mk_eq_mk := mk_eq_mk_union h hA hB hfA hfB x₀
    exists_mirror := fun _ _ hvw => exists_mirror_union h hSA hSB φ hvw
    exists_torus := fun _ _ _ hvw hvu => exists_torus_union h hSA hSB hvw hvu }

omit h in
/-- **The trees of all unions of two manifolds** that look the same from their boundary. -/
theorem isSurfaceTree_union {A : Bool → SigmaManifold S} [∀ x, ConnectedSpace (A x).carrier]
    (hA : ∀ x, Manifold3.IsIrreducible (A x).carrier)
    (hinj : ∀ x p, Injective (FundamentalGroup.map (boundaryInclusion (A x)) p))
    {p : ∀ x, (A x).carrier} (hc : ∀ x, ∃ g k : FundamentalGroup (A x).carrier (p x), ¬ Commute g k)
    {s : S.carrier}
    (hs : ∀ x, ¬ (FundamentalGroup.map (boundaryInclusion (A x)) s).range.FiniteIndex)
    {F : ∀ x, TopBandFamily (A x).carrier}
    (φ : ArcEquiv (boundaryPartMap (A false) (F false)) (boundaryPartMap (A true) (F true)))
    {x y : Bool} {a : EuclideanHalfSpace 1 × S.carrier → (A x).carrier}
    {b : EuclideanHalfSpace 1 × S.carrier → (A y).carrier} {i : (A x).carrier → X.carrier}
    {j : (A y).carrier → X.carrier} (h : (A x).IsUnionAlong (A y) a b X i j) (hX : IsToral X)
    (x₀ : X.carrier) :
    IsSurfaceTree (FundamentalGroup X.carrier x₀) (seamGraph (range i) (range j) x₀) := by
  have : ∀ x, PathConnectedSpace (A x).carrier := fun x =>
    have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) (A x).carrier
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have key := fun x => exists_isTorusSide (hA x) (hinj x) (hc x) fun k =>
    PathConnectedSpace.somePath _ _
  obtain ⟨C, hC⟩ := key x
  obtain ⟨D, hD⟩ := key y
  exact (isMirrorTree_union h hX hC hD (hs x) (hs y) (φ.between x y) x₀).isSurfaceTree

end UniversalPairing
