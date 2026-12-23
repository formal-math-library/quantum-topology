/-
The exchange of an enlarged part of a three-manifold.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.OuterPieces.Proofs.Uniqueness
import Canon.Lemmas.FurtherProofs.UniversalPairing.SecondChain.BasePoints
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.OuterBands
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.PartFamily
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.Side

/-!
# The exchange of an enlarged part

Two three-manifolds over a surface are cut along tori, and the edges of the trees of these cuts are
matched.  Invariant parts of the trees that contain all leaves belong to enlarged parts of the
manifolds at the boundary.  If the groups of the vertices in these parts are isomorphic, so that the
matching is respected, then the classes of the paths through the enlarged parts correspond.

## Main results

* `UniversalPairing.IsDartMatching.exists_arcEquiv`: the correspondence of the path classes, the
  frontiers, and the smaller parts.
* `UniversalPairing.IsPartEquiv.map_mem_arcSubgroups_iff`: the frontiers.
* `UniversalPairing.IsPartEquiv.extends`: the pieces at the boundary.
-/

noncomputable section

open Set Function Topology MulAction BordismB FieldTheoryResults.UniversalPairing
open CategoryTheory (inv)
open scoped Manifold ContDiff CategoryTheory
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece TwoSidedCut)
open NormalSurfaces NormalSurfaces.TorusUniqueness
open LowDimensionalTopology.Chambers

namespace UniversalPairing

/-- The loop along an arc to a piece, a loop there and back. -/
theorem arcLoop_self {E : Type*} [TopologicalSpace E] {P : Set E} {a : E} {x : P}
    (g : Path a (inclusionMap P x)) (c : FundamentalGroup P x) :
    arcLoop g g c = peripheral (inclusionMap P) (s := x) g c := by
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
  rw [peripheral_apply]
  change arrow g ≫ _ ≫ inv (arrow g) = _
  rw [← CategoryTheory.Groupoid.inv_eq_inv]
  rfl

/-- The loop along a path in a piece is the same in a larger piece. -/
theorem arcLoop_inclusion {E : Type*} [TopologicalSpace E] {P Q : Set E} (hPQ : P ⊆ Q) {a : E}
    {x y : P} (g : Path a (inclusionMap P x)) (g' : Path a (inclusionMap P y)) (p : Path x y) :
    arcLoop (P := Q) (x := inclusion hPQ x) (y := inclusion hPQ y) g g'
      (pathArrow (p.map (ContinuousMap.inclusion hPQ).continuous)) = arcLoop g g' (pathArrow p) :=
  rfl

/-- **The vertex of a component of the boundary that is no torus** is the only one that the group of
this component keeps. -/
theorem IsTorusSide.eq_vertex {S : BordismB.ClosedOrientedManifold 2} {A : SigmaManifold S}
    [ConnectedSpace A.carrier] {C : TwoSidedCut A.carrier} {a : A.carrier} {ι : Type*}
    {s : ι → S.carrier} {g : ∀ k, Path a (boundaryInclusion A (s k))} (h : IsTorusSide C g) {k : ι}
    (hk : boundaryInclusion A (s k) ∉ torusBoundary A.carrier)
    {v : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)}
    (hv : ∀ c, peripheral (boundaryInclusion A) (g k) c • v = v) : v = h.vertex k := by
  have : Nonempty S.carrier := ⟨s k⟩
  have hT := h.isTorusTree
  have := h.infinite
  obtain ⟨p, q, hpq⟩ := exists_not_commute_sq_boundary (x₀ := a) isOrientableManifold_carrier
    (h.isIrreducible.toOther (.ofOther isOrientableManifold_carrier.1)) (boundaryHomeomorph A (s k))
    hk
  have hb := FundamentalGroup.map_homeomorph_bijective (boundaryHomeomorph A) (s k)
  obtain ⟨p, rfl⟩ := hb.2 p
  obtain ⟨q, rfl⟩ := hb.2 q
  by_contra hne
  have h1 := Canon.TreeSplitting.commute_of_fix_two hT.isTree (fun g _ _ h => hT.smul_adj g h)
    hT.isCommutativeTree.commute hne (hv (p * p)) (h.peripheral_smul_vertex k _) (hv (q * q))
      (h.peripheral_smul_vertex k _)
  have h2 := Commute.of_map ((peripheral_injective_iff _ (g k)).2 (h.injective k)) h1
  refine hpq ?_
  rw [← map_mul, ← map_mul]
  exact h2.map _

/-- The pieces of a cut at the boundary lie in an enlarged part. -/
theorem IsPartFamily.boundaryPart_subset {S : BordismB.ClosedOrientedManifold 2}
    {A : SigmaManifold S} [PathConnectedSpace A.carrier] [LocallyPathConnectedSpace A.carrier]
    {C : TwoSidedCut A.carrier} {a : A.carrier} {hB : torusBoundary A.carrier ⊆ C.surfaceᶜ}
    {F : SimpleGraph (Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier))}
    {R E : TopBandFamily A.carrier} (hR : IsPartFamily hB F R) (hE : IsOuterBands C E) :
    boundaryPart A E ⊆ boundaryPart A R := by
  refine iUnion_mono fun s => connectedComponentIn_mono _ (hE.cut_subset.trans ?_)
  rw [hR.cut_eq]
  exact fun y hy ⟨p, hp, hpy⟩ => hy ⟨(⟨p.1, cutPart_subset p.1.2⟩, p.2), hp, hpy⟩

/-- **The vertices of tori** are equivalent only to themselves, and the group of the torus is all
that keeps them. -/
theorem IsTorusSide.smul_vertex_eq_iff {S : BordismB.ClosedOrientedManifold 2} {A : SigmaManifold S}
    {C : TwoSidedCut A.carrier} {a : A.carrier} {ι : Type*} {s : ι → S.carrier}
    {g : ∀ k, Path a (boundaryInclusion A (s k))} (h : IsTorusSide C g)
    (hne : ∀ k l, s l ∈ connectedComponent (s k) → k = l) {k l : ι}
    (hkl : boundaryInclusion A (s k) ∈ torusBoundary A.carrier ∨
      boundaryInclusion A (s l) ∈ torusBoundary A.carrier) {x : FundamentalGroup A.carrier a} :
    x • h.vertex k = h.vertex l ↔
      k = l ∧ x ∈ (peripheral (boundaryInclusion A) (g k)).range := by
  constructor
  · intro hx
    by_cases hk : boundaryInclusion A (s k) ∈ torusBoundary A.carrier <;>
      by_cases hl : boundaryInclusion A (s l) ∈ torusBoundary A.carrier
    · rw [vertex, vertex, boundaryVertex_of_mem _ hk, boundaryVertex_of_mem _ hl, Sum.smul_inr,
        Sum.inr.injEq] at hx
      obtain rfl := hne k l (mem_connectedComponent_of_smul_eq _ _ hk hl hx)
      exact ⟨rfl, (smul_leaf_iff hk _ _).1 hx⟩
    · rw [vertex, vertex, boundaryVertex_of_mem _ hk, boundaryVertex_of_notMem _ hl] at hx
      exact (Sum.inr_ne_inl hx).elim
    · rw [vertex, vertex, boundaryVertex_of_notMem _ hk, boundaryVertex_of_mem _ hl] at hx
      exact (Sum.inl_ne_inr hx).elim
    · exact (hkl.elim hk hl).elim
  · rintro ⟨rfl, c, rfl⟩
    exact h.peripheral_smul_vertex k c

variable {S : BordismB.ClosedOrientedManifold 2} {A B : SigmaManifold S}
  [PathConnectedSpace A.carrier] [LocallyPathConnectedSpace A.carrier]
  [PathConnectedSpace B.carrier] [LocallyPathConnectedSpace B.carrier]
  {C : TwoSidedCut A.carrier} {C' : TwoSidedCut B.carrier} {a : A.carrier} {b : B.carrier}
  {ι : Type*} {s : ι → S.carrier} {g : ∀ k, Path a (boundaryInclusion A (s k))}
  {d : ∀ k, Path b (boundaryInclusion B (s k))} (h : IsTorusSide C g) (h' : IsTorusSide C' d)
  (hne : ∀ k l, s l ∈ connectedComponent (s k) → k = l)
  {P : Type*} [Group P] {i : FundamentalGroup A.carrier a →* P}
  {j : FundamentalGroup B.carrier b →* P}
  {r : (Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)) ×
      (Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)) →
    (Piece b C'.surfaceᶜ ⊕ Piece b (torusBoundary B.carrier)) ×
      (Piece b C'.surfaceᶜ ⊕ Piece b (torusBoundary B.carrier)) → P → Prop}
  {F : SimpleGraph (Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier))}
  {F' : SimpleGraph (Piece b C'.surfaceᶜ ⊕ Piece b (torusBoundary B.carrier))}
  {R : TopBandFamily A.carrier} {R' : TopBandFamily B.carrier}
  (hR : IsPartFamily (torusBoundary_subset_compl h.range_subset_interior) F R)
  (hR' : IsPartFamily (torusBoundary_subset_compl h'.range_subset_interior) F' R')
  {ψ : ι → ι → FundamentalGroup A.carrier a → FundamentalGroup B.carrier b}
  (hψ : IsPartEquiv i j h.tree r F F' (fun k => peripheral (boundaryInclusion A) (g k))
    (fun k => peripheral (boundaryInclusion B) (d k)) h.vertex h'.vertex ψ)
include hR hR' hψ

include hne in
/-- **The path classes of the enlarged parts.** -/
theorem IsPartEquiv.exists_arcEquiv :
    ∃ φ : ArcEquiv (boundaryPartMap A R) (boundaryPartMap B R'), ∀ k l p,
      arcLoop (d k) (d l) (φ.toEquiv _ _ p) = ψ k l (arcLoop (g k) (g l) p) := by
  have hloc := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 2) S.carrier
  have hg k l : pieceArcs (boundaryPart A R) (g k) (g l) =
      {x | F.Reachable (x • h.vertex k) (h.vertex l)} :=
    Set.ext (hR.mem_pieceArcs_iff _ _ _ _)
  have hd k l : pieceArcs (boundaryPart B R') (d k) (d l) =
      {x | F'.Reachable (x • h'.vertex k) (h'.vertex l)} :=
    Set.ext (hR'.mem_pieceArcs_iff _ _ _ _)
  refine exists_arcEquiv_of_bijOn (σ := boundaryPartMap A R) (σ' := boundaryPartMap B R') (o := s)
    (fun t => ?_) (fun k l hkl => ?_) injective_map_boundaryPart injective_map_boundaryPart
    (fun k l => ?_) (fun k l m x hx y hy => ?_) hψ.map_hom
  · obtain ⟨k, hk⟩ := h.exists_mem t
    exact ⟨k, by rwa [← pathComponent_eq_connectedComponent] at hk⟩
  · exact hne k l (by rwa [← pathComponent_eq_connectedComponent])
  · have h1 := hψ.bijOn k l
    rwa [← hg, ← hd] at h1
  · exact hψ.map_mul ((hg k l).subset hx) ((hg l m).subset hy)

include hne in
omit hR' [LocallyPathConnectedSpace B.carrier] in
/-- **The path classes of the pieces at the boundary** correspond, too. -/
theorem IsPartEquiv.bijOn_vertex (k l : ι) : BijOn (ψ k l) {x | x • h.vertex k = h.vertex l}
    {y | y • h'.vertex k = h'.vertex l} := by
  have hinj : InjOn (ψ k l) {x | x • h.vertex k = h.vertex l} :=
    (hψ.bijOn k l).injOn.mono fun x hx => by
      change F.Reachable _ _
      rw [show x • h.vertex k = h.vertex l from hx]
  have hAB k : boundaryInclusion A (s k) ∈ torusBoundary A.carrier ↔
      boundaryInclusion B (s k) ∈ torusBoundary B.carrier :=
    boundaryInclusion_mem_torusBoundary_iff.trans boundaryInclusion_mem_torusBoundary_iff.symm
  by_cases hkl : boundaryInclusion A (s k) ∈ torusBoundary A.carrier ∨
    boundaryInclusion A (s l) ∈ torusBoundary A.carrier
  · refine ⟨fun x hx => ?_, hinj, fun y hy => ?_⟩
    · obtain ⟨rfl, c, rfl⟩ := (h.smul_vertex_eq_iff hne hkl).1 hx
      exact (h'.smul_vertex_eq_iff hne (hkl.imp (hAB k).1 (hAB k).1)).2
        ⟨rfl, c, (hψ.map_hom k c).symm⟩
    · obtain ⟨rfl, c, rfl⟩ := (h'.smul_vertex_eq_iff hne (hkl.imp (hAB k).1 (hAB l).1)).1 hy
      exact ⟨_, (h.smul_vertex_eq_iff hne hkl).2 ⟨rfl, c, rfl⟩, hψ.map_hom k c⟩
  · rw [not_or] at hkl
    have key {x} (hx : F.Reachable (x • h.vertex k) (h.vertex l)) :=
      hψ.smul_eq_iff hR.smul_adj h.peripheral_smul_vertex (fun _ => h.eq_vertex hkl.2)
        (fun _ => h'.eq_vertex (mt (hAB k).2 hkl.1)) (fun _ => h'.eq_vertex (mt (hAB l).2 hkl.2)) hx
    refine ⟨fun x hx => (key ?_).2 hx, hinj, fun y hy => ?_⟩
    · rw [show x • h.vertex k = h.vertex l from hx]
    · obtain ⟨x, hx, rfl⟩ := (hψ.bijOn k l).surjOn (show F'.Reachable (y • h'.vertex k) _ by
        rw [show y • h'.vertex k = h'.vertex l from hy])
      exact ⟨x, (key hx).1 hy, rfl⟩

variable {φ : ArcEquiv (boundaryPartMap A R) (boundaryPartMap B R')}
  (hφ : ∀ k l p, arcLoop (d k) (d l) (φ.toEquiv _ _ p) = ψ k l (arcLoop (g k) (g l) p))
include hφ

include hne in
/-- **The correspondence of the path classes of the enlarged parts** extends that of the pieces at
the boundary. -/
theorem IsPartEquiv.extends {E : TopBandFamily A.carrier} {E' : TopBandFamily B.carrier}
    (hE : IsOuterBands C E) (hE' : IsOuterBands C' E')
    (φ₀ : ArcEquiv (boundaryPartMap A E) (boundaryPartMap B E')) :
    ArcEquiv.Extends (σ := boundaryPartMap A E) (σ' := boundaryPartMap B E')
      (ε := .inclusion (hR.boundaryPart_subset hE)) (ε' := .inclusion (hR'.boundaryPart_subset hE'))
        φ φ₀ := by
  have hloc := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 2) S.carrier
  have ho (t : S.carrier) : ∃ k, Joined (s k) t := by
    obtain ⟨k, hk⟩ := h.exists_mem t
    exact ⟨k, by rwa [← pathComponent_eq_connectedComponent] at hk⟩
  have hg k l : pieceArcs (boundaryPart A E) (g k) (g l) = {x | x • h.vertex k = h.vertex l} :=
    Set.ext (hE.mem_pieceArcs_iff _ _ _ _)
  have hd k l : pieceArcs (boundaryPart B E') (d k) (d l) = {x | x • h'.vertex k = h'.vertex l} :=
    Set.ext (hE'.mem_pieceArcs_iff _ _ _ _)
  have hmem {k l x} (hx : x ∈ pieceArcs (boundaryPart A E) (g k) (g l)) :
      F.Reachable (x • h.vertex k) (h.vertex l) := by
    rw [show x • h.vertex k = h.vertex l from (hg k l).subset hx]
  obtain ⟨φ₁, h₁⟩ := exists_arcEquiv_of_bijOn (σ := boundaryPartMap A E)
    (σ' := boundaryPartMap B E') (o := s) (g := g) (d := d) (ψ := ψ) ho
    (fun k l hkl => hne k l (by rwa [← pathComponent_eq_connectedComponent]))
    injective_map_boundaryPart injective_map_boundaryPart
    (fun k l => by
      have h1 := hψ.bijOn_vertex h h' hne hR k l
      rwa [← hg, ← hd] at h1)
    (fun k l m x hx y hy => hψ.map_mul (hmem hx) (hmem hy)) hψ.map_hom
  refine φ₀.extends_of_forall ho fun k l p p' hp => ?_
  have h2 := ArcEquiv.toEquiv_eq h.isIrreducible hE.isGeomAtoroidal hE.hasTorusCollars φ₀ φ₁
    (s k) (s l)
  rw [h2] at hp
  have h3 := h₁ k l (pathArrow p)
  rw [hp] at h3
  have h5 := arcLoop_inclusion (hR.boundaryPart_subset hE) (g k) (g l) p
  have h6 := arcLoop_inclusion (hR'.boundaryPart_subset hE') (d k) (d l) p'
  have h4 := hφ k l (pathArrow (p.map
    (ContinuousMap.inclusion (hR.boundaryPart_subset hE)).continuous))
  exact arcLoop_injective (P := boundaryPart B R') (x := boundaryPartMap B R' (s k))
    (y := boundaryPartMap B R' (s l)) (d k) (d l) (injective_map_boundaryPart _)
      (Eq.trans h4 ((congrArg (ψ k l) h5).trans (h3.symm.trans h6.symm)))

variable (hD : IsDartMatching i j h.tree h'.tree r)
  (hF : ∀ {d d' p}, r d d' p → (F.Adj d.1 d.2 ↔ F'.Adj d'.1 d'.2))
include hD hF

/-- **The frontiers of the enlarged parts** correspond. -/
theorem IsPartEquiv.map_mem_arcSubgroups_iff (t : S.carrier)
    (D : Subgroup (FundamentalGroup (boundaryPart A R) (boundaryPartMap A R t))) :
    D.map (φ.groupEquiv t).toMonoidHom ∈
        arcSubgroups (interMap R'.ends (boundaryPart B R')) (boundaryPartMap B R' t) ↔
      D ∈ arcSubgroups (interMap R.ends (boundaryPart A R)) (boundaryPartMap A R t) := by
  have hloc := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 2) S.carrier
  have : Nonempty S.carrier := ⟨t⟩
  obtain ⟨k, hk⟩ := h.exists_mem t
  rw [← pathComponent_eq_connectedComponent] at hk
  obtain ⟨β⟩ := hk
  refine φ.map_mem_arcSubgroups_iff_of_path β (fun D => ?_) D
  have key (c : FundamentalGroup (boundaryPart A R) (boundaryPartMap A R (s k))) :
      peripheral (inclusionMap (boundaryPart B R')) (s := boundaryPartMap B R' (s k)) (d k)
        (φ.groupEquiv (s k) c) = ψ k k (peripheral (inclusionMap (boundaryPart A R))
          (s := boundaryPartMap A R (s k)) (g k) c) :=
    (arcLoop_self (x := boundaryPartMap B R' (s k)) (d k) _).symm.trans ((hφ k k c).trans
      (congrArg (ψ k k) (arcLoop_self (x := boundaryPartMap A R (s k)) (g k) c)))
  rw [hR'.mem_arcSubgroups_iff (cutSet_subset_compl C' (h'.isLeastCut.boundaryInclusion_mem (s k)))
      (d k),
    hR.mem_arcSubgroups_iff (cutSet_subset_compl C (h.isLeastCut.boundaryInclusion_mem (s k)))
      (g k)]
  refine hψ.isFrontierGroup_iff hD h.isTorusTree.isTree.connected h'.isTorusTree.isTree.connected
    (fun g _ _ => h.isTorusTree.smul_adj g) hF hR'.le hR.smul_adj hR'.smul_adj ?_ ?_
  · rintro _ ⟨c, -, rfl⟩
    exact (hR.mem_pieceArcs_iff _ _ _ _ _).1
      ((pieceArcs_self (x := boundaryPartMap A R (s k)) (g k)).superset ⟨c, rfl⟩)
  · ext y
    constructor
    · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
      exact ⟨_, ⟨c, hc, rfl⟩, (key c).symm⟩
    · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
      exact ⟨_, ⟨c, hc, rfl⟩, key c⟩

omit hψ hφ in
include hne in
/-- **The exchange of an enlarged part.**  If the edges of the trees of two manifolds are matched,
and the groups of all vertices in the parts `F` and `F'` at the boundary have isomorphisms that
respect the matching, then the path classes of the parts of the manifolds that belong to `F` and
`F'` correspond.  The groups of their frontiers correspond, too, and so do the path classes of the
pieces at the boundary. -/
theorem IsDartMatching.exists_arcEquiv [Nonempty S.carrier] (hj : Injective j)
    (hex : ∀ k v, F.Reachable (h.vertex k) v →
      ∃ (v' : Piece b C'.surfaceᶜ ⊕ Piece b (torusBoundary B.carrier))
        (χ : stabilizer (FundamentalGroup A.carrier a) v ≃*
          stabilizer (FundamentalGroup B.carrier b) v'),
        IsVertexIso i j h.tree r (fun k => peripheral (boundaryInclusion A) (g k))
          (fun k => peripheral (boundaryInclusion B) (d k)) h.vertex h'.vertex χ) :
    ∃ φ : ArcEquiv (boundaryPartMap A R) (boundaryPartMap B R'),
      (∀ t D, D.map (φ.groupEquiv t).toMonoidHom ∈
          arcSubgroups (interMap R'.ends (boundaryPart B R')) (boundaryPartMap B R' t) ↔
        D ∈ arcSubgroups (interMap R.ends (boundaryPart A R)) (boundaryPartMap A R t)) ∧
      ∀ {E : TopBandFamily A.carrier} {E' : TopBandFamily B.carrier} (hE : IsOuterBands C E)
        (hE' : IsOuterBands C' E') (φ₀ : ArcEquiv (boundaryPartMap A E) (boundaryPartMap B E')),
        ArcEquiv.Extends (σ := boundaryPartMap A E) (σ' := boundaryPartMap B E')
          (ε := .inclusion (hR.boundaryPart_subset hE))
          (ε' := .inclusion (hR'.boundaryPart_subset hE')) φ φ₀ := by
  have hT := h.isTorusTree
  have hT' := h'.isTorusTree
  obtain ⟨ψ, hψ⟩ := hD.exists_isPartEquiv (fun g _ _ => hT.smul_adj g) hF hj hT.isTree hT.smul_ne
    hT.finite_edges hT'.isTree hR.le hR'.le hR.smul_adj hR'.smul_adj h.peripheral_smul_vertex hex
  obtain ⟨φ, hφ⟩ := hψ.exists_arcEquiv h h' hne hR hR'
  exact ⟨φ, hψ.map_mem_arcSubgroups_iff h h' hR hR' hφ hD hF,
    hψ.extends h h' hne hR hR' hφ⟩

end UniversalPairing
