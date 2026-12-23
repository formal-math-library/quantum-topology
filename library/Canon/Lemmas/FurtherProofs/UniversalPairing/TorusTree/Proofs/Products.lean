/-
A least torus decomposition of a manifold with boundary has no product pieces.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.FibreKinds
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.LeastCut
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.SolvableSides

/-!
# No product pieces

Let `M` be a compact irreducible `3`-manifold with nonempty boundary, cut along a torus
decomposition none of whose proper subfamilies is one. Then no piece is a product of the torus with
the interval: the two ends of a product would lie beside one torus, so that the product and that
torus would make up a closed manifold. If in addition the boundary is `π₁`-injective and the group
of `M` is not commutative, then neither is the group of any piece.

In the tree of the decomposition two Klein vertices are never neighbours: they would make up the
whole tree, every vertex would have two neighbours, and the squares of the elements that fix it
would commute, whereas a boundary torus has one neighbour and the group of any other boundary
component has two squares that do not commute.

## Main results

* `UniversalPairing.isEmpty_homeomorph_product`: no piece is a product.
* `UniversalPairing.not_isKleinVertex_of_adj`: no two Klein vertices are neighbours.
* `UniversalPairing.IsLeastCut.exists_not_commute`: the groups of the pieces are not commutative.
* `UniversalPairing.exists_not_commute_sq_boundary`: the squares in the group of a boundary
  component that is no torus.
-/

noncomputable section

open Set Function Topology MulAction
open scoped Manifold ContDiff unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece TwoSidedCut)
open Manifold3 (IsTorusDecomposition)
open NormalSurfaces NormalSurfaces.TorusUniqueness
open LowDimensionalTopology.Chambers

namespace UniversalPairing

/-- Two squares in the group of a closed surface do not commute if the group is not commutative. -/
theorem exists_not_commute_sq_surface {S : Type} [TopologicalSpace S] [CompactSpace S]
    [ConnectedSpace S] (hor : Canon.IsOrientableManifold 2 S)
    (hint : Canon.manifoldInterior 2 S = univ) {x : S}
    (hna : ∃ a b : FundamentalGroup S x, ¬ Commute a b) :
    ∃ a b : FundamentalGroup S x, ¬ Commute (a * a) (b * b) := by
  by_contra! hc
  have hsq : ∀ b : FundamentalGroup S x, b⁻¹ = b := fun b => inv_eq_of_mul_eq_one_left
    (TorusTheorem.eq_one_of_forall_commute_sq hor hint hna fun a => hc a b)
  obtain ⟨a, b, hab⟩ := hna
  exact hab (by rw [commute_iff_eq, ← hsq (a * b), mul_inv_rev, hsq, hsq])

/-- **The boundary of an irreducible manifold that is not simply connected**: in the group of a
component that is no torus two squares do not commute. -/
theorem exists_not_commute_sq_boundary {M : Type} [TopologicalSpace M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (hor : Canon.IsOrientableManifold 3 M) (hirr : Canon.IsIrreducible M) {x₀ : M}
    [Nontrivial (FundamentalGroup M x₀)] (x : Canon.manifoldBoundary 3 M)
    (hx : (x : M) ∉ torusBoundary M) :
    ∃ a b : FundamentalGroup (Canon.manifoldBoundary 3 M) x, ¬ Commute (a * a) (b * b) := by
  have hGc := hor.isClosedTopologicalManifold_boundaryComponent x
  have hGor := hor.isOrientableManifold_boundaryComponent x
  have := hGc.compactSpace
  have : ConnectedSpace (connectedComponent x) :=
    isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  let x' : connectedComponent x := ⟨x, mem_connectedComponent⟩
  let v : C(connectedComponent x, Canon.manifoldBoundary 3 M) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  let ψ : connectedComponentIn (Canon.manifoldBoundary 3 M) x ≃ₜ connectedComponent x :=
    (Homeomorph.setCongr (connectedComponentIn_eq_image x.2)).trans
      (IsEmbedding.subtypeVal.homeomorphImage _).symm
  have hnt : Nontrivial (FundamentalGroup (connectedComponent x) x') := by
    refine Canon.nontrivial_fundamentalGroup_of_isEmpty_homeomorph_sphere hGc ⟨fun φ => ?_⟩ _
    refine (hirr.isEmpty_boundaryComponent_homeomorph_sphere ⟨fun f => ?_⟩ x x.2).false (ψ.trans φ)
    have := (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).contractibleSpace ⟨0, by simp⟩
    have := (Canon.fundamentalGroup_map_bijective_of_homeomorph f x₀).1.subsingleton
    exact false_of_nontrivial_of_subsingleton (FundamentalGroup M x₀)
  have hna : ∃ a b : FundamentalGroup (connectedComponent x) x', ¬ Commute a b := by
    by_contra! hc
    obtain ⟨τ⟩ := TorusTheorem.nonempty_homeomorph_torus_of_commute hGor hGc.interior_eq_univ hc
    exact hx ⟨x.2, ⟨ψ.trans τ⟩⟩
  obtain ⟨a, b, hab⟩ := exists_not_commute_sq_surface hGor hGc.interior_eq_univ hna
  have := hor.1.t2Space
  have := hor.1.secondCountable
  have := (hor.1.isClosedTopologicalManifold_boundary
    (m := 1)).isTopologicalManifoldWithBoundary.locallyPathConnectedSpace
  have hbij : Bijective (FundamentalGroup.map v x') :=
    Canon.bijective_map_val_of_connectedComponent_subset (x := x) x'.2 subset_rfl
  refine ⟨FundamentalGroup.map v x' a, FundamentalGroup.map v x' b, fun h => hab (hbij.1 ?_)⟩
  simpa only [map_mul] using h.eq

/-- A toral piece with a commutative group has a boundary group of finite index. -/
theorem isVirtuallyBoundary_of_commute {X : Type} [TopologicalSpace X] (hX : IsToralPiece X)
    (hkind : Nonempty (Manifold3.SeifertFibration X) ∨ Manifold3.IsAtoroidal X) {x : X}
    (hc : ∀ a b : FundamentalGroup X x, Commute a b) : IsVirtuallyBoundary X := by
  by_contra hvb
  have := hX.compactSpace
  have := hX.connectedSpace
  have := hX.isOrientableManifold.1.locallyPathConnectedSpace
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hfib : ¬ Nonempty (Manifold3.SeifertFibration X) := fun ⟨S⟩ => by
    obtain ⟨t, -, ht⟩ := exists_isFibreElement hX S x
    obtain ⟨z, hz⟩ := hX.boundary_nonempty
    obtain ⟨g, hg⟩ := exists_ne_plane hvb
      (Piece.of hz (qmk (PathConnectedSpace.somePath x z)))
    obtain ⟨a, b, hab⟩ := exists_not_commute_sq hX hvb ht hg
    exact hab (hc _ _)
  obtain ⟨H, hH⟩ := (Manifold3.seifert_or_finiteVolume_of_isGeomAtoroidal hX
    (isGeomAtoroidal_of_isAtoroidal hX (hkind.resolve_left hfib))).resolve_left hfib
  obtain ⟨a, b, hab⟩ := (LowDimensionalTopology.isRigid_toralPiece hX H hH x).1
  exact hab (hc _ _)

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [CompactSpace M]
  [ConnectedSpace M] {𝒯 : Set (Set M)} (h : IsTorusDecomposition (𝓡∂ 3) 𝒯) {C : TwoSidedCut M}
  (hC : C.surface = ⋃₀ 𝒯) (hint : range C.collar ⊆ (𝓡∂ 3).interior M)
include h hC hint

omit [CompactSpace M] in
/-- **A manifold closed up along one torus**: if the pieces on both sides of a torus have no other
boundary than the ends beside it, then the manifold has no boundary. -/
theorem boundary_eq_empty_of_ends {T : Set M} (hT : T ∈ 𝒯) {y : C.surface} (hy : (y : M) ∈ T)
    (hends : ∀ s : ℝ, (s = 1 ∨ s = -1) → ∀ z ∈ piece C (C.collar (y, s)),
      z ∈ C.collar '' {p | p.2 = 1 ∨ p.2 = -1} ∪ (𝓡∂ 3).boundary M →
        z ∈ C.collar '' {p | (p.1 : M) ∈ T ∧ (p.2 = 1 ∨ p.2 = -1)}) :
    (𝓡∂ 3).boundary M = ∅ := by
  obtain ⟨S, c, hS, hc, h0⟩ := C
  subst hC
  have hinc := fun T (hT : T ∈ 𝒯) => TorusFamily.isIncompressibleTorus_of_mem h hT
  have hcut : ∀ s : ℝ, (s = 1 ∨ s = -1) → c (y, s) ∈ cutSet c := fun s hs =>
    mem_cutSet_end hc y hs
  set T' : Set ↥(⋃₀ 𝒯) := Subtype.val ⁻¹' T
  have hT' : Subtype.val '' T' = T :=
    (Subtype.image_preimage_coe _ _).trans (inter_eq_right.2 (subset_sUnion_of_mem hT))
  have hTo : IsOpen T' := TorusFamily.isOpen_preimage_of_mem (TorusFamily.finite h)
    (TorusFamily.pairwiseDisjoint h) hinc hT
  have hTk : IsCompact T' := Subtype.isCompact_iff.2 (hT' ▸ TorusFamily.isCompact (hinc T hT))
  have hTc : IsPreconnected T' := IsInducing.subtypeVal.isPreconnected_image.1
    (hT' ▸ (TorusFamily.isConnected (hinc T hT)).isPreconnected)
  set B : Set M := c '' (T' ×ˢ Icc (-1) 1)
  set O : Set M := c '' (T' ×ˢ Ioo (-2) 2)
  set Q : Set M := connectedComponentIn (cutSet c) (c (y, 1)) ∪
    connectedComponentIn (cutSet c) (c (y, -1)) ∪ B
  have hOo : IsOpen O := hc.isOpenMap _ (hTo.prod isOpen_Ioo)
  -- the band beyond the ends lies in the pieces
  have hside : ∀ s : ℝ, (s = 1 ∨ s = -1) → ∀ p : ↥(⋃₀ 𝒯) × ℝ, p.1 ∈ T' → 1 ≤ s * p.2 →
      c p ∈ connectedComponentIn (cutSet c) (c (y, s)) := fun s hs p hp hsp => by
    have hK : IsPreconnected (c '' (T' ×ˢ {t | 1 ≤ s * t})) :=
      (hTc.prod (by
        rcases hs with rfl | rfl
        · convert isPreconnected_Ici (a := (1 : ℝ)) using 1
          ext t; simp
        · convert isPreconnected_Iic (a := (-1 : ℝ)) using 1
          ext t; simp [le_neg])).image _ hc.continuous.continuousOn
    refine hK.subset_connectedComponentIn (x := c (y, s)) ⟨(y, s), ⟨hy, ?_⟩, rfl⟩ ?_
      ⟨p, ⟨hp, hsp⟩, rfl⟩
    · rcases hs with rfl | rfl <;> norm_num
    · rintro _ ⟨q, ⟨-, hq : 1 ≤ s * q.2⟩, rfl⟩ ⟨q', hq', e⟩
      rw [hc.injective e] at hq'
      rcases hs with rfl | rfl
      · linarith [hq'.2]
      · linarith [hq'.1]
  have hOQ : O ⊆ Q := by
    rintro _ ⟨p, ⟨hp, h1, h2⟩, rfl⟩
    rcases le_or_gt 1 p.2 with h3 | h3
    · exact .inl (.inl (hside 1 (.inl rfl) p hp (by linarith)))
    rcases le_or_gt p.2 (-1) with h4 | h4
    · exact .inl (.inr (hside (-1) (.inr rfl) p hp (by linarith)))
    · exact .inr ⟨p, ⟨hp, h4.le, h3.le⟩, rfl⟩
  have hQo : IsOpen Q := isOpen_iff_mem_nhds.2 fun z hz => by
    have hpiece : ∀ s : ℝ, (s = 1 ∨ s = -1) → z ∈ connectedComponentIn (cutSet c) (c (y, s)) →
        connectedComponentIn (cutSet c) (c (y, s)) ⊆ Q → Q ∈ 𝓝 z := fun s hs hz hsub => by
      by_cases hze : z ∈ c '' {p | p.2 = 1 ∨ p.2 = -1}
      · obtain ⟨p, ⟨hp, hp'⟩, rfl⟩ := hends s hs z hz (.inl hze)
        refine Filter.mem_of_superset (hOo.mem_nhds ⟨p, ⟨hp, ?_⟩, rfl⟩) hOQ
        rcases hp' with e | e <;> rw [e] <;> norm_num
      · exact Filter.mem_of_superset (mem_nhds_piece hS hc (hcut s hs) hz hze) hsub
    rcases hz with (hz | hz) | ⟨p, ⟨hp, hp'⟩, rfl⟩
    · exact hpiece 1 (.inl rfl) hz fun x hx => .inl (.inl hx)
    · exact hpiece (-1) (.inr rfl) hz fun x hx => .inl (.inr hx)
    · exact Filter.mem_of_superset (hOo.mem_nhds ⟨p, ⟨hp, by linarith [hp'.1],
        by linarith [hp'.2]⟩, rfl⟩) hOQ
  have hQc : IsClosed Q := ((isClosed_piece hc (hcut 1 (.inl rfl))).union
    (isClosed_piece hc (hcut (-1) (.inr rfl)))).union
      ((hTk.prod isCompact_Icc).image hc.continuous).isClosed
  have hQ : Q = univ := IsClopen.eq_univ ⟨hQc, hQo⟩ ⟨_, .inr ⟨(y, 0), ⟨hy, by norm_num⟩, rfl⟩⟩
  refine eq_empty_of_forall_notMem fun z hz => ?_
  have hno : ∀ p, c p ≠ z := fun p e => by
    have := hint ⟨p, e⟩
    exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1 this hz
  rcases hQ.superset (mem_univ z) with (hz' | hz') | ⟨p, -, e⟩
  · obtain ⟨p, -, e⟩ := hends 1 (.inl rfl) z hz' (.inr hz)
    exact hno p e
  · obtain ⟨p, -, e⟩ := hends (-1) (.inr rfl) z hz' (.inr hz)
    exact hno p e
  · exact hno p e

/-- **No piece is a product** of the torus with the interval in a least decomposition of a manifold
with boundary. -/
theorem isEmpty_homeomorph_product
    (hleast : ∀ 𝒮 ⊂ 𝒯, ¬ IsTorusDecomposition (𝓡∂ 3) 𝒮) (hne : 𝒯.Nonempty)
    (hbd : ((𝓡∂ 3).boundary M).Nonempty) {x : M} (hx : x ∈ cutSet C.collar) :
    IsEmpty (↥(piece C x) ≃ₜ (Circle × Circle) × I) := by
  refine ⟨fun e => hbd.ne_empty ?_⟩
  have hclosed := fun {T : Set M} => boundary_eq_empty_of_ends h hC hint (T := T)
  obtain ⟨S, c, hS, hc, h0⟩ := C
  subst hC
  have hfin := TorusFamily.finite h
  have hd := TorusFamily.pairwiseDisjoint h
  have hinc := fun T (hT : T ∈ 𝒯) => TorusFamily.isIncompressibleTorus_of_mem h hT
  -- an end in the piece
  obtain ⟨⟨y, s⟩, hs, hyP⟩ : ∃ p : ↥(⋃₀ 𝒯) × ℝ, (p.2 = 1 ∨ p.2 = -1) ∧
      c p ∈ connectedComponentIn (cutSet c) x := by
    by_contra! hno
    have huniv : connectedComponentIn (cutSet c) x = univ := IsClopen.eq_univ
      ⟨isClosed_piece hc hx, isOpen_iff_mem_nhds.2 fun z hz => mem_nhds_piece hS hc hx hz (by
        rintro ⟨p, hp, rfl⟩
        exact hno p hp hz)⟩ ⟨x, mem_connectedComponentIn hx⟩
    obtain ⟨T, hT⟩ := hne
    obtain ⟨z, hz⟩ := (TorusFamily.isConnected (hinc T hT)).nonempty
    exact connectedComponentIn_subset _ _ (huniv.superset (mem_univ z))
      ⟨(⟨z, T, hT, hz⟩, 0), by norm_num, h0 _⟩
  obtain ⟨T, hT, hyT⟩ := y.2
  have heq := connectedComponentIn_eq hyP
  set P := connectedComponentIn (cutSet c) (c (y, s))
  let e' : P ≃ₜ (Circle × Circle) × I := (Homeomorph.setCongr heq.symm).trans e
  rcases exists_isParallelBy_or_ends_of_product hfin hd hinc hc h0 hint hT y hyT hs e' with
    ⟨G, W, hG, hW⟩ | hends
  · exact (not_isParallelBy_of_minimal h hleast hT hG hW).elim
  have hbP : Canon.manifoldBoundary 3 P =
      Subtype.val ⁻¹' (c '' {p | p.2 = 1 ∨ p.2 = -1} ∪ (𝓡∂ 3).boundary M) :=
    manifoldBoundary_piece hS hc (mem_cutSet_end hc y hs)
  have hend : ∀ p : P, p ∈ Canon.manifoldBoundary 3 P ↔ (e' p).2 = 0 ∨ (e' p).2 = 1 := fun p => by
    rw [← e'.injective.mem_set_image, Canon.image_manifoldBoundary]
    exact Canon.mem_manifoldBoundary_torus_prod_interval_iff _
  -- the levels over the torus
  have hT' : Subtype.val '' (Subtype.val ⁻¹' T : Set ↥(⋃₀ 𝒯)) = T :=
    (Subtype.image_preimage_coe _ _).trans (inter_eq_right.2 (subset_sUnion_of_mem hT))
  have hTc : IsPreconnected (Subtype.val ⁻¹' T : Set ↥(⋃₀ 𝒯)) :=
    IsInducing.subtypeVal.isPreconnected_image.1
      (hT'.symm ▸ (TorusFamily.isConnected (hinc T hT)).isPreconnected)
  have hlev : ∀ t : ℝ, IsPreconnected (c '' ((Subtype.val ⁻¹' T) ×ˢ {t})) := fun t =>
    (hTc.prod isPreconnected_singleton).image _ hc.continuous.continuousOn
  have hmem : ∀ t : ℝ, (t = 1 ∨ t = -1) → ∀ p : ↥(⋃₀ 𝒯) × ℝ, (p.1 : M) ∈ T → p.2 = t → c p ∈ P →
      c '' ((Subtype.val ⁻¹' T) ×ˢ {t}) ⊆ P := fun t ht p hp hpt hpP => by
    rw [show P = connectedComponentIn (cutSet c) (c p) from connectedComponentIn_eq hpP]
    refine (hlev t).subset_connectedComponentIn ⟨p, ⟨hp, hpt⟩, rfl⟩ ?_
    rintro _ ⟨q, ⟨-, hq : q.2 = t⟩, rfl⟩
    exact mem_cutSet_end hc q.1 (hq ▸ ht)
  have hboth : ∀ t : ℝ, (t = 1 ∨ t = -1) → c (y, t) ∈ P := by
    by_contra! hno
    obtain ⟨t, ht, hno⟩ := hno
    have hlies : ∀ q : P, q ∈ Canon.manifoldBoundary 3 P →
        (q : M) ∈ c '' ((Subtype.val ⁻¹' T) ×ˢ {-t}) := fun q hq => by
      obtain ⟨p, ⟨hp, hp1⟩, hpq⟩ := hends q hq
      have hpt : p.2 ≠ t := fun e => hno
        (hmem t ht p hp e (hpq ▸ q.2) ⟨(y, t), ⟨hyT, rfl⟩, rfl⟩)
      refine ⟨p, ⟨hp, show p.2 = -t from ?_⟩, hpq⟩
      rcases ht with rfl | rfl <;> rcases hp1 with e | e
      exacts [(hpt e).elim, e, e.trans (neg_neg _).symm, (hpt e).elim]
    have hq : ∀ i : I, (i = 0 ∨ i = 1) →
        e'.symm ((1, 1), i) ∈ Canon.manifoldBoundary 3 P := fun i hi => by
      rw [hend, e'.apply_symm_apply]
      exact hi
    obtain ⟨p, ⟨hp, hpt⟩, hpq⟩ := hlies _ (hq 0 (.inl rfl))
    have hsub := hmem (-t) (by rcases ht with rfl | rfl <;> simp) p hp hpt
      (hpq ▸ Subtype.coe_prop _)
    set L : Set P := Subtype.val ⁻¹' (c '' ((Subtype.val ⁻¹' T) ×ˢ {-t}))
    have hL : IsPreconnected L := IsInducing.subtypeVal.isPreconnected_image.1 (by
      rw [Subtype.image_preimage_coe, inter_eq_right.2 hsub]
      exact hlev _)
    have := snd_eq_of_isPreconnected (hL.image e' e'.continuous.continuousOn) (by
      rintro _ ⟨q, ⟨p, ⟨hp, hpt : p.2 = -t⟩, hpq⟩, rfl⟩
      refine (hend q).1 (hbP.superset (.inl ⟨p, ?_, hpq⟩))
      rcases ht with rfl | rfl <;> simp [hpt])
      (mem_image_of_mem e' (hlies _ (hq 0 (.inl rfl))))
      (mem_image_of_mem e' (hlies _ (hq 1 (.inr rfl))))
    simp at this
  refine hclosed hT (y := y) hyT fun t ht z hz hzb => ?_
  rw [show piece _ _ = P from (connectedComponentIn_eq (hboth t ht)).symm] at hz
  exact hends ⟨z, hz⟩ (hbP.superset hzb)

omit [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [CompactSpace M] [ConnectedSpace M] h hC hint in
/-- **Two neighbouring Klein vertices** make up the whole tree: every vertex has two different
neighbours, and squares of elements that fix it commute. -/
theorem IsKleinVertex.forall_of_adj {X V : Type*} [Group X] [MulAction X V] {T : SimpleGraph V}
    (hT : IsTorusTree X T) {v w : V} (hvw : T.Adj v w) (hv : IsKleinVertex X T v)
    (hw : IsKleinVertex X T w) (u : V) :
    (∃ a b, a ≠ b ∧ T.Adj u a ∧ T.Adj u b) ∧
      ∀ g k : X, g • u = u → k • u = u → Commute (g * g) (k * k) := by
  -- the neighbours of a Klein vertex form one orbit
  have horb : ∀ {v w c : V}, IsKleinVertex X T v → T.Adj v w → T.Adj v c → ∃ g : X, g • w = c := by
    rintro v w c ⟨k, b, -, -, -, hall, -⟩ hw hc
    rcases hall w hw with rfl | rfl <;> rcases hall c hc with rfl | rfl
    exacts [⟨1, one_smul _ _⟩, ⟨k, rfl⟩, ⟨k⁻¹, inv_smul_smul _ _⟩, ⟨1, one_smul _ _⟩]
  have hstep : ∀ {v w u z : V}, IsKleinVertex X T v → T.Adj v w → T.Adj u z →
      (∃ g : X, g • v = u) → ∃ g : X, g • w = z := by
    rintro v w u z hv hvw huz ⟨g, rfl⟩
    have h := hT.smul_adj g⁻¹ huz
    rw [inv_smul_smul] at h
    obtain ⟨k, hk⟩ := horb hv hvw h
    exact ⟨g * k, by rw [mul_smul, hk, smul_inv_smul]⟩
  have hall : ∀ u, (∃ g : X, g • v = u) ∨ ∃ g : X, g • w = u := fun u => by
    obtain ⟨W⟩ := hT.isTree.connected.preconnected v u
    suffices key : ∀ (u z : V), T.Walk u z → ((∃ g : X, g • v = u) ∨ ∃ g : X, g • w = u) →
        (∃ g : X, g • v = z) ∨ ∃ g : X, g • w = z from key v u W (.inl ⟨1, one_smul _ _⟩)
    intro u z W
    induction W with
    | nil => exact id
    | cons hz _ ih => exact fun h => ih (h.symm.imp (hstep hw hvw.symm hz) (hstep hv hvw hz))
  -- the two properties at a Klein vertex and at its translates
  suffices key : ∀ {v : V}, IsKleinVertex X T v → ∀ g : X, (∃ a b, a ≠ b ∧ T.Adj (g • v) a ∧
      T.Adj (g • v) b) ∧ ∀ h k : X, h • g • v = g • v → k • g • v = g • v →
        Commute (h * h) (k * k) by
    rcases hall u with ⟨g, rfl⟩ | ⟨g, rfl⟩
    exacts [key hv g, key hw g]
  rintro v ⟨k, b, hk, hb, hkb, hnb, -⟩ g
  have hkb' : T.Adj v (k • b) := by
    have := hT.smul_adj k hb
    rwa [hk] at this
  refine ⟨⟨g • b, g • k • b, fun h => hkb (smul_left_cancel g h).symm, hT.smul_adj g hb,
    hT.smul_adj g hkb'⟩, ?_⟩
  have hnb' : ∀ c, T.Adj (g • v) c → c = g • b ∨ c = g • k • b := fun c hc => by
    have := hT.smul_adj g⁻¹ hc
    rw [inv_smul_smul] at this
    simpa only [inv_smul_eq_iff] using hnb _ this
  have hsq : ∀ x : X, x • g • v = g • v → (x * x) • g • b = g • b := fun x hx => by
    have hadj : ∀ {c}, T.Adj (g • v) c → T.Adj (g • v) (x • c) := fun hc => by
      have := hT.smul_adj x hc
      rwa [hx] at this
    have h1 := hadj (hT.smul_adj g hb)
    rw [mul_smul]
    rcases hnb' _ h1 with e | e
    · rw [e, e]
    · refine (hnb' _ (hadj h1)).resolve_right fun e' => hkb (smul_left_cancel g ?_)
      rw [← e, smul_left_cancel x (e'.trans e.symm)]
  exact fun x y hx hy => hT.isCommutativeTree.commute (hT.smul_adj g hb) _ _
    (by rw [mul_smul, hx, hx]) (hsq x hx) (by rw [mul_smul, hy, hy]) (hsq y hy)

/-- **No two neighbouring Klein vertices** in the tree of a torus decomposition of a manifold with
boundary. -/
theorem not_isKleinVertex_of_adj [IsManifold (𝓡∂ 3) ∞ M] (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M) (hinj : Canon.IsPi1Injective (Canon.manifoldBoundary 3 M))
    (hne : (Canon.manifoldBoundary 3 M).Nonempty) (hB : torusBoundary M ⊆ C.surfaceᶜ) {x₀ : M}
    [Infinite (FundamentalGroup M x₀)] {v w : Piece x₀ C.surfaceᶜ ⊕ Piece x₀ (torusBoundary M)}
    (hvw : (torusTree C x₀ hB).Adj v w)
    (hv : IsKleinVertex (FundamentalGroup M x₀) (torusTree C x₀ hB) v) :
    ¬ IsKleinVertex (FundamentalGroup M x₀) (torusTree C x₀ hB) w := fun hw => by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hall := hv.forall_of_adj (isTorusTree_torusTree hM hirr hinj h hC hB x₀) hvw hw
  have hor := Bridge.isOrientableManifold_of_isOrientableB_halfSpace hM
  obtain ⟨z, hz⟩ := hne
  let γ : Path x₀ z := PathConnectedSpace.somePath x₀ z
  by_cases hzt : z ∈ torusBoundary M
  · obtain ⟨⟨a, b, hab, ha, hb⟩, -⟩ := hall (.inr (Piece.of hzt (qmk γ)))
    rcases a with a | a <;> rcases b with b | b
    exacts [hab (congrArg Sum.inl ((show _ = a from ha).symm.trans hb)), hb, ha, ha]
  have hsub : Canon.manifoldBoundary 3 M ⊆ C.surfaceᶜ := fun y hy hyC => by
    rw [Canon.manifoldBoundary_eq_boundary] at hy
    exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (hint ⟨(⟨y, hyC⟩, 0), C.collar_zero _⟩) hy
  obtain ⟨a, b, hab⟩ := exists_not_commute_sq_boundary (x₀ := x₀) hor
    (hirr.toOther (.ofOther hor.1)) ⟨z, hz⟩ hzt
  let j : C(Canon.manifoldBoundary 3 M, ↥C.surfaceᶜ) := ⟨inclusion hsub, continuous_inclusion hsub⟩
  let ψ := (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm.toMonoidHom.comp
    (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(_, M)) ⟨z, hz⟩)
  have hψ : Injective ψ := (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm.injective.comp
    (hinj ⟨z, hz⟩)
  have hfix : ∀ a, ψ a • Piece.of (hsub hz) (qmk γ) = Piece.of (hsub hz) (qmk γ) := fun a =>
    (Piece.smul_mk_eq_iff _ _ γ).2 ⟨FundamentalGroup.map j ⟨z, hz⟩ a, by
      refine congrArg (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm ?_
      induction a using Path.Homotopic.Quotient.ind with | mk l => rfl⟩
  refine hab (hψ ?_)
  simpa only [map_mul] using ((hall (.inl (Piece.of (hsub hz) (qmk γ)))).2 (ψ a) (ψ b)
    (congrArg Sum.inl (hfix a)) (congrArg Sum.inl (hfix b))).eq

omit h hC hint in
/-- **The pieces of a least cut have groups that are not commutative**, if the group of the manifold
is not commutative. -/
theorem IsLeastCut.exists_not_commute [IsManifold (𝓡∂ 3) ∞ M] (h : IsLeastCut C)
    (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : Manifold3.IsIrreducible M)
    (hinj : Canon.IsPi1Injective (Canon.manifoldBoundary 3 M))
    (hne : (Canon.manifoldBoundary 3 M).Nonempty) {x₀ : M}
    (hnc : ∃ a b : FundamentalGroup M x₀, ¬ Commute a b) {x : M} (hx : x ∈ cutSet C.collar) :
    ∃ a b : FundamentalGroup ↥(piece C x) (pieceBase hx), ¬ Commute a b := by
  by_contra! hcomm
  have hint := h.range_subset_interior
  have hP := h.isTorusPiece hM hirr hinj hne hx
  obtain ⟨𝒯, h, hleast, hC⟩ := h
  by_cases hout : piece C x ∩ Canon.manifoldBoundary 3 M ⊆ torusBoundary M
  · obtain ⟨hX, -⟩ := hP.isToralPiece_of_boundary h hC hint hx hout
    obtain ⟨e⟩ := nonempty_homeomorph_torus_prod_of_commute hX
      (isVirtuallyBoundary_of_commute hX hP.seifertFibration_or_isAtoroidal hcomm) hcomm
    rcases 𝒯.eq_empty_or_nonempty with rfl | hT
    · -- the piece is the manifold
      have huniv : piece C x = univ := by
        have hcut : cutSet C.collar = univ := eq_univ_of_forall fun y ⟨p, _⟩ =>
          notMem_empty _ ((hC.trans sUnion_empty).subset p.1.2)
        rw [piece, hcut, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
      let e' : M ≃ₜ (Circle × Circle) × I :=
        (Homeomorph.Set.univ M).symm.trans ((Homeomorph.setCongr huniv.symm).trans e)
      obtain ⟨a, b, hab⟩ := hnc
      refine hab ((Canon.fundamentalGroup_map_bijective_of_homeomorph e' x₀).1 ?_)
      simpa only [map_mul] using (commute_thickenedTorus _ _).eq
    · rw [Canon.manifoldBoundary_eq_boundary] at hne
      exact (isEmpty_homeomorph_product h hC hint hleast hT hne hx).false e
  -- a boundary component that is no torus
  obtain ⟨z, ⟨hzP, hz⟩, hzt⟩ := not_subset.1 hout
  have : Nontrivial (FundamentalGroup M x₀) :=
    let ⟨a, b, hab⟩ := hnc
    ⟨a, b, fun h => hab (h ▸ Commute.refl a)⟩
  have hor := Bridge.isOrientableManifold_of_isOrientableB_halfSpace hM
  obtain ⟨a, b, hab⟩ := exists_not_commute_sq_boundary (x₀ := x₀) hor
    (hirr.toOther (.ofOther hor.1)) ⟨z, hz⟩ hzt
  have := hP.connectedSpace
  have := hP.isOrientableManifold.1.locallyPathConnectedSpace
  have : PathConnectedSpace ↥(piece C x) := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hcomm' : ∀ c d : FundamentalGroup ↥(piece C x) ⟨z, hzP⟩, Commute c d := fun c d => by
    let φ := FundamentalGroup.fundamentalGroupMulEquivOfPath
      (PathConnectedSpace.somePath (pieceBase hx) ⟨z, hzP⟩)
    simpa only [MulEquiv.apply_symm_apply] using (hcomm (φ.symm c) (φ.symm d)).map φ
  -- the loops in the boundary stay in the piece
  have hlift : ∀ a : FundamentalGroup (Canon.manifoldBoundary 3 M) ⟨z, hz⟩,
      ∃ c : FundamentalGroup ↥(piece C x) ⟨z, hzP⟩,
        FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ _ c =
          FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(_, M)) ⟨z, hz⟩ a :=
    fun a => by
      induction a using Path.Homotopic.Quotient.ind with | mk l =>
      have hl : ∀ t, (l t : M) ∈ piece C x := fun t => by
        rw [piece, connectedComponentIn_eq hzP]
        refine (isPreconnected_range (continuous_subtype_val.comp l.continuous))
          |>.subset_connectedComponentIn ⟨0, congrArg Subtype.val l.source⟩ ?_ ⟨t, rfl⟩
        rintro _ ⟨t, rfl⟩ ⟨p, -, e⟩
        exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hint ⟨p, e⟩)
          (Canon.manifoldBoundary_eq_boundary.subset (l t).2)
      exact ⟨qmk ⟨⟨fun t => ⟨l t, hl t⟩, by fun_prop⟩, by simp, by simp⟩, rfl⟩
  obtain ⟨c, hc⟩ := hlift (a * a)
  obtain ⟨d, hd⟩ := hlift (b * b)
  refine hab (hinj ⟨z, hz⟩ ?_)
  have := ((hcomm' c d).map (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ _)).eq
  rwa [hc, hd, ← map_mul, ← map_mul] at this

end UniversalPairing
