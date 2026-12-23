/-
The tree of tori of a closed three-manifold.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.GivenTori
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.Products

/-!
# The tree of tori of a closed three-manifold

Let a closed orientable irreducible three-manifold contain an incompressible torus, and let its
group not be solvable.  Then the group acts on a tree of tori whose vertices are hyperbolic, Seifert
or Klein vertices, and no two neighbours are Klein vertices.  The manifold itself may be Seifert
fibred.

The tree is that of a torus decomposition with at least one torus and without superfluous tori.  If
a piece were a product, then both of its ends would lie beside one torus, and the tree would be a
line.  Two neighbouring Klein vertices make up a line, too.  A group that acts on a line with
commutative edge groups is solvable.

The decomposition may contain given tori, as long as no component of their complement has a
commutative group.

## Main results

* `UniversalPairing.isSolvable_of_two_neighbours`: groups that act on a line.
* `UniversalPairing.exists_cut_isTorusTree`: the tree, with given tori.
* `UniversalPairing.exists_isTorusTree_of_isInnerTorus`: the tree.
-/

noncomputable section

open Set Function Topology MulAction
open Canon (Piece TwoSidedCut)
open Canon.TreeSplitting (PreservesAdj)
open LowDimensionalTopology.Chambers
open Manifold3 (IsTorusDecomposition)
open NormalSurfaces NormalSurfaces.TorusUniqueness
open Path.Homotopic.Quotient renaming mk → qmk
open scoped Manifold ContDiff unitInterval

namespace UniversalPairing

/-- **Groups that act on a line.**  Let two neighbours have two neighbours each, all of them
translates of the two.  If the elements that fix an edge commute, then the group is solvable. -/
theorem isSolvable_of_two_neighbours {G V : Type*} [Group G] [MulAction G V] {T : SimpleGraph V}
    (hT : T.IsTree) (hadj : PreservesAdj G T) {v w : V} (hvw : T.Adj v w)
    (hcomm : ∀ g k : G, g • v = v → g • w = w → k • v = v → k • w = w → Commute g k)
    (h2 : ∀ u, u = v ∨ u = w → ∃ a b, a ≠ b ∧ ∀ x, T.Adj u x ↔ x = a ∨ x = b)
    (hor : ∀ u, u = v ∨ u = w → ∀ x, T.Adj u x → ∃ g : G, g • v = x ∨ g • w = x) :
    Group.IsSolvable G := by
  have hback : ∀ (g : G) {a x}, T.Adj (g • a) x → T.Adj a (g⁻¹ • x) := fun g a x h => by
    simpa using hadj g⁻¹ h
  have hall : ∀ u, ∃ g : G, g • v = u ∨ g • w = u := fun u => by
    obtain ⟨W⟩ := hT.connected.preconnected v u
    suffices key : ∀ (a b : V), T.Walk a b → (∃ g : G, g • v = a ∨ g • w = a) →
        ∃ g : G, g • v = b ∨ g • w = b from key v u W ⟨1, .inl (one_smul _ _)⟩
    intro a b W
    induction W with
    | nil => exact id
    | @cons a x b hax _ ih =>
      rintro ⟨g, hg⟩
      obtain ⟨k, hk⟩ : ∃ k : G, k • v = g⁻¹ • x ∨ k • w = g⁻¹ • x := by
        rcases hg with rfl | rfl
        exacts [hor _ (.inl rfl) _ (hback g hax), hor _ (.inr rfl) _ (hback g hax)]
      exact ih ⟨g * k, by simpa only [mul_smul, eq_inv_smul_iff] using hk⟩
  have h2' : ∀ u, ∃ a b, a ≠ b ∧ ∀ x, T.Adj u x ↔ x = a ∨ x = b := fun u => by
    obtain ⟨g, hg⟩ := hall u
    obtain ⟨z, hz, rfl⟩ : ∃ z, (z = v ∨ z = w) ∧ g • z = u := by
      rcases hg with h | h
      exacts [⟨v, .inl rfl, h⟩, ⟨w, .inr rfl, h⟩]
    obtain ⟨a, b, hab, h⟩ := h2 z hz
    refine ⟨g • a, g • b, fun e => hab (smul_left_cancel g e), fun x => ?_⟩
    rw [← inv_smul_eq_iff, ← inv_smul_eq_iff, ← h]
    exact ⟨hback g, fun h => by simpa using hadj g h⟩
  have key : ∀ {Q : Type} [Group Q] [Group.IsSolvable Q] (π : G →* Q),
      (∀ g, π g = 1 ↔ g • v = v ∧ g • w = w) → Group.IsSolvable G := fun π hex => by
    have : Group.IsSolvable π.ker := Group.isSolvable_of_comm fun g k => Subtype.ext
      (hcomm g k ((hex g).1 g.2).1 ((hex g).1 g.2).2 ((hex k).1 k.2).1 ((hex k).1 k.2).2)
    exact Group.isSolvable_of_ker_le_range π.ker.subtype π (by rw [Subgroup.range_subtype])
  have := isSolvable_dihedralGroup 0
  rcases LowDimensionalTopology.Sol.exists_quotientHom_of_line hT hadj h2' hvw (R := {v, w}) (toFinite _)
      (fun u => by
        obtain ⟨g, hg⟩ := hall u
        exact ⟨g⁻¹, hg.imp (fun e => by rw [← e, inv_smul_smul])
          fun e => by rw [← e, inv_smul_smul]; rfl⟩) with ⟨π, -, hex⟩ | ⟨π, -, hex⟩
  exacts [key π hex, key π hex]

/-- **Two neighbouring Klein vertices** make up a line. -/
theorem IsKleinVertex.isSolvable_of_adj {X V : Type*} [Group X] [MulAction X V] {T : SimpleGraph V}
    (hT : IsTorusTree X T) {v w : V} (hvw : T.Adj v w) (hv : IsKleinVertex X T v)
    (hw : IsKleinVertex X T w) : Group.IsSolvable X := by
  have h2 : ∀ {u}, IsKleinVertex X T u → ∃ a b, a ≠ b ∧ ∀ x, T.Adj u x ↔ x = a ∨ x = b := by
    rintro u ⟨k, b, hk, hb, hkb, hall, -⟩
    refine ⟨b, k • b, hkb.symm, fun x => ⟨hall x, ?_⟩⟩
    rintro (rfl | rfl)
    · exact hb
    · have := hT.smul_adj k hb
      rwa [hk] at this
  have horb : ∀ {u a b}, IsKleinVertex X T u → T.Adj u a → T.Adj u b → ∃ g : X, g • a = b := by
    rintro u a b ⟨k, c, -, -, -, hall, -⟩ ha hb
    rcases hall a ha with rfl | rfl <;> rcases hall b hb with rfl | rfl
    exacts [⟨1, one_smul _ _⟩, ⟨k, rfl⟩, ⟨k⁻¹, inv_smul_smul _ _⟩, ⟨1, one_smul _ _⟩]
  refine isSolvable_of_two_neighbours hT.isTree (fun g _ _ h => hT.smul_adj g h) hvw
    (fun g k h1 h2 h3 h4 => hT.isCommutativeTree.commute hvw g k h1 h2 h3 h4) ?_ ?_
  · rintro u (rfl | rfl)
    exacts [h2 hv, h2 hw]
  · rintro u (rfl | rfl) x hx
    exacts [(horb hv hvw hx).imp fun _ => .inr, (horb hw hvw.symm hx).imp fun _ => .inl]

/-- **A path that starts in a piece** and misses the surfaces beside it misses the whole surface. -/
theorem forall_mem_compl_of_ends {M : Type*} [TopologicalSpace M] [T2Space M]
    [LocallyPathConnectedSpace M] (C : TwoSidedCut M) {N : Set M} (hN : IsClosed N) {x y : M}
    (hx : x ∈ cutSet C.collar) (hends : ∀ (q : C.surface) (s : ℝ), (s = 1 ∨ s = -1) →
      C.collar (q, s) ∈ piece C x → (q : M) ∈ N) (η : Path x y) (hη : ∀ t, η t ∉ N) (t : I) :
    η t ∈ C.surfaceᶜ := by
  have hS : IsOpen C.surfaceᶜ := C.isCompact.isClosed.isOpen_compl
  have hnhds {u : I} (hu : η u ∈ C.surfaceᶜ) : ∀ᶠ v in 𝓝 u, JoinedIn C.surfaceᶜ (η u) (η v) :=
    η.continuous.continuousAt.preimage_mem_nhds
      ((hS.pathComponentIn (η u)).mem_nhds (mem_pathComponentIn_self hu))
  suffices h : {t | JoinedIn C.surfaceᶜ x (η t)} = univ from
    JoinedIn.target_mem (h ▸ mem_univ t : t ∈ {t | JoinedIn C.surfaceᶜ x (η t)})
  refine IsClopen.eq_univ ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun t ht => ?_),
    isOpen_iff_mem_nhds.2 fun t ht => ?_⟩ ⟨0, by
      rw [mem_ofPred_eq, η.source]
      exact JoinedIn.refl (cutSet_subset_compl C hx)⟩
  · by_cases hz : η t ∈ C.surface
    · have hU : IsOpen (C.collar '' {p | (p.1 : M) ∉ N}) := C.isOpenEmbedding.isOpenMap _
        (hN.isOpen_compl.preimage (continuous_subtype_val.comp continuous_fst))
      filter_upwards [η.continuous.continuousAt.preimage_mem_nhds
        (hU.mem_nhds ⟨(⟨_, hz⟩, 0), hη t, C.collar_zero _⟩)]
      rintro u ⟨⟨q, s⟩, hq, hqu⟩ hu
      change JoinedIn C.surfaceᶜ x (η u) at hu
      rw [← hqu] at hu
      have hs : s ≠ 0 := fun h => hu.target_mem (C.collar_mem_surface_iff.2 h)
      obtain ⟨a, ha, has⟩ : ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ 0 < a * s := by
        rcases hs.lt_or_gt with h | h
        exacts [⟨-1, .inr rfl, by linarith⟩, ⟨1, .inl rfl, by linarith⟩]
      have ha0 : a ≠ 0 := by rintro rfl; simp at has
      obtain ⟨ζ, hζ, -⟩ := Piece.of_eq_of_iff.1 (C.side_edgeAt ha0 hs has (.refl _))
      obtain ⟨ξ, hξ⟩ := hu.trans (JoinedIn.symm ⟨ζ, hζ⟩)
      obtain ⟨ξ', hξ', -⟩ := exists_pushed C ξ hξ hx (mem_cutSet_end C.isOpenEmbedding q ha)
      exact hq (hends q a ha ((isPreconnected_range ξ'.continuous).subset_connectedComponentIn
        ξ'.source_mem_range (range_subset_iff.2 hξ') ξ'.target_mem_range))
    · filter_upwards [hnhds hz] with u hu hu'
      exact ht (hu'.trans hu.symm)
  · filter_upwards [hnhds ht.target_mem] with u hu
    exact ht.trans hu

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M] (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : Manifold3.IsIrreducible M)
  (hbdM : (𝓡∂ 3).boundary M = ∅) {𝒯 : Set (Set M)} (h : IsTorusDecomposition (𝓡∂ 3) 𝒯)
  (hne : 𝒯.Nonempty) {C : TwoSidedCut M} (hC : C.surface = ⋃₀ 𝒯) {𝒰 : Set (Set M)} (hU : 𝒰 ⊆ 𝒯)
  {x₀ : M} (hreg : ∀ w : Piece x₀ (⋃₀ 𝒰)ᶜ, ∃ g k : FundamentalGroup M x₀,
    g • w = w ∧ k • w = w ∧ ¬ Commute g k)
  (hleast : ∀ 𝒮 ⊂ 𝒯, 𝒮.Nonempty → 𝒰 ⊆ 𝒮 → ¬ IsTorusDecomposition (𝓡∂ 3) 𝒮)

include h hC hU hreg in
omit [SecondCountableTopology M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [ConnectedSpace M] in
/-- **A piece that is a product** lies beside a torus that may be left out. -/
theorem exists_notMem_of_product {x : M} (hx : x ∈ cutSet C.collar) (γ : Path x₀ x)
    (e : ↥(piece C x) ≃ₜ (Circle × Circle) × I) : ∃ (q : C.surface) (s : ℝ), (s = 1 ∨ s = -1) ∧
      C.collar (q, s) ∈ piece C x ∧ (q : M) ∉ ⋃₀ 𝒰 := by
  by_contra hno
  push Not at hno
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have hUC : ⋃₀ 𝒰 ⊆ C.surface := hC ▸ sUnion_subset_sUnion hU
  have hcl : IsClosed (⋃₀ 𝒰) := (((TorusFamily.finite h).subset hU).isCompact_sUnion fun T hT =>
    TorusFamily.isCompact (TorusFamily.isIncompressibleTorus_of_mem h (hU hT))).isClosed
  have hxU : x ∈ (⋃₀ 𝒰)ᶜ := fun hxU => cutSet_subset_compl C hx (hUC hxU)
  have hfix {g : FundamentalGroup M x₀} (hg : g • Piece.of hxU (qmk γ) = Piece.of hxU (qmk γ)) :
      ∃ g', pieceHom hx γ g' = g := by
    rw [Piece.smul_of] at hg
    obtain ⟨η, hη, he⟩ := Piece.of_eq_of_iff.1 hg
    refine exists_pieceHom_eq hx ?_
    rw [Piece.smul_of]
    exact Piece.of_eq_of_iff.2 ⟨η, forall_mem_compl_of_ends C hcl hx hno η hη, he⟩
  obtain ⟨g, k, hg, hk, hgk⟩ := hreg (Piece.of hxU (qmk γ))
  obtain ⟨g, rfl⟩ := hfix hg
  obtain ⟨k, rfl⟩ := hfix hk
  refine hgk (Commute.map ((FundamentalGroup.map_homeomorph_bijective e _).1 ?_) _)
  rw [map_mul, map_mul]
  exact commute_thickenedTorus _ _

include hbdM h hC

include hU hreg hleast in
omit [IsManifold (𝓡∂ 3) ∞ M] [ConnectedSpace M] in
/-- **A piece that is a product has both ends beside one torus.** -/
theorem exists_torus_of_product {x : M} (hx : x ∈ cutSet C.collar) (γ : Path x₀ x)
    (e : ↥(piece C x) ≃ₜ (Circle × Circle) × I) :
    ∃ T ∈ 𝒯, ∀ (q : C.surface) (s : ℝ), (s = 1 ∨ s = -1) → C.collar (q, s) ∈ piece C x →
      (q : M) ∈ T := by
  obtain ⟨y, s, hs, hys, hyU⟩ := exists_notMem_of_product h hC hU hreg hx γ e
  obtain ⟨S, c, hcpt, hc, h0⟩ := C
  subst hC
  have hfin := TorusFamily.finite h
  have hd := TorusFamily.pairwiseDisjoint h
  have hinc := fun T (hT : T ∈ 𝒯) => TorusFamily.isIncompressibleTorus_of_mem h hT
  have hint : range c ⊆ (𝓡∂ 3).interior M := by
    rw [← ModelWithCorners.compl_boundary, hbdM, compl_empty]
    exact subset_univ _
  obtain ⟨T, hT, hyT⟩ := y.2
  have hTU : T ∉ 𝒰 := fun hTU => hyU ⟨T, hTU, hyT⟩
  have hP : connectedComponentIn (cutSet c) x = connectedComponentIn (cutSet c) (c (y, s)) :=
    connectedComponentIn_eq hys
  rcases exists_isParallelBy_or_ends_of_product hfin hd hinc hc h0 hint hT y hyT hs
    ((Homeomorph.setCongr hP.symm).trans e) with ⟨G, W, hG, hW⟩ | hends
  · obtain ⟨G, W, hG, hW, -, hno⟩ :=
      exists_isParallelBy_innermost hfin hd hinc ⟨c, hc, h0⟩ hT hG hW
    have hG' := hG.resolve_right fun ⟨x, hx, _⟩ => notMem_empty x (hbdM ▸ hx)
    exact (hleast _ (sdiff_singleton_ssubset.2 hT) ⟨G, hG'⟩ (subset_sdiff_singleton hU hTU)
      (isTorusDecomposition_sdiff_of_isParallelBy h hT (.inl hG'.1) hW hno)).elim
  · refine ⟨T, hT, fun q t ht hq => ?_⟩
    have hq' : c (q, t) ∈ connectedComponentIn (cutSet c) (c (y, s)) := hP ▸ hq
    obtain ⟨p, ⟨hp, -⟩, hpq⟩ := hends ⟨_, hq'⟩ (by
      rw [manifoldBoundary_piece hcpt hc (mem_cutSet_end hc y hs)]
      exact .inl ⟨(q, t), ht, rfl⟩)
    rwa [show p = (q, t) from hc.injective hpq] at hp

include hU hreg hleast in
omit [IsManifold (𝓡∂ 3) ∞ M] [ConnectedSpace M] in
/-- The edges at the vertex of a product are translates of each other. -/
theorem exists_smul_eq_of_product {x : M} (hx : x ∈ cutSet C.collar) (γ : Path x₀ x)
    (e : ↥(piece C x) ≃ₜ (Circle × Circle) × I) {d d' : Piece x₀ C.surface}
    (hd : C.minus d = Piece.of (cutSet_subset_compl C hx) (qmk γ) ∨
      C.plus d = Piece.of (cutSet_subset_compl C hx) (qmk γ))
    (hd' : C.minus d' = Piece.of (cutSet_subset_compl C hx) (qmk γ) ∨
      C.plus d' = Piece.of (cutSet_subset_compl C hx) (qmk γ)) :
    ∃ g : FundamentalGroup M x₀, g • d = d' := by
  obtain ⟨T, hT, hall⟩ := exists_torus_of_product hbdM h hC hU hreg hleast hx γ e
  have key : ∀ (a : ℝ) (ha : a ≠ 0), (a = 1 ∨ a = -1) → ∀ {y : M} (hy : y ∈ C.surface)
      (p : Path.Homotopic.Quotient x₀ y), C.side ha (Piece.of hy p) =
        Piece.of (cutSet_subset_compl C hx) (qmk γ) → y ∈ T := fun a ha ha' y hy p he => by
    rw [C.side_of, Piece.of_eq_of_iff] at he
    obtain ⟨η, hη, -⟩ := he
    obtain ⟨η', hη', -⟩ := exists_pushed C η hη (mem_cutSet_end C.isOpenEmbedding ⟨y, hy⟩ ha') hx
    exact hall ⟨y, hy⟩ a ha' ((isPreconnected_range η'.continuous).subset_connectedComponentIn
      η'.target_mem_range (range_subset_iff.2 hη') η'.source_mem_range)
  obtain ⟨y, hy, p, rfl⟩ := d.exists_of
  obtain ⟨y', hy', p', rfl⟩ := d'.exists_of
  have h1 : y ∈ T := hd.elim (key (-1) (by norm_num) (.inr rfl) hy p)
    (key 1 one_ne_zero (.inl rfl) hy p)
  have h2 : y' ∈ T := hd'.elim (key (-1) (by norm_num) (.inr rfl) hy' p')
    (key 1 one_ne_zero (.inl rfl) hy' p')
  obtain ⟨f⟩ := TorusFamily.nonempty_homeomorph (TorusFamily.isIncompressibleTorus_of_mem h hT)
  have hTp : IsPathConnected T :=
    isPathConnected_iff_pathConnectedSpace.2 (f.surjective.pathConnectedSpace f.continuous)
  exact exists_smul_of_joinedIn ((hTp.joinedIn y h1 y' h2).mono (hC ▸ subset_sUnion_of_mem hT))
    hy hy' p p'

include hM hirr hne

/-- The elements that fix the vertex of a product fix its neighbours. -/
theorem smul_eq_of_product {x : M} (hx : x ∈ cutSet C.collar) (γ : Path x₀ x)
    (e : ↥(piece C x) ≃ₜ (Circle × Circle) × I) {g : FundamentalGroup M x₀}
    (hg : g • Piece.of (cutSet_subset_compl C hx) (qmk γ) =
      Piece.of (cutSet_subset_compl C hx) (qmk γ)) {a : Piece x₀ C.surfaceᶜ}
    (ha : (C.graph x₀).Adj (Piece.of (cutSet_subset_compl C hx) (qmk γ)) a) : g • a = a := by
  obtain ⟨f, -, -, hsurj, hf⟩ := exists_planes_of_rep hM hirr hbdM h hne hC hx γ
  obtain ⟨w, rfl⟩ := hsurj a ha
  obtain ⟨g, rfl⟩ := exists_pieceHom_eq hx hg
  rw [← hf]
  congr 1
  obtain ⟨z, hz, q, rfl⟩ := w.exists_of
  obtain ⟨δ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  have htop := range_eq_top_of_homeomorph_torus_prod
    (piece_facts hM hirr hbdM h hne hC hx).1 e ⟨z, hz⟩
  obtain ⟨b, hb⟩ := MonoidHom.range_eq_top.1 htop
    (FundamentalGroup.fundamentalGroupMulEquivOfPath δ g)
  exact (Piece.smul_mk_eq_iff g hz δ).2 ⟨b, (MulEquiv.symm_apply_eq _).2 hb⟩

include hU hreg hleast

/-- **A manifold with a piece that is a product has a solvable group.** -/
theorem isSolvable_of_product {x : M} (hx : x ∈ cutSet C.collar) (γ : Path x₀ x)
    (e : ↥(piece C x) ≃ₜ (Circle × Circle) × I) : Group.IsSolvable (FundamentalGroup M x₀) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hX := (piece_facts hM hirr hbdM h hne hC hx).1
  obtain ⟨z, hz⟩ := hX.boundary_nonempty
  obtain ⟨a, b, hab, hnb⟩ := exists_two_neighbours hM hirr hbdM h hne hC exists_nhds_loops_null hx γ
    ⟨⟨z, hz⟩, by rw [range_eq_top_of_homeomorph_torus_prod hX e]; infer_instance⟩
  have hfix := fun {g} hg {a} =>
    smul_eq_of_product hM hirr hbdM h hne hC hx γ e (g := g) hg (a := a)
  have horb := fun {d d'} => exists_smul_eq_of_product hbdM h hC hU hreg hleast hx γ e
    (d := d) (d' := d')
  set v := Piece.of (cutSet_subset_compl C hx) (qmk γ)
  have hva := (hnb a).2 (.inl rfl)
  have hvb := (hnb b).2 (.inr rfl)
  -- an element moves the first edge to the second
  obtain ⟨g, hgv, hga⟩ : ∃ g : FundamentalGroup M x₀, g • v = b ∧ g • a = v := by
    rcases (C.graph_adj_iff exists_nhds_loops_null).1 hva with ⟨d, h1, h2⟩ | ⟨d, h1, h2⟩ <;>
      rcases (C.graph_adj_iff exists_nhds_loops_null).1 hvb with ⟨d', h3, h4⟩ | ⟨d', h3, h4⟩
    · obtain ⟨g, rfl⟩ := horb (.inl h1) (.inl h3)
      rw [C.minus_smul, h1] at h3
      rw [C.plus_smul, h2, hfix h3 hva] at h4
      exact (hab h4).elim
    · obtain ⟨g, rfl⟩ := horb (.inl h1) (.inr h4)
      exact ⟨g, by rw [← h3, C.minus_smul, h1], by rw [← h4, C.plus_smul, h2]⟩
    · obtain ⟨g, rfl⟩ := horb (.inr h2) (.inl h3)
      exact ⟨g, by rw [← h4, C.plus_smul, h2], by rw [← h3, C.minus_smul, h1]⟩
    · obtain ⟨g, rfl⟩ := horb (.inr h2) (.inr h4)
      rw [C.plus_smul, h2] at h4
      rw [C.minus_smul, h1, hfix h4 hva] at h3
      exact (hab h3).elim
  have hadj := C.preservesAdj (x₀ := x₀)
  have hnb' : ∀ x, (C.graph x₀).Adj b x ↔ x = v ∨ x = g • b := fun x => by
    have h1 : (C.graph x₀).Adj b x ↔ (C.graph x₀).Adj v (g⁻¹ • x) :=
      ⟨fun h => by simpa [← hgv] using hadj g⁻¹ h, fun h => by simpa [hgv] using hadj g h⟩
    rw [h1, hnb, inv_smul_eq_iff, inv_smul_eq_iff, hga]
  refine isSolvable_of_two_neighbours (C.isTree_graph exists_nhds_loops_null) hadj hvb
    (fun g k h1 h2 h3 h4 => commute_of_fix_adj h hC hvb h1 h2 h3 h4) ?_ ?_
  · rintro u (h | h) <;> rw [h]
    exacts [⟨a, b, hab, hnb⟩, ⟨v, g • b, fun e => hab (smul_left_cancel g (hga.trans e)), hnb'⟩]
  · rintro u (h | h) x hx <;> rw [h] at hx
    · rcases (hnb x).1 hx with h | h <;> rw [h]
      exacts [⟨g⁻¹, .inl (inv_smul_eq_iff.2 hga.symm)⟩, ⟨1, .inr (one_smul _ _)⟩]
    · rcases (hnb' x).1 hx with h | h <;> rw [h]
      exacts [⟨1, .inl (one_smul _ _)⟩, ⟨g, .inr rfl⟩]

/-- **The tree of tori of a decomposition** of a closed manifold whose group is not solvable. -/
theorem isTorusTree_of_closed [Infinite (FundamentalGroup M x₀)]
    (hsol : ¬ Group.IsSolvable (FundamentalGroup M x₀)) :
    IsTorusTree (FundamentalGroup M x₀) (C.graph x₀) ∧
      ∀ v, IsLatticeVertex (FundamentalGroup M x₀) (C.graph x₀) v ∨
        (∃ t : FundamentalGroup M x₀, IsSeifertVertex (C.graph x₀) v t) ∨
        IsKleinVertex (FundamentalGroup M x₀) (C.graph x₀) v := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hb : Canon.manifoldBoundary 3 M = ∅ := by rw [Canon.manifoldBoundary_eq_boundary, hbdM]
  have hL := isTorusTree_torusTree hM hirr (fun y => (notMem_empty y.1 (hb ▸ y.2)).elim) h hC
    (fun y hy => (notMem_empty y (hb ▸ hy.1)).elim) x₀
  refine ⟨
    { isTree := C.isTree_graph exists_nhds_loops_null
      smul_adj := fun g _ _ hab => C.preservesAdj g hab
      smul_ne := fun g _ _ hab h1 h2 => C.noInversion exists_nhds_loops_null g hab h1 h2
      finite_edges := exists_finite_edges h hC
      edge := fun {a b} hab => ?_
      torsionFree := hL.torsionFree }, fun v => ?_⟩
  · obtain ⟨e⟩ := hL.edge (a := .inl a) (b := .inl b) hab
    exact ⟨(MulEquiv.subgroupCongr (by ext g; simp [mem_stabilizer_iff])).trans e⟩
  obtain ⟨x, hx, γ, rfl⟩ := exists_rep v
  obtain ⟨hX, -, hkind, -, -⟩ := piece_facts hM hirr hbdM h hne hC hx
  obtain ⟨f, hadj, hinj, hsurj, hequiv⟩ := exists_planes_of_rep hM hirr hbdM h hne hC hx γ
  have hφ := pieceHom_injective hM hirr hbdM h hne hC hx γ
  rcases hkind.elim .inl (Manifold3.seifert_or_finiteVolume_of_isGeomAtoroidal hX)
    with ⟨⟨S⟩⟩ | ⟨S, hS⟩
  swap
  · exact .inl (isLatticeVertex_of_planes hX S hS hφ (range_pieceHom hx γ) hadj hinj hsurj hequiv)
  have := hX.compactSpace
  have := hX.connectedSpace
  obtain ⟨u, hu⟩ := exists_isOrbitClass S (pieceBase hx)
  rcases isSeifertVertex_or_isKleinVertex hX hu hφ (range_pieceHom hx γ) hadj hinj hsurj hequiv
    with hv | hv | hv
  · exact .inr (.inl ⟨_, hv⟩)
  · exact .inr (.inr hv)
  · obtain ⟨e⟩ := nonempty_homeomorph_torus_prod_of_commute hX
      (isVirtuallyBoundary_of_commute hX (.inl ⟨S⟩) hv) hv
    exact (hsol (isSolvable_of_product hM hirr hbdM h hne hC hU hreg hleast hx γ e)).elim

omit hM hirr hbdM h hne hC hU hreg hleast [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]

/-- **The tree of tori of a closed three-manifold** with given tori.  The manifold contains an
incompressible torus, its group is not solvable, and no component of the complement of the given
tori has a commutative group. -/
theorem exists_cut_isTorusTree (hor : Manifold.IsOrientableB (𝓡 3) M)
    (hirr : Manifold3.IsIrreducible M) {F : Set M} (hF : IsInnerTorus F) {x : M}
    (hsol : ¬ Group.IsSolvable (FundamentalGroup M x)) {𝒰 : Set (Set M)} (hfin : 𝒰.Finite)
    (hd : 𝒰.PairwiseDisjoint id) (hU : ∀ T ∈ 𝒰, IsInnerTorus T)
    (hreg : ∀ w : Piece x (⋃₀ 𝒰)ᶜ, ∃ g k : FundamentalGroup M x,
      g • w = w ∧ k • w = w ∧ ¬ Commute g k) :
    ∃ C : TwoSidedCut M, ⋃₀ 𝒰 ⊆ C.surface ∧ IsClopen (Subtype.val ⁻¹' ⋃₀ 𝒰 : Set C.surface) ∧
      IsTorusTree (FundamentalGroup M x) (C.graph x) ∧
      (∀ v, IsLatticeVertex (FundamentalGroup M x) (C.graph x) v ∨
        (∃ t : FundamentalGroup M x, IsSeifertVertex (C.graph x) v t) ∨
          IsKleinVertex (FundamentalGroup M x) (C.graph x) v) ∧
      ∀ ⦃v w⦄, (C.graph x).Adj v w → IsKleinVertex (FundamentalGroup M x) (C.graph x) v →
        ¬ IsKleinVertex (FundamentalGroup M x) (C.graph x) w := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨_, _, hM, hbdM, S, rfl⟩ := exists_bandFamily_tori_eq hor hfin hd hU
  clear hor
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := infinite_of_isInnerTorus hF x
  obtain ⟨𝒯, h, hne, hsub, hleast⟩ := exists_isTorusDecomposition_superset hM hirr hbdM hF S
  obtain ⟨C, hC⟩ := exists_cut_of_isTorusDecomposition h
  obtain ⟨hT, hV⟩ := isTorusTree_of_closed hM hirr hbdM h hne hC hsub hreg hleast hsol
  have hcl {𝒮 : Set (Set M)} (h𝒮 : 𝒮 ⊆ 𝒯) : IsClosed (Subtype.val ⁻¹' ⋃₀ 𝒮 : Set C.surface) :=
    (((TorusFamily.finite h).subset h𝒮).isCompact_sUnion fun T hT => TorusFamily.isCompact
      (TorusFamily.isIncompressibleTorus_of_mem h (h𝒮 hT))).isClosed.preimage continuous_subtype_val
  refine ⟨C, hC ▸ sUnion_subset_sUnion hsub, ⟨hcl hsub, isClosed_compl_iff.1 ?_⟩, hT, hV,
    fun v w hvw hv hw => hsol (hv.isSolvable_of_adj hT hvw hw)⟩
  convert hcl (𝒮 := 𝒯 \ S.tori) sdiff_subset using 1
  ext ⟨y, hy⟩
  obtain ⟨T, hT, hyT⟩ := hC ▸ hy
  refine ⟨fun hyS => ⟨T, ⟨hT, fun h => hyS ⟨T, h, hyT⟩⟩, hyT⟩, ?_⟩
  rintro ⟨T₁, ⟨h1, h2⟩, hy1⟩ ⟨T₂, h3, hy2⟩
  exact h2 ((TorusFamily.pairwiseDisjoint h).elim_set h1 (hsub h3) y hy1 hy2 ▸ h3)

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] in
/-- The complement of no torus has a group that is not commutative, if that of the manifold is not
solvable. -/
theorem exists_not_commute_of_sUnion_empty {x : M}
    (hsol : ¬ Group.IsSolvable (FundamentalGroup M x)) (w : Piece x (⋃₀ (∅ : Set (Set M)))ᶜ) :
    ∃ g k : FundamentalGroup M x, g • w = w ∧ k • w = w ∧ ¬ Commute g k := by
  obtain ⟨g, k, hgk⟩ : ∃ g k : FundamentalGroup M x, ¬ Commute g k := by
    by_contra hno
    push Not at hno
    exact hsol (Group.isSolvable_of_comm hno)
  obtain ⟨y, hy, p, rfl⟩ := w.exists_of
  have hfix (g : FundamentalGroup M x) : g • Piece.of hy p = Piece.of hy p := by
    rw [Piece.smul_of]
    generalize g⁻¹.toPath.trans p = q
    obtain ⟨η, hη⟩ := Path.Homotopic.Quotient.mk_surjective (q.symm.trans p)
    exact Piece.of_eq_of_iff.2 ⟨η, by simp, by simp [hη, ← Path.Homotopic.Quotient.trans_assoc]⟩
  exact ⟨g, k, hfix g, hfix k, hgk⟩

/-- **The tree of tori of a closed three-manifold** that contains an incompressible torus and has a
group that is not solvable. -/
theorem exists_isTorusTree_of_isInnerTorus (hor : Manifold.IsOrientableB (𝓡 3) M)
    (hirr : Manifold3.IsIrreducible M) {F : Set M} (hF : IsInnerTorus F) (x : M)
    (hsol : ¬ Group.IsSolvable (FundamentalGroup M x)) :
    ∃ (V : Type) (_ : MulAction (FundamentalGroup M x) V) (T : SimpleGraph V),
      IsTorusTree (FundamentalGroup M x) T ∧
      (∀ v, IsLatticeVertex (FundamentalGroup M x) T v ∨
        (∃ t : FundamentalGroup M x, IsSeifertVertex T v t) ∨
          IsKleinVertex (FundamentalGroup M x) T v) ∧
      ∀ ⦃v w⦄, T.Adj v w → IsKleinVertex (FundamentalGroup M x) T v →
        ¬ IsKleinVertex (FundamentalGroup M x) T w := by
  obtain ⟨C, -, -, h⟩ := exists_cut_isTorusTree hor hirr hF hsol finite_empty pairwiseDisjoint_empty
    (fun T hT => hT.elim) (exists_not_commute_of_sUnion_empty hsol)
  exact ⟨_, _, C.graph x, h⟩

end UniversalPairing
