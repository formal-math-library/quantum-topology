/-
The edges of the tree of tori of a part, in the tree of tori of a closed manifold.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusCount.Proofs.PartModel
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.SubCutEnds
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.UnionRegions
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.SideMap

/-!
# The edges of a part of a cut manifold

A manifold contains a part, in whose interior and boundary lie tori.  The manifold is cut along
these tori and further ones.  Then every edge of the tree of the part is an edge of the tree of the
manifold, and its ends are told apart by the regions in which they lie.

## Main results

* `UniversalPairing.exists_isSideMap_of_edges`: edges with ends in different regions.
* `UniversalPairing.ofSubset_eq_of_between`: what lies between two pieces of a region.
* `UniversalPairing.exists_isSideMap`: the map of the edges, from the regions.
-/

noncomputable section

open Set Function Topology MulAction
open scoped unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open Path.Homotopic (Quotient)
open Canon (Piece TwoSidedCut quotient_map_trans)
open LowDimensionalTopology.Splitting (Between)

namespace UniversalPairing

section Edges

variable {G Γ V U Q E E' : Type*} [Group G] [Group Γ] [MulAction G V] [MulAction G E]
  [MulAction Γ U] [MulAction Γ Q] {f : G →* Γ} {T : SimpleGraph V} {R : SimpleGraph U} {r : V → Q}
  {κ : U → Q} {v w : E → V} {p q : E → U}

/-- **Edges with ends in different regions.**  Every edge `e` of a graph, from `v e` to `w e`, is an
edge of a second graph, from `p e` to `q e`.  If the ends have different regions, and these are the
regions of `v e` and `w e` in some order, then the regions tell which end belongs to which. -/
theorem exists_isSideMap_of_edges [Nonempty U] (hr : ∀ (x : G) a, r (x • a) = f x • r a)
    (hκ : ∀ (g : Γ) x, κ (g • x) = g • κ x) (hT : ∀ {a b}, T.Adj a b ↔ ∃ e, s(v e, w e) = s(a, b))
    (hv : ∀ (x : G) e, v (x • e) = x • v e) (hw : ∀ (x : G) e, w (x • e) = x • w e)
    (hp : ∀ (x : G) e, p (x • e) = f x • p e) (hq : ∀ (x : G) e, q (x • e) = f x • q e)
    (hR : ∀ e, R.Adj (p e) (q e)) (hinj : ∀ {e e'}, s(v e, w e) = s(v e', w e') → e = e')
    (hinj' : ∀ {e e'}, s(p e, q e) = s(p e', q e') → e = e')
    (hstab : ∀ e, stabilizer Γ (p e) ⊓ stabilizer Γ (q e) =
      (stabilizer G (v e) ⊓ stabilizer G (w e)).map f)
    (hside : ∀ e, s(κ (p e), κ (q e)) = s(r (v e), r (w e))) (hne : ∀ e, κ (p e) ≠ κ (q e))
    (hbet : ∀ {x y z : U}, κ x = κ y → R.dist x z + R.dist z y = R.dist x y → κ z = κ x) :
    ∃ u, IsSideMap f T R u r κ := by
  -- the end of an edge on a side
  let P : E → V → U → Prop := fun e a x => (x = p e ∨ x = q e) ∧ κ x = r a
  have huniq : ∀ {e a x y}, P e a x → P e a y → x = y := by
    rintro e a x y ⟨rfl | rfl, h1⟩ ⟨rfl | rfl, h2⟩
    exacts [rfl, (hne e (h1.trans h2.symm)).elim, (hne e (h2.trans h1.symm)).elim, rfl]
  have hpair : ∀ {e a b}, s(v e, w e) = s(a, b) → s(κ (p e), κ (q e)) = s(r a, r b) :=
    fun h => (hside _).trans (congrArg (Sym2.map r) h)
  have hne' : ∀ {e a b}, s(v e, w e) = s(a, b) → r a ≠ r b := fun {e a b} h hab => by
    have h1 := hpair h
    rw [hab, Sym2.eq_iff] at h1
    exact hne e (h1.elim (fun h => h.1.trans h.2.symm) fun h => h.1.trans h.2.symm)
  have hex : ∀ a b, ∃ x, T.Adj a b → ∃ e, s(v e, w e) = s(a, b) ∧ P e a x := fun a b => by
    by_cases h : T.Adj a b
    · obtain ⟨e, he⟩ := hT.1 h
      rcases Sym2.eq_iff.1 (hpair he) with h1 | h1
      exacts [⟨p e, fun _ => ⟨e, he, .inl rfl, h1.1⟩⟩, ⟨q e, fun _ => ⟨e, he, .inr rfl, h1.2⟩⟩]
    · exact ⟨Classical.arbitrary U, fun h' => (h h').elim⟩
  choose u hu using hex
  -- both ends of an edge
  have key : ∀ {a b}, T.Adj a b → ∃ e, s(v e, w e) = s(a, b) ∧ P e a (u a b) ∧ P e b (u b a) ∧
      s(p e, q e) = s(u a b, u b a) := fun {a b} h => by
    obtain ⟨e, he, h1⟩ := hu a b h
    obtain ⟨e', he', h2⟩ := hu b a h.symm
    obtain rfl : e = e' := hinj (he.trans (Sym2.eq_swap.trans he'.symm))
    refine ⟨e, he, h1, h2, ?_⟩
    have hab := hne' he
    rcases h1 with ⟨h1 | h1, h3⟩ <;> rcases h2 with ⟨h2 | h2, h4⟩
    · exact (hab (h3.symm.trans ((congrArg κ (h1.trans h2.symm)).trans h4))).elim
    · rw [h1, h2]
    · rw [h1, h2, Sym2.eq_swap]
    · exact (hab (h3.symm.trans ((congrArg κ (h1.trans h2.symm)).trans h4))).elim
  refine ⟨u, ?_, ?_, ?_, ?_, hκ, ?_, ?_, hbet⟩
  · intro a b h
    obtain ⟨e, -, -, -, h1⟩ := key h
    exact (SimpleGraph.mem_edgeSet _).1 (h1 ▸ (SimpleGraph.mem_edgeSet _).2 (hR e))
  · intro x a b h
    obtain ⟨e, he, h1, -⟩ := key h
    have hx : s(v (x • e), w (x • e)) = s(x • a, x • b) := by
      rw [hv, hw]
      exact congrArg (Sym2.map (x • ·)) he
    obtain ⟨e', he', h2, -⟩ := key (hT.2 ⟨_, hx⟩)
    obtain rfl : e' = x • e := hinj (he'.trans hx.symm)
    refine huniq h2 ⟨?_, by rw [hκ, h1.2, hr]⟩
    rw [hp, hq]
    exact h1.1.imp (congrArg _) (congrArg _)
  · intro a b h
    obtain ⟨e, he, h1, -, h2⟩ := key h
    have h3 := hstab e
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases Sym2.eq_iff.1 h2 with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;> rw [← h4, ← h5]
    exacts [h3, (inf_comm _ _).trans h3, (inf_comm (stabilizer G (v e)) _) ▸ h3,
      (inf_comm _ _).trans ((inf_comm (stabilizer G (v e)) _) ▸ h3)]
  · intro a b c d hab hcd h1 h2
    obtain ⟨e, he, h3, -, h4⟩ := key hab
    obtain ⟨e', he', h5, -, h6⟩ := key hcd
    obtain rfl : e = e' := hinj' (h4.trans (h1 ▸ h2 ▸ h6.symm))
    refine (Sym2.eq_iff.1 (he.symm.trans he')).elim And.left fun h7 => (hne' he ?_).elim
    rw [← h3.2, h1, h5.2, h7.2]
  · intro a b h
    obtain ⟨e, -, h1, -⟩ := key h
    exact h1.2
  · intro a b h hab
    obtain ⟨e, he, -⟩ := key h
    exact hne' he hab

end Edges

section Regions

variable {M : Type*} [TopologicalSpace M] {D : TwoSidedCut M} {N : Set M} {x₀ : M}
  (hN : N ⊆ D.surface) (hN' : IsClopen (Subtype.val ⁻¹' N : Set D.surface))

/-- The ends of a lifted component of a part of the surface lie in the regions on its sides. -/
theorem ofSubset_side {a : ℝ} (ha : a ≠ 0) (e : Piece x₀ N) :
    Piece.ofSubset (compl_subset_compl.2 hN) (D.side ha (Piece.ofSubset hN e)) =
      (subCut D hN hN').side ha e := by
  obtain ⟨y, hy, p, rfl⟩ := e.exists_of
  rfl

variable [T2Space M] [PathConnectedSpace M] [LocallyPathConnectedSpace M]
  (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N → l.Homotopic (Path.refl a))
include hloc hN'

/-- The two sides of a component of the part lie in different regions. -/
theorem ofSubset_minus_ne_plus (e : Piece x₀ N) :
    Piece.ofSubset (compl_subset_compl.2 hN) (D.minus (Piece.ofSubset hN e)) ≠
      Piece.ofSubset (compl_subset_compl.2 hN) (D.plus (Piece.ofSubset hN e)) := fun h =>
  (subCut D hN hN').minus_ne_plus_self hloc e
    ((ofSubset_side hN hN' _ e).symm.trans (h.trans (ofSubset_side hN hN' _ e)))

/-- **What lies between two pieces of a region** belongs to the region. -/
theorem ofSubset_eq_of_between {x y z : Piece x₀ D.surfaceᶜ}
    (h : Piece.ofSubset (compl_subset_compl.2 hN) x = Piece.ofSubset (compl_subset_compl.2 hN) y)
    (hz : Between (D.graph x₀) x y z) :
    Piece.ofSubset (compl_subset_compl.2 hN) z = Piece.ofSubset (compl_subset_compl.2 hN) x := by
  let κ : Piece x₀ D.surfaceᶜ → Piece x₀ Nᶜ := Piece.ofSubset (compl_subset_compl.2 hN)
  have hκ (g : FundamentalGroup M x₀) a : κ (g • a) = g • κ a := Piece.ofSubset_smul _ g a
  obtain ⟨F, hFD, hF, hFN⟩ : ∃ F : SimpleGraph (Piece x₀ D.surfaceᶜ), F ≤ D.graph x₀ ∧
      (∀ (g : FundamentalGroup M x₀) {a b}, F.Adj a b → F.Adj (g • a) (g • b)) ∧
        cutPart D F = N := by
    refine ⟨⟨fun a b => (D.graph x₀).Adj a b ∧ κ a = κ b, ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩,
      ⟨fun _ h => h.1.ne rfl⟩⟩, fun _ _ h => h.1, fun g a b h => ⟨D.preservesAdj g h.1, ?_⟩, ?_⟩
    · rw [hκ, hκ, h.2]
    · ext t
      constructor
      · rintro ⟨ht, p, hp⟩
        by_contra htN
        exact hp ⟨D.adj_ends hloc _, ofSubset_minus_eq hN ht htN p⟩
      · intro ht
        exact ⟨hN ht, qmk (PathConnectedSpace.somePath x₀ t), fun h1 =>
          ofSubset_minus_ne_plus hN hN' hloc (Piece.of ht _) h1.2⟩
  subst hFN
  rw [← reachable_iff_ofSubset_eq hloc hFD hF] at h ⊢
  obtain ⟨W⟩ := h
  have hzW := hz.mem_support (D.isTree_graph hloc) (W.mapLe hFD)
  rw [SimpleGraph.Walk.support_mapLe_eq_support] at hzW
  classical
  exact (W.takeUntil z hzW).reachable.symm

end Regions

section Lifts

variable {A M : Type*} [TopologicalSpace A] [TopologicalSpace M] {f : C(A, M)} {W : Set A}
  {S : Set M} {a : A} (hf : IsEmbedding f) (hinj : Injective (FundamentalGroup.map f a))
  (hW : MapsTo f W S)
  (hS : ∀ {x y : M} (η : Path x y), (∀ t, η t ∈ S) → x ∈ f '' W → ∀ t, η t ∈ f '' W)

include hf hS

include hinj in
/-- **Lifted components of a part** are known in the larger space. -/
theorem map_piece_injective : Injective (Piece.map f hW : Piece a W → Piece (f a) S) := by
  intro v w h
  obtain ⟨x, hx, p, rfl⟩ := v.exists_of
  obtain ⟨y, hy, q, rfl⟩ := w.exists_of
  rw [Piece.map_of, Piece.map_of, Piece.of_eq_of_iff] at h
  obtain ⟨η, hη, h⟩ := h
  have hηW := hS η hη (mem_image_of_mem f hx)
  obtain ⟨η, rfl⟩ := exists_map_path_eq hf η fun t => image_subset_range _ _ (hηW t)
  refine Piece.of_eq_of_iff.2 ⟨η, fun t => hf.injective.mem_set_image.1 (hηW t), ?_⟩
  exact eq_of_map_eq_map hinj (h.trans (quotient_map_trans f p (qmk η)).symm)

/-- **The stabiliser of a lifted component of a part** comes from the part. -/
theorem stabilizer_map_piece (e : Piece a W) :
    stabilizer (FundamentalGroup M (f a)) (Piece.map f hW e) =
      (stabilizer (FundamentalGroup A a) e).map (FundamentalGroup.map f a) := by
  ext g
  constructor
  · intro hg
    obtain ⟨x, hx, p, rfl⟩ := e.exists_of
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    obtain ⟨η, hη, rfl⟩ := (smul_of_eq_of_iff (hW hx) (hW hx) (γ.map f.continuous)
      (γ.map f.continuous) g).1 hg
    have hηW := hS η hη (mem_image_of_mem f hx)
    obtain ⟨η, rfl⟩ := exists_map_path_eq hf η fun t => image_subset_range _ _ (hηW t)
    refine ⟨_, (smul_of_eq_of_iff hx hx γ γ _).2
      ⟨η, fun t => hf.injective.mem_set_image.1 (hηW t), rfl⟩, ?_⟩
    refine congrArg (FundamentalGroup.fromPath ∘ qmk)
      (?_ : (γ.trans (η.trans γ.symm)).map f.continuous = _)
    rw [Path.map_trans, Path.map_trans, Path.map_symm]
  · rintro ⟨g, hg, rfl⟩
    exact (map_smul_piece f hW g e).symm.trans (congrArg _ hg)

end Lifts

section Part

variable {A M : Type*} [TopologicalSpace A] [T2Space A] [CompactSpace A] [PathConnectedSpace A]
  [LocallyPathConnectedSpace A] [TopologicalSpace M] [T2Space M] [PathConnectedSpace M]
  [LocallyPathConnectedSpace M]
  (hlocA : ∀ x : A, ∃ N ∈ 𝓝 x, ∀ (a : A) (l : Path a a), range l ⊆ N → l.Homotopic (Path.refl a))
  (hlocM : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N → l.Homotopic (Path.refl a))
  {f : C(A, M)} (hf : IsEmbedding f) {a : A} (hinj : Injective (FundamentalGroup.map f a))
  {C : TwoSidedCut A} {B : Set A} (hB : B ⊆ C.surfaceᶜ) (hBc : IsClosed B) {D : TwoSidedCut M}
  (hC' : MapsTo f C.surface D.surface) (hB' : MapsTo f B D.surface)
  (hN : f '' (C.surface ∪ B) ⊆ D.surface)
  (hN' : IsClopen (Subtype.val ⁻¹' (f '' (C.surface ∪ B)) : Set D.surface))
include hf hN'

omit [T2Space A] [PathConnectedSpace A] [LocallyPathConnectedSpace A] [PathConnectedSpace M]
  [LocallyPathConnectedSpace M] in
/-- A path in the surface that starts in a part stays there. -/
theorem mem_image_of_path {K L : Set A} (hK : IsClosed K) (hL : IsClosed L) (hKL : Disjoint K L)
    (h : K ∪ L = C.surface ∪ B) {x y : M} (η : Path x y) (hη : ∀ t, η t ∈ D.surface)
    (hx : x ∈ f '' K) (t : I) : η t ∈ f '' K := by
  have hcov : f '' K ∪ f '' L = f '' (C.surface ∪ B) := by rw [← image_union, h]
  have h1 : (fun t => (⟨η t, hη t⟩ : D.surface)) ⁻¹' (Subtype.val ⁻¹' (f '' (C.surface ∪ B))) =
      univ := (hN'.preimage (by fun_prop)).eq_univ
        ⟨0, (hcov.subset (.inl (η.source.symm ▸ hx)) : η 0 ∈ f '' (C.surface ∪ B))⟩
  exact Piece.forall_mem_left (hK.isCompact.image f.continuous).isClosed
    (hL.isCompact.image f.continuous).isClosed (disjoint_image_of_injective hf.injective hKL) η
    (fun t => hcov ▸ h1.ge (mem_univ t)) hx t

include hlocA hlocM hinj hBc in
/-- **The map of the edges, from the regions.**  A part of a manifold is cut along a surface `C`,
and a closed part `B` of its boundary becomes leaves.  The manifold is cut along these sets and
further ones.  If every vertex of the part has a region, so that the two sides of every edge are the
regions of its ends, then the edges of the part are edges of the manifold. -/
theorem exists_isSideMap {r : Piece a C.surfaceᶜ ⊕ Piece a B → Piece (f a) (f '' (C.surface ∪ B))ᶜ}
    (hr : ∀ (x : FundamentalGroup A a) v, r (x • v) = FundamentalGroup.map f a x • r v)
    (hrC : ∀ e : Piece a C.surface,
      s(Piece.ofSubset (compl_subset_compl.2 hN) (D.minus (Piece.map f hC' e)),
        Piece.ofSubset (compl_subset_compl.2 hN) (D.plus (Piece.map f hC' e))) =
          s(r (.inl (C.minus e)), r (.inl (C.plus e))))
    (hrB : ∀ b : Piece a B,
      s(Piece.ofSubset (compl_subset_compl.2 hN) (D.minus (Piece.map f hB' b)),
        Piece.ofSubset (compl_subset_compl.2 hN) (D.plus (Piece.map f hB' b))) =
          s(r (.inl (leafVertex a hB b)), r (.inr b))) :
    ∃ u, IsSideMap (FundamentalGroup.map f a) (addLeaves (C.graph a) (leafVertex a hB))
      (D.graph (f a)) u r (Piece.ofSubset (compl_subset_compl.2 hN)) := by
  have hCc : IsClosed C.surface := C.isCompact.isClosed
  have hCB : Disjoint C.surface B := disjoint_right.2 hB
  have hsC := fun {x y : M} (η : Path x y) => mem_image_of_path hf hN' hCc hBc hCB rfl η
  have hsB := fun {x y : M} (η : Path x y) =>
    mem_image_of_path hf hN' hBc hCc hCB.symm (union_comm _ _) η
  -- the lifted components in the manifold
  let m : Piece a C.surface ⊕ Piece a B → Piece (f a) D.surface :=
    Sum.elim (Piece.map f hC') (Piece.map f hB')
  have hm (x : FundamentalGroup A a) e : m (x • e) = FundamentalGroup.map f a x • m e := by
    rcases e with e | e
    exacts [map_smul_piece f hC' x e, map_smul_piece f hB' x e]
  have hCm := map_piece_injective hf hinj hC' hsC
  have hBm := map_piece_injective hf hinj hB' hsB
  have hne : ∀ e b, m (.inl e) ≠ m (.inr b) := fun e b h => by
    obtain ⟨x, hx, p, rfl⟩ := e.exists_of
    obtain ⟨y, hy, q, rfl⟩ := b.exists_of
    obtain ⟨η, hη, -⟩ := Piece.of_eq_of_iff.1 h
    have h1 := hsC η hη (mem_image_of_mem f hx) 1
    rw [η.target, hf.injective.mem_set_image] at h1
    exact hB hy h1
  have hm' : Injective m := by
    rintro (e | e) (e' | e') h
    exacts [congrArg _ (hCm h), (hne _ _ h).elim, (hne _ _ h.symm).elim, congrArg _ (hBm h)]
  have hstab : ∀ e, stabilizer (FundamentalGroup M (f a)) (m e) =
      (stabilizer (FundamentalGroup A a) e).map (FundamentalGroup.map f a) := by
    rintro (e | e)
    · refine (stabilizer_map_piece hf hC' hsC e).trans (congrArg _ (Subgroup.ext fun x => ?_))
      exact Sum.inl_injective.eq_iff.symm
    · refine (stabilizer_map_piece hf hB' hsB e).trans (congrArg _ (Subgroup.ext fun x => ?_))
      exact Sum.inr_injective.eq_iff.symm
  have : Nonempty (Piece (f a) D.surfaceᶜ) := (D.isTree_graph hlocM).connected.nonempty
  refine exists_isSideMap_of_edges (E := Piece a C.surface ⊕ Piece a B)
    (v := Sum.elim (fun e => .inl (C.minus e)) fun b => .inl (leafVertex a hB b))
    (w := Sum.elim (fun e => .inl (C.plus e)) .inr) (p := fun e => D.minus (m e))
    (q := fun e => D.plus (m e)) hr (fun g x => Piece.ofSubset_smul _ g x) ?_ ?_ ?_
    (fun x e => (congrArg D.minus (hm x e)).trans (D.minus_smul _ _))
    (fun x e => (congrArg D.plus (hm x e)).trans (D.plus_smul _ _)) (fun e => D.adj_ends hlocM _)
    ?_ ?_ ?_ ?_ ?_ fun h h' => ofSubset_eq_of_between hN hN' hlocM h h'
  · rintro (x | x) (y | y)
    · simp [C.graph_adj_iff hlocA, TwoSidedCut.IsPositive, exists_or, and_comm]
    · simp
    · simp
    · simp
  · rintro x (e | e)
    exacts [congrArg Sum.inl (C.minus_smul x e), congrArg Sum.inl (leafVertex_smul hB x e)]
  · rintro x (e | e)
    exacts [congrArg Sum.inl (C.plus_smul x e), rfl]
  · rintro (e | e) (e' | e') h <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq, and_false, false_and, or_self, or_false] at h
    · exact congrArg _ (h.elim (fun h => C.ends_injective hlocA h.1 h.2)
        fun h => (C.minus_ne_plus hlocA _ _ h).elim)
    · exact congrArg _ h.2
  · intro e e' h
    refine hm' ?_
    rcases Sym2.eq_iff.1 h with h | h
    exacts [D.ends_injective hlocM h.1 h.2, (D.minus_ne_plus hlocM _ _ h).elim]
  · intro e
    rw [stabilizer_minus_inf_plus hlocM, hstab]
    congr 1
    ext x
    rcases e with e | e
    · have h := Subgroup.ext_iff.1 (stabilizer_minus_inf_plus hlocA e) x
      simpa [Subgroup.mem_inf, mem_stabilizer_iff] using h.symm
    · have h : x • e = e → x • leafVertex a hB e = leafVertex a hB e := fun h => by
        rw [← leafVertex_smul, h]
      simpa [Subgroup.mem_inf, mem_stabilizer_iff] using h
  · rintro (e | e)
    exacts [hrC e, hrB e]
  · have hWN : MapsTo f (C.surface ∪ B) (f '' (C.surface ∪ B)) := mapsTo_image _ _
    rintro (e | e)
    · have h := ofSubset_minus_ne_plus hN hN' hlocM
        (Piece.map f (hWN.mono_left subset_union_left) e)
      obtain ⟨x, hx, p, rfl⟩ := e.exists_of
      exact h
    · have h := ofSubset_minus_ne_plus hN hN' hlocM
        (Piece.map f (hWN.mono_left subset_union_right) e)
      obtain ⟨x, hx, p, rfl⟩ := e.exists_of
      exact h

end Part

end UniversalPairing
