/-
Holed tori round curves of a surface with boundary.
-/
import Canon.Lemmas.FurtherNotions.CutComplex.Families
import Canon.Lemmas.FurtherNotions.CutComplex.TorusNeighbourhood
import Canon.Surface.PieceChart

/-!
# Holed tori round curves of a surface with boundary

Off its boundary a compact surface is an open part of a closed one.  So two curves in its interior
that cross once lie in a torus with one hole, and three in a row in a torus with two holes.

## Main results

* `Supplements.CutComplex.exists_isOpenEmbedding_standard`
* `Supplements.CutComplex.exists_oneHoledTorus_interior`
* `Supplements.CutComplex.exists_twoHoledTorus_interior`
* `Supplements.CutComplex.exists_enclosing`: the torus is cut off by a further cut.
-/

open Set Topology Surface Metric
open scoped Manifold ContDiff

noncomputable section

namespace Supplements.CutComplex

open FurtherNotions.CutComplex (isClosed_sUnion isCutSystem_insert notMem_of_crossOnce
  notMem_of_disjoint)

/-- Off a closed set that contains the boundary, a compact surface is an open part of a closed
surface. -/
theorem exists_isOpenEmbedding_standard {S : Type*} [TopologicalSpace S] {g n : ℕ}
    (hS : IsOfType S g n 0) {K : Set S} (hK : IsClosed K) (hb : ∀ x, ¬ IsPlanarAt x → x ∈ K) :
    ∃ j : ↥Kᶜ → standard g, IsOpenEmbedding j := by
  obtain ⟨D, P, hD, -, -, hP, ⟨e⟩⟩ := hS
  obtain rfl := Finset.card_eq_zero.1 hP
  have hM : ∀ y : standard g, IsPlanarAt y := StandardModel.exists_chart g
  obtain ⟨V, hV, hVe⟩ := isOpen_induced_iff.1 (e.isOpenMap _ hK.isOpen_compl)
  refine ⟨fun x => (e x : standard g),
    (IsEmbedding.subtypeVal.comp e.isEmbedding).comp IsEmbedding.subtypeVal, ?_⟩
  have h : range (fun x : ↥Kᶜ => (e x : standard g)) = V ∩ (⋃ i, D i '' closedBall 0 1)ᶜ := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨hVe.ge (mem_image_of_mem e x.2), fun h => ?_⟩
      have hx : IsPlanarAt (x : S) := not_imp_comm.1 (hb x) x.2
      exact (isPlanarAt_compl_discs_iff D _ hM (fun i => (hD i).continuous)
        (Finset.finite_toSet _) (e x)).1 ((isPlanarAt_homeomorph_iff e).2 hx) (Or.inl h)
    · rintro ⟨hy, hyD⟩
      have h1 : y ∈ ((⋃ i, D i '' ball 0 1) ∪ ((∅ : Finset (standard g)) : Set (standard g)))ᶜ := by
        rw [Finset.coe_empty, union_empty]
        exact fun h => hyD (iUnion_mono (fun i => image_mono ball_subset_closedBall) h)
      obtain ⟨x, hx, hxy⟩ := (Set.ext_iff.1 hVe ⟨y, h1⟩).1 hy
      exact ⟨⟨x, hx⟩, congrArg Subtype.val hxy⟩
  rw [h]
  exact hV.inter (isClosed_iUnion_of_finite fun i =>
    ((isCompact_closedBall 0 1).image (hD i).continuous).isClosed).isOpen_compl

/-- A curve in a part of a surface. -/
theorem isSimpleClosedCurve_preimage {V S : Type*} [TopologicalSpace V] [TopologicalSpace S]
    {i : V → S} {c : Set S} (hi : IsEmbedding i) (hc : IsSimpleClosedCurve c) (h : c ⊆ range i) :
    IsSimpleClosedCurve (i ⁻¹' c) := by
  obtain ⟨γ, hγ, rfl⟩ := hc
  have hr : ∀ z, γ z ∈ range i := fun z => h (mem_range_self z)
  refine ⟨fun z => hi.toHomeomorph.symm ⟨γ z, hr z⟩,
    hi.toHomeomorph.symm.isEmbedding.comp (hγ.codRestrict _ hr), ?_⟩
  have hs : ∀ z, i (hi.toHomeomorph.symm ⟨γ z, hr z⟩) = γ z := fun z =>
    congrArg Subtype.val (hi.toHomeomorph.apply_symm_apply ⟨γ z, hr z⟩)
  exact Subset.antisymm (range_subset_iff.2 fun z => ⟨z, (hs z).symm⟩)
    fun x ⟨z, hz⟩ => ⟨z, hi.injective ((hs z).trans hz)⟩

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] {K : Set S} {j : ↥Kᶜ → T}

/-- The curves off `K` are curves of the other surface. -/
theorem isSimpleClosedCurve_transfer (hj : IsEmbedding j) {x : Set S} (hx : IsSimpleClosedCurve x)
    (h : Disjoint x K) : IsSimpleClosedCurve (j '' (Subtype.val ⁻¹' x)) :=
  (isSimpleClosedCurve_preimage IsEmbedding.subtypeVal hx (by
    rwa [Subtype.range_val, subset_compl_iff_disjoint_right])).image hj

/-- Curves off `K` that cross once do so in the other surface. -/
theorem crossOnce_transfer (hK : IsClosed K) (hj : IsOpenEmbedding j) {x y : Set S}
    (hxy : CrossOnce x y) (h : Disjoint x K) :
    CrossOnce (j '' (Subtype.val ⁻¹' x)) (j '' (Subtype.val ⁻¹' y)) :=
  ((crossOnce_preimage_iff hK.isOpen_compl.isOpenEmbedding_subtypeVal (by
    rw [Subtype.range_val, subset_compl_iff_disjoint_right]
    exact h.mono_left inter_subset_left)).2 hxy).image hj

/-- A piece of the other surface with closure in the common part is a piece of the first one. -/
theorem exists_transfer [T2Space S] [CompactSpace T] (hK : IsClosed K) (hj : IsOpenEmbedding j)
    {U : Set T} (hU : IsOpen U) (hUj : Disjoint (closure U) (range j)ᶜ) {k : ℕ}
    (hT : IsOfType U 1 0 k) : ∃ U' : Set S, IsOpen U' ∧ IsConnected U' ∧ Disjoint (closure U') K ∧
      frontier U' = Subtype.val '' (j ⁻¹' frontier U) ∧ IsOfType U' 1 0 k ∧
      (∀ x, Disjoint x K → j '' (Subtype.val ⁻¹' x) ⊆ U → x ⊆ U') ∧
      ∀ w ⊆ frontier U, IsSimpleClosedCurve w → IsSimpleClosedCurve (Subtype.val '' (j ⁻¹' w)) := by
  have hi : IsOpenEmbedding (Subtype.val : ↥Kᶜ → S) := hK.isOpen_compl.isOpenEmbedding_subtypeVal
  have hUj' : closure U ⊆ range j := disjoint_compl_right_iff_subset.1 hUj
  have hcl : closure (Subtype.val '' (j ⁻¹' U)) = Subtype.val '' (j ⁻¹' closure U) := by
    refine Subset.antisymm (closure_minimal (image_mono (preimage_mono subset_closure)) ?_) ?_
    · exact (((hj.isEmbedding.isInducing.isCompact_preimage_iff hUj').2
        isClosed_closure.isCompact).image hi.continuous).isClosed
    · rw [hj.isOpenMap.preimage_closure_eq_closure_preimage hj.continuous]
      exact image_closure_subset_closure_image hi.continuous
  have hUo := hi.isOpenMap _ (hU.preimage hj.continuous)
  obtain ⟨e⟩ := FurtherNotions.CutComplex.nonempty_homeomorph_of_range_eq (X := ↥(j ⁻¹' U)) (Y := U)
    (hj.isEmbedding.comp IsEmbedding.subtypeVal) IsEmbedding.subtypeVal (by
      rw [range_comp, Subtype.range_val, Subtype.range_val,
        image_preimage_eq_of_subset (subset_closure.trans hUj')])
  obtain ⟨f⟩ := FurtherNotions.CutComplex.nonempty_homeomorph_of_range_eq (X := ↥(j ⁻¹' U))
    (Y := ↥(Subtype.val '' (j ⁻¹' U))) (hi.isEmbedding.comp IsEmbedding.subtypeVal)
    IsEmbedding.subtypeVal (by rw [range_comp, Subtype.range_val, Subtype.range_val])
  have hT' := hT.of_homeomorph (e.symm.trans f)
  refine ⟨_, hUo, isConnected_iff_connectedSpace.2 hT'.connectedSpace, ?_, ?_, hT', ?_, ?_⟩
  · rw [hcl]
    exact subset_compl_iff_disjoint_right.1 (Subtype.coe_image_subset _ _)
  · rw [hUo.frontier_eq, hcl, ← image_sdiff hi.injective, ← preimage_sdiff, hU.frontier_eq]
  · exact fun x hx h y hy => ⟨⟨y, disjoint_left.1 hx hy⟩, h ⟨_, hy, rfl⟩, rfl⟩
  · exact fun w hwU hw => (isSimpleClosedCurve_preimage hj.isEmbedding hw
      ((hwU.trans frontier_subset_closure).trans hUj')).image hi.isEmbedding

variable {g n : ℕ} {c d e : Set S}

/-- **A torus round two curves.** Two curves of a compact surface that cross once lie in a torus
with one hole, away from a given closed set, which contains the boundary. -/
theorem exists_oneHoledTorus_interior (hS : IsOfType S g n 0) (hc : IsSimpleClosedCurve c)
    (he : IsSimpleClosedCurve e) (hec : CrossOnce e c) (hK : IsClosed K)
    (hb : ∀ x, ¬ IsPlanarAt x → x ∈ K) (hcK : Disjoint c K) (heK : Disjoint e K) :
    ∃ U w, IsSimpleClosedCurve w ∧ IsOpen U ∧ IsConnected U ∧ c ⊆ U ∧ e ⊆ U ∧ frontier U = w ∧
      Disjoint (closure U) K ∧ IsOfType ↥U 1 0 1 := by
  have := hS.t2Space
  have hT := isOfType_of_homeomorph_standard (.refl (standard g))
  have := hT.compactSpace
  obtain ⟨j, hj⟩ := exists_isOpenEmbedding_standard hS hK hb
  have hd : ∀ x : Set S, Disjoint (j '' (Subtype.val ⁻¹' x)) (range j)ᶜ := fun x =>
    disjoint_compl_right.mono_left (image_subset_range _ _)
  obtain ⟨U, w, hw, hU, -, hcU, heU, rfl, hUK, hUt⟩ :=
    FurtherNotions.CutComplex.exists_oneHoledTorus hT
      (isSimpleClosedCurve_transfer hj.isEmbedding hc hcK)
      (isSimpleClosedCurve_transfer hj.isEmbedding he heK) (crossOnce_transfer hK hj hec heK)
      hj.isOpen_range.isClosed_compl (hd c) (hd e)
  obtain ⟨U', hU', hUc', hUK', hUf', hUt', hsub, hcurve⟩ := exists_transfer hK hj hU hUK hUt
  exact ⟨U', _, hcurve _ Subset.rfl hw, hU', hUc', hsub c hcK hcU, hsub e heK heU, hUf', hUK', hUt'⟩

/-- **A torus round three curves.** Two disjoint curves of a compact surface and a curve that
crosses both once lie in a torus with two holes, away from a given closed set, which contains the
boundary. -/
theorem exists_twoHoledTorus_interior (hS : IsOfType S g n 0) (hc : IsSimpleClosedCurve c)
    (hd : IsSimpleClosedCurve d) (he : IsSimpleClosedCurve e) (hcd : Disjoint c d)
    (hec : CrossOnce e c) (hed : CrossOnce e d) (hK : IsClosed K)
    (hb : ∀ x, ¬ IsPlanarAt x → x ∈ K) (hcK : Disjoint c K) (hdK : Disjoint d K)
    (heK : Disjoint e K) : ∃ U w w', IsSimpleClosedCurve w ∧ IsSimpleClosedCurve w' ∧
      Disjoint w w' ∧ IsOpen U ∧ IsConnected U ∧ c ⊆ U ∧ d ⊆ U ∧ e ⊆ U ∧ frontier U = w ∪ w' ∧
        Disjoint (closure U) K ∧ IsOfType ↥U 1 0 2 := by
  have := hS.t2Space
  have hT := isOfType_of_homeomorph_standard (.refl (standard g))
  have := hT.compactSpace
  obtain ⟨j, hj⟩ := exists_isOpenEmbedding_standard hS hK hb
  have hr : ∀ x : Set S, Disjoint (j '' (Subtype.val ⁻¹' x)) (range j)ᶜ := fun x =>
    disjoint_compl_right.mono_left (image_subset_range _ _)
  obtain ⟨U, w, w', hw, hw', hww, hU, -, hcU, hdU, heU, hUw, hUK, hUt⟩ :=
    FurtherNotions.CutComplex.exists_twoHoledTorus hT
      (isSimpleClosedCurve_transfer hj.isEmbedding hc hcK)
      (isSimpleClosedCurve_transfer hj.isEmbedding hd hdK)
      (isSimpleClosedCurve_transfer hj.isEmbedding he heK)
      ((disjoint_image_iff hj.injective).2 (hcd.preimage _)) (crossOnce_transfer hK hj hec heK)
      (crossOnce_transfer hK hj hed heK) hj.isOpen_range.isClosed_compl (hr c) (hr d) (hr e)
  obtain ⟨U', hU', hUc', hUK', hUf', hUt', hsub, hcurve⟩ := exists_transfer hK hj hU hUK hUt
  exact ⟨U', _, _, hcurve w (hUw ▸ subset_union_left) hw, hcurve w' (hUw ▸ subset_union_right) hw',
    (disjoint_image_iff Subtype.val_injective).2 (hww.preimage j), hU', hUc', hsub c hcK hcU,
    hsub d hdK hdU, hsub e heK heU, by rw [hUf', hUw, preimage_union, image_union], hUK', hUt'⟩

section Cuts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H S] {D : Set (Set S)} {f U : Set S}

/-- A connected open set that is bounded by some curves of a family and misses the others is a
piece of the surface cut along the family. -/
theorem isCutComponent_of_closure (hU : IsOpen U) (hc : IsConnected U) (hcl : closure U ⊆ U ∪ ⋃₀ D)
    (hd : Disjoint U (I.boundary S ∪ ⋃₀ D)) : IsCutComponent I D U := by
  obtain ⟨x, hx⟩ := hc.nonempty
  refine ⟨x, disjoint_left.1 hd hx, Subset.antisymm ?_ ?_⟩
  · exact hc.isPreconnected.subset_connectedComponentIn hx (subset_compl_iff_disjoint_right.2 hd)
  · refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hU
      isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) ?_
      ⟨x, mem_connectedComponentIn (disjoint_left.1 hd hx), hx⟩
    refine (connectedComponentIn_subset _ _).trans fun y hy => ?_
    by_cases h : y ∈ closure U
    · exact Or.inl ((hcl h).resolve_right fun h' => hy (Or.inr h'))
    · exact Or.inr h

/-- The same for a set that is bounded by one curve of the family. -/
theorem isCutComponent_of_mem (hU : IsOpen U) (hc : IsConnected U) (hcl : closure U = U ∪ f)
    (hf : f ∈ D) (hb : Disjoint U (I.boundary S)) (hd : ∀ x ∈ D, Disjoint U x) :
    IsCutComponent I D U :=
  isCutComponent_of_closure hU hc (hcl.trans_subset
    (union_subset_union_right U (subset_sUnion_of_mem hf)))
      (hb.union_right (disjoint_sUnion_right.2 hd))

variable [IsManifold I ∞ S] {X : ESurface I S}

/-- A torus with one hole round two cuts that cross once, off a closed set. -/
theorem exists_torus {C C' : Set (Set S)} (hS : IsOfType S g n 0) (hcd : CrossOnce c d)
    (hC : X.IsCutSystem C) (hC' : X.IsCutSystem C') (hc : c ∈ C) (hd : d ∈ C') (hK : IsClosed K)
    (h : Disjoint (c ∪ d) K) : ∃ U f : Set S, IsSimpleClosedCurve f ∧ IsOpen U ∧ IsOfType U 1 0 1 ∧
      c ∪ d ⊆ U ∧ closure U = U ∪ f ∧ Disjoint f U ∧ Disjoint (closure U) (I.boundary S) ∧
        Disjoint (closure U) K := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ X.finrank_eq_two
  have hcK : Disjoint (c ∪ d) (I.boundary S ∪ K) :=
    ((hC.disjoint_boundary c hc).union_left (hC'.disjoint_boundary d hd)).union_right h
  obtain ⟨U, f, hf, hU, -, hcU, hdU, hfr, hUK, hT⟩ := exists_oneHoledTorus_interior hS
    (hC.isSimpleClosedCurve c hc) (hC'.isSimpleClosedCurve d hd) hcd.symm
    ((ModelWithCorners.isClosed_boundary (I := I) (M := S) (n := ∞) (by simp)).union hK)
    (fun x hx => Or.inl ((boundary_eq_setOf_not_isPlanarAt I X.finrank_eq_two).ge hx))
    (hcK.mono_left subset_union_left) (hcK.mono_left subset_union_right)
  exact ⟨U, f, hf, hU, hT, union_subset hcU hdU, hfr ▸ closure_eq_self_union_frontier U,
    hfr ▸ hU.frontier_eq ▸ disjoint_sdiff_left, disjoint_union_right.1 hUK⟩

/-- **Enclosing cuts.**  If `c` may be exchanged for `d` beside the cuts of `D`, then a further cut
`f` cuts off a torus with one hole round both. -/
theorem exists_enclosing (hS : IsOfType S g n 0) (hcd : CrossOnce c d)
    (hc : X.IsCutSystem (insert c D)) (hd : X.IsCutSystem (insert d D)) :
    ∃ U f : Set S, IsCutComponent I (insert f D) U ∧ IsOfType U 1 0 1 ∧ c ∪ d ⊆ U ∧
      f ⊆ closure U ∧ ∀ x ∈ ({c, d} : Set (Set S)),
        f ∉ insert x D ∧ X.IsCutSystem (insert f (insert x D)) := by
  have hD : ∀ x ∈ D, Disjoint (c ∪ d) x := fun x hx =>
    (hc.pairwise_disjoint (mem_insert c D) (mem_insert_of_mem c hx) fun h =>
      notMem_of_crossOnce hd hcd (h ▸ hx)).union_left
        (hd.pairwise_disjoint (mem_insert d D) (mem_insert_of_mem d hx) fun h =>
          notMem_of_crossOnce hc hcd.symm (h ▸ hx))
  obtain ⟨U, f, hf, hU, hT, hcU, hcl, hfU, hUb, hUD⟩ := exists_torus hS hcd hc hd (mem_insert c D)
    (mem_insert d D) (isClosed_sUnion hc (subset_insert c D)) (disjoint_sUnion_right.2 hD)
  have hfc : f ⊆ closure U := hcl ▸ subset_union_right
  refine ⟨U, f, isCutComponent_of_mem hU (isConnected_iff_connectedSpace.2 hT.connectedSpace) hcl
    (mem_insert f D) (hUb.mono_left subset_closure) (forall_mem_insert.2 ⟨hfU.symm, fun x hx =>
      hUD.mono subset_closure (subset_sUnion_of_mem hx)⟩), hT, hcU, hfc, fun x hx => ?_⟩
  have hfx : ∀ y ∈ insert x D, Disjoint f y := forall_mem_insert.2
    ⟨hfU.mono_right ((subset_sUnion_of_mem hx).trans (by rwa [sUnion_pair])), fun y hy =>
      hUD.mono hfc (subset_sUnion_of_mem hy)⟩
  exact ⟨notMem_of_disjoint hf hfx, isCutSystem_insert (by
    rcases hx with rfl | rfl
    exacts [hc, hd]) hf (hUb.mono_left hfc) hfx⟩

end Cuts

end Supplements.CutComplex
