/-
The cover surface is a cyclic covering of the surgered manifold.
-/
import Canon.Lemmas.Covering.CoveringFactor
import Canon.Lemmas.Covering.DenseExtension
import Canon.Lemmas.Links3.Covering.DeckGroup
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.TracePair.Proofs.CoverMap
import Canon.Published3.Covering.CyclicCovering

/-!
# The cover surface

The proofs of the surgery theorem of Casson and Gordon glue a solid torus to the `p`-fold cyclic
cover of the exterior of a belt.  For a connected exterior the result is a `p`-fold cyclic covering
of its orbit space, and of every surgery of slope `p / q` on the belt.  Among the `p`-fold cyclic
coverings of the surgery it is the one that over the exterior is given by the `p`-th roots of the
map of the belt to the circle.

## Main results

* `Published3.Links.CoverSurface.isCyclicCovering_mk`
* `Published3.Links.CoverSurface.isCyclicCovering_coverMap`
* `Published3.Links.CoverSurface.nonempty_coveringIso_coverMap_iff`
-/

open Set Topology Metric
open scoped Manifold ContDiff

open FurtherProofs.RationalSurgery.Knot.CassonGordon

namespace Published3.Links.CoverSurface

/-- A continuous map over the base between connected coverings with equally many sheets, finite in
number, is an isomorphism. -/
theorem nonempty_coveringIso_of_continuous {E E' X : Type*} [TopologicalSpace E]
    [TopologicalSpace E'] [TopologicalSpace X] [PathConnectedSpace E] [PathConnectedSpace E']
    [LocallyConnectedSpace E'] {π : E → X} {π' : E' → X} (hπ : IsCoveringMap π)
    (hπ' : IsCoveringMap π') (hfin : ∀ x, (π ⁻¹' {x}).Finite)
    (hcard : ∀ x, Nat.card (π ⁻¹' {x}) = Nat.card (π' ⁻¹' {x})) {F : E → E'} (hF : Continuous F)
    (h : π' ∘ F = π) : Nonempty (CoveringIso π π') := by
  have hc := hπ.of_comp_eq hπ' hF h
  have hs := hc.surjective_of_pathConnectedSpace
  refine ⟨⟨hc.isLocalHomeomorph.toHomeomorphOfBijective ⟨fun a b hab => ?_, hs⟩, congrFun h⟩⟩
  have := (hfin (π a)).to_subtype
  have hb : π b = π a := by rw [← h, Function.comp_apply, ← hab, Function.comp_apply]
  let G (e : π ⁻¹' {π a}) : π' ⁻¹' {π a} := ⟨F e, (congrFun h e).trans e.2⟩
  have hG : Function.Surjective G := fun e => by
    obtain ⟨d, hd⟩ := hs e
    exact ⟨⟨d, (congrFun h d).symm.trans ((congrArg π' hd).trans e.2)⟩, Subtype.ext hd⟩
  exact congrArg Subtype.val ((hG.bijective_of_nat_card_le (hcard _).le).injective
    (a₁ := ⟨a, rfl⟩) (a₂ := ⟨b, hb⟩) (Subtype.ext hab))

variable {N : Type} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {β : Belt N} {p : ℕ} {q : ℤ}

section Exterior

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  (D : β.Coordinates p q M)

/-- A point of the solid torus lies in the exterior exactly when it is off the core. -/
theorem solid_mem_range_outer_iff (x : ℂ × Circle) : D.solid x ∈ range D.outer ↔ x.1 ≠ 0 := by
  refine ⟨fun h h0 => D.core_notMem x.2 ?_, fun h => (D.cover.ge (mem_univ _)).resolve_right ?_⟩
  · rwa [← h0]
  · rintro ⟨u, hu⟩
    exact h (congrArg Prod.fst (D.isOpenEmbedding_solid.injective hu)).symm

/-- The exterior is connected near every point of the surgery. -/
theorem exists_nhds_isPreconnected_inter {m : M} {V : Set M} (hV : V ∈ 𝓝 m) :
    ∃ V' ∈ 𝓝 m, V' ⊆ V ∧ IsPreconnected (V' ∩ range D.outer) := by
  by_cases hm : m ∈ range D.outer
  · have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
    obtain ⟨W, hW, hWc, hWV⟩ := locallyConnectedSpace_iff_connected_subsets.1 this m _
      (Filter.inter_mem hV (D.isOpenEmbedding_outer.isOpen_range.mem_nhds hm))
    exact ⟨W, hW, hWV.trans inter_subset_left,
      by rwa [inter_eq_left.2 (hWV.trans inter_subset_right)]⟩
  · obtain ⟨u, rfl⟩ := (D.cover.ge (mem_univ m)).resolve_left hm
    have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
    have h1 := D.isOpenEmbedding_solid.continuous.continuousAt.preimage_mem_nhds hV
    rw [nhds_prod_eq, Filter.mem_prod_iff] at h1
    obtain ⟨B, hB, A, hA, hBA⟩ := h1
    obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.1 hB
    obtain ⟨A', hA', hAc, hAA⟩ := locallyConnectedSpace_iff_connected_subsets.1 this u _ hA
    refine ⟨D.solid '' (ball 0 r ×ˢ A'), D.isOpenEmbedding_solid.image_mem_nhds.2
      (prod_mem_nhds (ball_mem_nhds 0 hr) hA'),
      image_subset_iff.2 ((prod_mono hrB hAA).trans hBA), ?_⟩
    have h2 : (fun x : (ℝ × Circle) × Circle => D.solid (x.1.1 * x.1.2, x.2)) ''
        ((Ioo 0 r ×ˢ univ) ×ˢ A') = D.solid '' (ball 0 r ×ˢ A') ∩ range D.outer := by
      ext y
      constructor
      · rintro ⟨⟨⟨t, z⟩, a⟩, ⟨⟨ht, -⟩, ha⟩, rfl⟩
        refine ⟨mem_image_of_mem _ ⟨?_, ha⟩, (solid_mem_range_outer_iff D _).2 ?_⟩
        · rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
            Real.norm_of_nonneg ht.1.le]
          exact ht.2
        · simpa using ht.1.ne'
      · rintro ⟨⟨⟨w, a⟩, ⟨hw, ha⟩, rfl⟩, hy⟩
        have hw0 := (solid_mem_range_outer_iff D _).1 hy
        refine ⟨((‖w‖, Complex.circleArg w), a), ⟨⟨⟨norm_pos_iff.2 hw0, by simpa using hw⟩,
          trivial⟩, ha⟩, ?_⟩
        simp [Complex.norm_mul_circleArg]
    rw [← h2]
    exact ((isPreconnected_Ioo.prod isPreconnected_univ).prod hAc).image _
      (D.isOpenEmbedding_solid.continuous.comp (by fun_prop)).continuousOn

/-- The exterior is dense in the surgery. -/
theorem dense_range_outer : Dense (range D.outer) := fun m => by
  obtain h | ⟨u, rfl⟩ := D.cover.ge (mem_univ m)
  · exact subset_closure h
  · have h1 : ((0 : ℂ), u) ∈ closure {x : ℂ × Circle | x.1 ≠ 0} :=
      (dense_compl_singleton (0 : ℂ)).preimage isOpenMap_fst _
    have h2 : D.solid '' {x | x.1 ≠ 0} ⊆ range D.outer :=
      image_subset_iff.2 fun x hx => (solid_mem_range_outer_iff D x).2 hx
    exact closure_mono h2 (image_closure_subset_closure_image D.isOpenEmbedding_solid.continuous
      (mem_image_of_mem _ h1))

end Exterior

variable [IsManifold (𝓡 3) ∞ N] [PreconnectedSpace ↥β.exterior] [NeZero p]

private theorem isCyclicCovering {M : Type} [TopologicalSpace M] {f : β.Surface p q → M}
    (hf : IsQuotientCoveringMap f (Multiplicative (ZMod p))) : IsCyclicCovering f p := by
  have := β.preconnectedSpace_surface p q
  have : Nonempty (β.Surface p q) := ⟨(β.turning p q).inl (Classical.arbitrary _)⟩
  have h : ConnectedSpace (β.Surface p q) := ⟨this⟩
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) (β.Surface p q)
  have e := deckMulEquiv hf
  exact ⟨isNormalCovering_of_isQuotientCoveringMap hf, hf.surjective,
    pathConnectedSpace_iff_connectedSpace.2 h, isCyclic_of_surjective e e.surjective,
    (Nat.card_congr e.symm.toEquiv).trans (by simp)⟩

/-- For `q` prime to `p` the cover surface is a `p`-fold cyclic covering of its orbit space under
the roots of unity. -/
theorem isCyclicCovering_mk [CompactSpace N] (hq : IsUnit (q : ZMod p)) : IsCyclicCovering
    (Quotient.mk (MulAction.orbitRel (Multiplicative (ZMod p)) (β.Surface p q))) p := by
  have : IsCancelSMul (Multiplicative (ZMod p)) (β.Surface p q) :=
    isCancelSMul_iff_eq_one_of_smul_eq.2 fun _ _ h => β.eq_one_of_smul_eq_surface p q hq h
  have : ProperlyDiscontinuousSMul (Multiplicative (ZMod p)) (β.Surface p q) :=
    ⟨fun _ _ => Set.toFinite _⟩
  exact isCyclicCovering isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [CompactSpace N] (D : β.Coordinates p q M)

/-- **The cover surface**, with its map to the surgery of slope `p / q` on the belt, is a `p`-fold
cyclic covering. -/
theorem isCyclicCovering_coverMap : IsCyclicCovering D.coverMap p :=
  isCyclicCovering D.isQuotientCoveringMap_coverMap

/-- **Which covering the cover surface is.**  A `p`-fold cyclic covering of the surgery is
isomorphic to the cover surface exactly when the map of the belt to the circle has a `p`-th root on
the part of the covering over the exterior. -/
theorem nonempty_coveringIso_coverMap_iff {X : Type*} [TopologicalSpace X] {f : X → M}
    (hf : IsCyclicCovering f p) : Nonempty (CoveringIso f D.coverMap) ↔
      ∃ r : C(↥(f ⁻¹' range D.outer), Circle),
        ∀ (x : ↥(f ⁻¹' range D.outer)) y, D.outer y = f x → r x ^ p = β.angle y := by
  constructor
  · rintro ⟨e⟩
    have he (x : X) : D.coverMap (e.toHomeomorph x) = f x := e.proj_apply' x
    have h1 (x : ↥(f ⁻¹' range D.outer)) : ∃ y, (β.turning p q).inr y = e.toHomeomorph x := by
      obtain ⟨y | y, hy⟩ := (β.turning p q).surjective_proj (e.toHomeomorph x)
      · change (β.turning p q).inl y = _ at hy
        have h := he x
        rw [← hy, D.coverMap_inl] at h
        rw [← hy]
        exact D.exists_inl_eq_inr (h ▸ x.2)
      · exact ⟨y, hy⟩
    choose y hy using h1
    have hyc : Continuous y := by
      rw [(β.turning p q).isOpenEmbedding_inr.isInducing.continuous_iff]
      exact (e.toHomeomorph.continuous.comp continuous_subtype_val).congr fun x => (hy x).symm
    refine ⟨⟨fun x => (y x).1.root, RootSpace.continuous_root.comp
      (continuous_subtype_val.comp hyc)⟩, fun x z hz => ?_⟩
    have h := he x
    rw [← hy, D.coverMap_inr, ← hz] at h
    rw [← congrArg Subtype.val (D.isOpenEmbedding_outer.injective h)]
    exact (y x).1.root_pow
  · rintro ⟨r, hr⟩
    have hC := isCyclicCovering_coverMap D
    have hfc := hf.isCoveringMap
    -- the root gives a lift to the cover surface over the exterior
    set E := D.isOpenEmbedding_outer.toIsEmbedding.toHomeomorph
    let y (x : ↥(f ⁻¹' range D.outer)) : ↥β.exterior := E.symm ⟨f x, x.2⟩
    have hy (x) : D.outer (y x) = f x := congrArg Subtype.val (E.apply_symm_apply ⟨f x, x.2⟩)
    have hyc : Continuous y :=
      E.symm.continuous.comp ((hfc.continuous.comp continuous_subtype_val).subtype_mk _)
    let s (x : ↥(f ⁻¹' range D.outer)) : β.Surface p q :=
      (β.turning p q).inr ⟨RootSpace.mk (y x) (r x) (hr x _ (hy x)), (y x).2⟩
    have hs : Continuous s := (β.turning p q).continuous_inr.comp ((RootSpace.continuous_mk
      (continuous_subtype_val.comp hyc) r.continuous fun x => hr x _ (hy x)).subtype_mk _)
    have hsf (x) : D.coverMap (s x) = f x := (D.coverMap_inr _).trans (hy x)
    classical
    have := hC.pathConnectedSpace
    let g (x : X) : β.Surface p q := if h : _ then s ⟨x, h⟩ else Classical.arbitrary _
    have hg : (f ⁻¹' range D.outer).domRestrict g = s := funext fun x => dif_pos x.2
    -- the lift extends over the core
    have hconn (x : X) (V : Set X) (hV : V ∈ 𝓝 x) :
        ∃ V' ∈ 𝓝 x, V' ⊆ V ∧ IsPreconnected (V' ∩ f ⁻¹' range D.outer) := by
      obtain ⟨e, hxe, he⟩ := hfc.isLocalHomeomorph x
      have h0 : e '' (V ∩ e.source) ∈ 𝓝 (f x) := by
        rw [he]
        exact e.image_mem_nhds hxe (Filter.inter_mem hV (e.open_source.mem_nhds hxe))
      obtain ⟨W, hW, hWV, hWc⟩ := exists_nhds_isPreconnected_inter D h0
      have h1 : e.symm '' W ∩ f ⁻¹' range D.outer = e.symm '' (W ∩ range D.outer) := by
        rw [← image_inter_preimage]
        refine congrArg (e.symm '' ·) (Set.ext fun w => and_congr_right fun hw => ?_)
        obtain ⟨z, hz, rfl⟩ := hWV hw
        rw [mem_preimage, mem_preimage, e.left_inv hz.2, he]
      refine ⟨e.symm '' W, ?_, ?_, h1 ▸ hWc.image _ (e.continuousOn_symm.mono ?_)⟩
      · have h2 := e.symm.image_mem_nhds (e.map_source hxe) (he ▸ hW)
        rwa [e.left_inv hxe] at h2
      · rintro _ ⟨w, hw, rfl⟩
        obtain ⟨z, hz, rfl⟩ := hWV hw
        rw [e.left_inv hz.2]
        exact hz.1
      · rintro w ⟨hw, -⟩
        obtain ⟨z, hz, rfl⟩ := hWV hw
        exact e.map_source hz.2
    obtain ⟨F, -, hF⟩ := hC.isCoveringMap.exists_lift_of_dense hfc.continuous
      ((dense_range_outer D).preimage hfc.isLocalHomeomorph.isOpenMap) hconn
      (continuousOn_iff_continuous_domRestrict.2 (hg ▸ hs))
      (fun x hx => (congrArg D.coverMap (dif_pos hx)).trans (hsf ⟨x, hx⟩))
    -- both coverings have `p` sheets
    have := hf.pathConnectedSpace
    have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) (β.Surface p q)
    have h1 (x : M) : Nat.card (f ⁻¹' {x}) = p :=
      (natCard_fibre_eq hf.toIsNormalCovering hf.surjective x).trans hf.natCard
    exact nonempty_coveringIso_of_continuous hfc hC.isCoveringMap
      (fun x => Nat.finite_of_card_ne_zero ((h1 x).trans_ne (NeZero.ne p)))
      (fun x => (h1 x).trans ((natCard_fibre_eq hC.toIsNormalCovering hC.surjective x).trans
        hC.natCard).symm) F.continuous (funext hF)

end Published3.Links.CoverSurface
