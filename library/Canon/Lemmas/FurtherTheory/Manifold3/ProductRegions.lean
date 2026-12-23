/-
Product regions are components of the closure of the complement of a fibred submanifold.
-/
import Canon.Lemmas.FurtherTheory.Manifold3.BoundaryEmbedding
import Canon.Lemmas.FurtherTheory.Manifold3.GutsProducts
import Canon.Lemmas.SkeinStructure.Guts.GutsEuler
import Canon.Lemmas.TopManifold.Corner

/-!
# Product regions as components

A product region of a fibred submanifold `C` is a component of the closure of the complement of
`C`: without its two ends it is open in the manifold, by invariance of domain, and on the outer side
of each of its ends there is nothing else.  So gluing the pieces of `C` together across the product
regions between them does not change the negative Euler characteristic of what is left, and what is
left still meets the pieces in essential annuli.

## Main results

* `FurtherTheory.component_eq_of_isProductRegion`.
* `FurtherTheory.closure_compl_union_products`.
* `FurtherTheory.exists_annuli_union_products`.
* `FurtherTheory.negEulerCharacteristic_union_products`.
-/

open Set Topology AlgebraicTopology TopManifold Manifold3 SkeinStructure.Guts
open scoped unitInterval

namespace FurtherTheory

variable {X : Type} [TopologicalSpace X] {P C R : Set X}

/-- A product region lies in the closure of the complement of the submanifold, and near it there is
nothing else outside the submanifold. -/
theorem subset_interior_of_isProductRegion (hP : IsIncompressiblePair P)
    (hC : IsFibredSubmanifold P C) (hR : IsProductRegion P C R) :
    R ⊆ closure Cᶜ ∧ R ⊆ interior (C ∪ R) := by
  have := hP.1.t2Space
  obtain ⟨k, c, hc, -⟩ := exists_isCollaredPiece_of_isFibredSubmanifold hC
  obtain ⟨g, hg, rfl, hgC, hgP⟩ := hR
  -- without its ends the region is open in the manifold
  let U : Set ((Circle × unitInterval) × unitInterval) := {q | ¬ (q.2 = 0 ∨ q.2 = 1)}
  have hU : IsOpen U := ((isClosed_eq continuous_snd continuous_const).union
    (isClosed_eq continuous_snd continuous_const)).isOpen_compl
  have hUd : Dense U := by
    have h1 : Dense {t : unitInterval | ¬ (t = 0 ∨ t = 1)} :=
      (dense_univ.sdiff_finite (toFinite {(0 : unitInterval), 1})).mono fun t ht h => ht.2 h
    exact (dense_univ.prod h1).mono fun q hq => hq.2
  have hgU : ∀ q, q ∈ U ↔ g q ∉ C := fun q => (hgC q.1 q.2).not.symm
  have hK : IsTopologicalManifold 3 ((Circle × unitInterval) × unitInterval) :=
    (isTopologicalManifold_circle.prod_one isTopologicalManifold_unitInterval).prod_one
      isTopologicalManifold_unitInterval
  have hopen : IsOpen (g '' U) := by
    have h := isOpenEmbedding_of_mapsTo_boundary (n := 3) (f := fun q : ↥U => g q)
      (hK.of_isOpen hU) hP.1 (hg.continuous.comp continuous_subtype_val)
      (hg.injective.comp Subtype.val_injective) fun q hq => hP.2.2.2.2.2.1 (by
        rw [boundary_subtype_of_isOpen hU, mem_preimage, boundary_annulus_prod_unitInterval] at hq
        rcases hq with h | h | h | h
        · exact hgP _ _ (Or.inl h)
        · exact hgP _ _ (Or.inr h)
        · exact absurd (Or.inl h) q.2
        · exact absurd (Or.inr h) q.2)
    have h2 := h.isOpen_range
    rwa [show (fun q : ↥U => g q) = g ∘ Subtype.val from rfl, range_comp, Subtype.range_val] at h2
  have hcl : range g ⊆ closure (g '' U) := hg.continuous.range_subset_closure_image_dense hUd
  have hclosed : IsClosed (range g) := (isCompact_range hg.continuous).isClosed
  have hsub : range g ⊆ closure Cᶜ :=
    hcl.trans (closure_mono (image_subset_iff.2 fun q hq => (hgU q).1 hq))
  refine ⟨hsub, ?_⟩
  rintro _ ⟨q, rfl⟩
  refine mem_interior_iff_mem_nhds.2 ?_
  by_cases hq : q ∈ U
  · exact Filter.mem_of_superset (hopen.mem_nhds (mem_image_of_mem g hq))
      ((image_subset_range g U).trans subset_union_right)
  have hqC : g q ∈ C := not_not.1 fun h => hq ((hgU q).2 h)
  obtain ⟨⟨i, z⟩, hz⟩ : g q ∈ range fun k => c (k, 0) := by
    rw [← hc.frontier_eq, frontier_eq_closure_inter_closure]
    exact ⟨subset_closure hqC, hsub ⟨q, rfl⟩⟩
  have hW : IsOpen (c '' {p | p.1.1 = i}) := hc.isOpenEmbedding.isOpenMap _
    ((isOpen_discrete {i}).preimage (continuous_fst.comp continuous_fst))
  let V : Set X := (fun p : (Circle × unitInterval) × ℝ => c ((i, p.1), p.2)) '' (univ ×ˢ Ioi 0)
  have hV : IsPreconnected V := (isPreconnected_univ.prod isPreconnected_Ioi).image _
    (hc.isOpenEmbedding.continuous.comp (by fun_prop)).continuousOn
  have hVC : ∀ v ∈ V, v ∉ C := by
    rintro _ ⟨p, hp, rfl⟩ h
    exact absurd ((hc.mem_iff _ _).1 h) (not_le.2 hp.2)
  have hVU : V ⊆ g '' U := by
    refine hV.subset_left_of_subset_union hopen hclosed.isOpen_compl ?_ (fun v hv => ?_) ?_
    · exact disjoint_left.2 fun v hv h => h (image_subset_range g U hv)
    · by_cases h : v ∈ range g
      · obtain ⟨p, rfl⟩ := h
        exact Or.inl ⟨p, (hgU p).2 (hVC _ hv), rfl⟩
      · exact Or.inr h
    · obtain ⟨_, ⟨⟨⟨j, w⟩, t⟩, hj, rfl⟩, hw⟩ := mem_closure_iff.1 (hcl ⟨q, rfl⟩) _ hW
        ⟨((i, z), 0), rfl, hz⟩
      obtain rfl : j = i := hj
      obtain ⟨p, hp, hpw⟩ := id hw
      have ht : 0 < t := not_le.1 fun h => (hgU p).1 hp (hpw ▸ (hc.mem_iff _ _).2 h)
      exact ⟨_, ⟨(w, t), ⟨trivial, ht⟩, rfl⟩, hw⟩
  refine Filter.mem_of_superset (hW.mem_nhds ⟨((i, z), 0), rfl, hz⟩) ?_
  rintro _ ⟨⟨⟨j, w⟩, t⟩, hj, rfl⟩
  obtain rfl : j = i := hj
  rcases le_or_gt t 0 with ht | ht
  · exact Or.inl ((hc.mem_iff _ _).2 ht)
  · exact Or.inr (image_subset_range g U (hVU ⟨(w, t), ⟨trivial, ht⟩, rfl⟩))

/-- A product region of a fibred submanifold is a component of the closure of its complement. -/
theorem component_eq_of_isProductRegion (hP : IsIncompressiblePair P)
    (hC : IsFibredSubmanifold P C) (hR : IsProductRegion P C R) {x : X} (hx : x ∈ R) :
    connectedComponentIn (closure Cᶜ) x = R := by
  have := hP.1.t2Space
  obtain ⟨hsub, hN⟩ := subset_interior_of_isProductRegion hP hC hR
  obtain ⟨g, hg, rfl, -⟩ := hR
  have hclosed : IsClosed (range g) := (isCompact_range hg.continuous).isClosed
  have hNsub : interior (C ∪ range g) ∩ closure Cᶜ ⊆ range g := fun y ⟨hy, hyc⟩ => by
    refine hclosed.closure_subset (mem_closure_iff.2 fun O hO hyO => ?_)
    obtain ⟨v, ⟨hvO, hv⟩, hvC⟩ := mem_closure_iff.1 hyc (O ∩ interior (C ∪ range g))
      (hO.inter isOpen_interior) ⟨hyO, hy⟩
    exact ⟨v, hvO, (interior_subset hv).resolve_left hvC⟩
  refine Subset.antisymm ?_
    ((isPreconnected_range hg.continuous).subset_connectedComponentIn hx hsub)
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn
    (range g) (closure Cᶜ \ interior (C ∪ range g)) hclosed
    (isClosed_closure.sdiff isOpen_interior) (fun y hy => ?_) ?_).resolve_right fun h => ?_
  · have hy' := connectedComponentIn_subset _ _ hy
    by_cases h : y ∈ interior (C ∪ range g)
    exacts [Or.inl (hNsub ⟨h, hy'⟩), Or.inr ⟨hy', h⟩]
  · exact eq_empty_of_forall_notMem fun y hy => hy.2.2.2 (hN hy.2.1)
  · exact (h (mem_connectedComponentIn (hsub hx))).2 (hN hx)

/-- When the product regions are added to a fibred submanifold, the closure of its complement loses
them and nothing else. -/
theorem closure_compl_union_products (hP : IsIncompressiblePair P) (hC : IsFibredSubmanifold P C) :
    closure (C ∪ ⋃₀ {R | IsProductRegion P C R})ᶜ =
      closure Cᶜ \ ⋃₀ {R | IsProductRegion P C R} := by
  obtain ⟨hX, hXc, -⟩ := id hP
  have := hX.t2Space
  obtain ⟨k, c, hc, -⟩ := exists_isCollaredPiece_of_isFibredSubmanifold hC
  have hG := hc.flip.isTopologicalManifold (n := 2) hX (isTopologicalManifold_fin_prod
    (isTopologicalManifold_circle.prod_one isTopologicalManifold_unitInterval) k)
  choose e he using hG.exists_halfSpace_chart
  let : ChartedSpace (EuclideanHalfSpace 3) ↥(closure Cᶜ) :=
    { atlas := range e, chartAt := e, mem_chart_source := he, chart_mem_atlas := mem_range_self }
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) ↥(closure Cᶜ)
  refine Subset.antisymm
    (fun y hy => ⟨closure_mono (compl_subset_compl.2 subset_union_left) hy, ?_⟩)
    fun y ⟨hy, hyR⟩ => mem_closure_iff.2 fun O hO hyO => ?_
  · rintro ⟨R, hR, hyR⟩
    obtain ⟨z, hz, hzR⟩ := mem_closure_iff.1 hy _ isOpen_interior
      ((subset_interior_of_isProductRegion hP hC hR).2 hyR)
    exact hzR ((interior_subset hz).imp_right fun h => ⟨R, hR, h⟩)
  · let y' : ↥(closure Cᶜ) := ⟨y, hy⟩
    obtain ⟨V, hV, hVy⟩ := isOpen_induced_iff.1 (isOpen_connectedComponent (x := y'))
    obtain ⟨z, ⟨hzO, hzV⟩, hzC⟩ := mem_closure_iff.1 hy (O ∩ V) (hO.inter hV)
      ⟨hyO, hVy.symm.subset mem_connectedComponent⟩
    refine ⟨z, hzO, fun h => h.elim hzC ?_⟩
    rintro ⟨R, hR, hzR⟩
    have hz : z ∈ connectedComponentIn (closure Cᶜ) y := by
      rw [connectedComponentIn_eq_image hy]
      exact ⟨⟨z, subset_closure hzC⟩, hVy.subset hzV, rfl⟩
    refine hyR ⟨R, hR, ?_⟩
    rw [← component_eq_of_isProductRegion hP hC hR hzR, ← connectedComponentIn_eq hz]
    exact mem_connectedComponentIn hy

/-- With the product regions added, a fibred submanifold still meets the closure of its complement
in finitely many disjoint essential annuli. -/
theorem exists_annuli_union_products (hP : IsIncompressiblePair P)
    (hC : IsFibredSubmanifold P C) : ∃ 𝒜 : Finset (Set X), (∀ A ∈ 𝒜, IsEssentialAnnulus P A) ∧
      (𝒜 : Set (Set X)).PairwiseDisjoint id ∧ (C ∪ ⋃₀ {R | IsProductRegion P C R}) ∩
        closure (C ∪ ⋃₀ {R | IsProductRegion P C R})ᶜ = ⋃ A ∈ 𝒜, A := by
  classical
  obtain ⟨𝒜, hA, hd, hfr⟩ := hC.2.2.2
  refine ⟨𝒜.filter fun A => Disjoint A (⋃₀ {R | IsProductRegion P C R}),
    fun A h => hA A (Finset.mem_filter.1 h).1,
    hd.subset fun A h => (Finset.mem_filter.1 h).1, ?_⟩
  rw [closure_compl_union_products hP hC]
  rw [frontier_eq_closure_inter_closure, hC.1.closure_eq] at hfr
  have hfr' : ∀ x, x ∈ C ∧ x ∈ closure Cᶜ ↔ ∃ A ∈ 𝒜, x ∈ A := fun x =>
    (Set.ext_iff.1 hfr x).trans (by simp only [mem_iUnion, exists_prop])
  ext x
  simp only [mem_iUnion₂, Finset.mem_filter, exists_prop]
  constructor
  · rintro ⟨hx, hxG, hxR⟩
    obtain ⟨A, hAm, hxA⟩ := (hfr' x).1 ⟨hx.resolve_right hxR, hxG⟩
    refine ⟨A, ⟨hAm, disjoint_left.2 ?_⟩, hxA⟩
    rintro y hyA ⟨R, hR, hyR⟩
    obtain ⟨c, hc, hr, -⟩ := hA A hAm
    have hpre : IsPreconnected A := hr ▸ isPreconnected_range (hc.continuous.comp (by fun_prop))
    refine hxR ⟨R, hR, ?_⟩
    rw [← component_eq_of_isProductRegion hP hC hR hyR]
    exact hpre.subset_connectedComponentIn hyA (fun z hz => ((hfr' z).2 ⟨A, hAm, hz⟩).2) hxA
  · rintro ⟨A, ⟨hAm, hAR⟩, hxA⟩
    have h := (hfr' x).2 ⟨A, hAm, hxA⟩
    exact ⟨Or.inl h.1, h.2, disjoint_left.1 hAR hxA⟩

/-- **Adding the product regions** to a fibred submanifold does not change the negative Euler
characteristic of the closure of its complement. -/
theorem negEulerCharacteristic_union_products (hP : IsIncompressiblePair P)
    (hC : IsFibredSubmanifold P C) :
    negEulerCharacteristic ↥(closure (C ∪ ⋃₀ {R | IsProductRegion P C R})ᶜ) =
      negEulerCharacteristic ↥(closure Cᶜ) := by
  have h : closure Cᶜ \ ⋃₀ {R | IsProductRegion P C R} =
      {x ∈ closure Cᶜ | ¬ IsProductRegion P C (connectedComponentIn (closure Cᶜ) x)} := by
    ext x
    refine and_congr_right fun hx => not_congr ⟨?_, fun h => ⟨_, h, mem_connectedComponentIn hx⟩⟩
    rintro ⟨R, hR, hxR⟩
    exact (component_eq_of_isProductRegion hP hC hR hxR).symm ▸ hR
  rw [closure_compl_union_products hP hC, h]
  exact negEulerCharacteristic_setOf_component fun _ => eulerCharacteristic_of_isProductRegion

end FurtherTheory
