/-
The class of a small loop around a marked point of a closed surface.
-/
import Canon.Lemmas.QuantumRep.PointBand
import Canon.Lemmas.Skein.Centre.WildSets
import Canon.Lemmas.Skein.ChebyshevFrobenius.PunctureClass
import Canon.Lemmas.Surface.CircleImmersion
import Canon.QuantumRep.OperatorSpace

/-!
# The class of a small loop around a marked point

Let `S` be a closed surface with a finite set `P` of marked points.  The vertical bands over the
boundary circles of all the discs around one marked point have the same class in the skein algebra
of the punctured surface, and this class is central.  Adding such a band to a framed link that lies
off the disc multiplies the class of the link by it.

## Main definitions and results

* `FurtherNotions.MarkedPoints.IsPointDisc P p e`: the map `e` is a closed disc around `p`.
* `FurtherNotions.MarkedPoints.pointClass o P A p`: the class of a small loop around `p`.
* `FurtherNotions.MarkedPoints.mk_eq_pointClass`: it is the class of every band around `p`.
* `FurtherNotions.MarkedPoints.pointClass_mem_center`: it is central.
* `FurtherNotions.MarkedPoints.mk_eq_pointClass_mul`: a band around `p` beside a framed link.
-/

open Set Function Metric
open scoped Manifold ContDiff
open QuantumRep

noncomputable section

namespace FurtherNotions.MarkedPoints

/-! ### Parts of framed links -/

/-- A closed part of a framed link is a framed link when the rest of the link is closed. -/
theorem exists_coe_eq_of_coe_eq_union {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] (L : Skein.FramedLink I M) {C U : Set M}
    (hC : IsClosed C) (hU : IsClosed U) (hCU : Disjoint C U) (hL : (L : Set M) = C ∪ U) :
    ∃ K : Skein.FramedLink I M, (K : Set M) = U := by
  obtain ⟨n, b, hb, hLb⟩ := L.exists_bands
  have hLb : C ∪ U = Skein.bandSet b := hL.symm.trans hLb
  let e := (Finite.equivFin {i : Fin n | Skein.band b i ⊆ U}).symm
  refine ⟨⟨Skein.bandSet fun j => b (e j), _, _,
    hb.reindex (σ := fun j => (e j : Fin n)) (Subtype.val_injective.comp e.injective), rfl⟩, ?_⟩
  change (Skein.bandSet fun j => b (e j)) = U
  rw [Skein.bandSet_eq_iUnion]
  refine subset_antisymm (iUnion_subset fun j => (e j).2) fun x hx => ?_
  obtain ⟨i, hi⟩ := mem_iUnion.1 (Skein.bandSet_eq_iUnion b ▸ hLb.subset (Or.inr hx))
  have hiU : Skein.band b i ⊆ U :=
    (isPreconnected_iff_subset_of_disjoint_closed.1 (hb.isConnected_band i).isPreconnected C U hC hU
      ((subset_iUnion _ i).trans (Skein.bandSet_eq_iUnion b ▸ hLb.ge))
      (by rw [hCU.inter_eq, inter_empty])).resolve_left fun h => disjoint_left.1 hCU (h hi) hx
  exact mem_iUnion.2 ⟨e.symm ⟨i, hiU⟩, by rw [Skein.band, e.apply_symm_apply]; exact hi⟩

/-- A connected set whose vertical band is a framed link is swept out, with its band, by a single
band. -/
theorem exists_band_of_coe_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [T2Space F]
    (K : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) {C : Set F} (hC : IsConnected C)
    (hK : (K : Set (F × ℝ)) = C ×ˢ Icc (-1 : ℝ) 1) :
    ∃ b : Fin 1 → ℝ × ℝ → F × ℝ, Skein.IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b ∧
      C ×ˢ Icc (-1 : ℝ) 1 = Skein.bandSet b := by
  obtain ⟨n, b, hb, hKb⟩ := K.exists_bands
  have hCb : C ×ˢ Icc (-1 : ℝ) 1 = Skein.bandSet b := hK.symm.trans hKb
  have hconn : IsConnected (Skein.bandSet b) :=
    hCb ▸ hC.prod (isConnected_Icc (by norm_num : (-1 : ℝ) ≤ 1))
  have hn : n = 1 := by
    have : ConnectedSpace (Skein.bandSet b) := isConnected_iff_connectedSpace.1 hconn
    rw [← hb.card_connectedComponents, Nat.card_eq_one_iff_unique]
    exact ⟨inferInstance, inferInstance⟩
  subst hn
  exact ⟨b, hb, hCb⟩

/-- A connected set whose vertical band is a framed link is a smooth simple closed curve in the
interior of the surface. -/
theorem exists_circle_of_coe_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
    (K : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) {C : Set F} (hC : IsConnected C)
    (hK : (K : Set (F × ℝ)) = C ×ˢ Icc (-1 : ℝ) 1) :
    ∃ γ : C(Circle, F), Injective γ ∧
      ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)) ∧
      (∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) ∧
      (∀ z, I.IsInteriorPoint (γ z)) ∧ range γ = C := by
  obtain ⟨b, hb, hCb⟩ := exists_band_of_coe_eq K hC hK
  obtain ⟨L, hL⟩ := Skein.exists_link_carrier_eq_of_prod_Icc_eq_bandSet hb hCb
  have hr : range (L 0) = C := by
    rw [← hL]
    exact (iUnion_eq_const fun i => by rw [Subsingleton.elim i 0]).symm
  obtain ⟨e, hesm, -, her, heexp⟩ := Surface.CircleImmersion.exists_of_periodic
    (L.contMDiff 0) (L.periodic 0) (L.mfderiv_ne_zero 0)
  have hfun : (fun t : ℝ => e (Circle.exp t)) = L 0 := funext heexp
  refine ⟨⟨e, hesm.continuous⟩, fun z w hzw => ?_, hfun ▸ L.contMDiff 0,
    hfun ▸ L.mfderiv_ne_zero 0, fun z => ?_, her.trans hr⟩
  · rw [ContinuousMap.coe_mk, ← Circle.exp_arg z, ← Circle.exp_arg w, heexp, heexp] at hzw
    obtain ⟨-, k, hk⟩ := L.injective hzw
    rw [← Circle.exp_arg z, ← Circle.exp_arg w, Circle.exp_eq_exp]
    exact ⟨k, by linarith⟩
  · exact Skein.isInteriorPoint_of_prod_Icc_eq_bandSet hb hCb (hr ▸ her ▸ mem_range_self z)

/-! ### Discs around a marked point -/

variable {S : Type*} [TopologicalSpace S] {P : Set S} {p : S} {e : ℂ → S}

/-- The map `e` gives a closed disc of `S` around the marked point `p`: it is continuous and
injective on the closed unit disc of `ℂ`, maps `0` to `p`, and its disc meets the closure of `P`
in `p` alone. -/
structure IsPointDisc (P : Set S) (p : S) (e : ℂ → S) : Prop where
  /-- The map is continuous on the closed disc. -/
  continuousOn : ContinuousOn e (closedBall 0 1)
  /-- The map is injective on the closed disc. -/
  injOn : InjOn e (closedBall 0 1)
  /-- The centre of the disc is the marked point. -/
  apply_zero : e 0 = p
  /-- The disc contains no other marked point. -/
  inter_closure : e '' closedBall 0 1 ∩ closure P = {p}

/-- The boundary circle of a disc around a marked point is a small loop around it. -/
theorem IsPointDisc.isPeripheralLoopAround [T2Space S] (h : IsPointDisc P p e) :
    Surface.IsPeripheralLoopAround (closure P) p (e '' sphere 0 1) := by
  refine ⟨(h.inter_closure.ge rfl).2, fun z => e z, (Continuous.isClosedEmbedding
    h.continuousOn.domRestrict fun z w hzw => Subtype.ext (h.injOn z.2 w.2 hzw)).isEmbedding,
    ?_, ⟨⟨0, mem_closedBall_self zero_le_one⟩, by simp, h.apply_zero⟩, ?_⟩
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, mem_sphere_zero_iff_norm.2 hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, sphere_subset_closedBall hz⟩, mem_sphere_zero_iff_norm.1 hz, rfl⟩
  · rintro _ ⟨⟨z, rfl⟩, hz⟩
    exact h.inter_closure.le ⟨mem_image_of_mem e z.2, hz⟩

/-- The boundary circle of a disc around a marked point lies in the punctured surface. -/
theorem IsPointDisc.image_sphere_subset (h : IsPointDisc P p e) :
    e '' sphere 0 1 ⊆ punctured P := by
  rintro _ ⟨z, hz, rfl⟩ hzP
  have h1 : e z = p := h.inter_closure.le ⟨mem_image_of_mem e (sphere_subset_closedBall hz), hzP⟩
  have h0 := h.injOn (sphere_subset_closedBall hz) (mem_closedBall_self zero_le_one)
    (h1.trans h.apply_zero.symm)
  simp [h0] at hz

/-- The boundary circle of a disc around a marked point, in the punctured surface. -/
theorem IsPointDisc.image_preimage (h : IsPointDisc P p e) :
    Subtype.val '' (Subtype.val ⁻¹' (e '' sphere 0 1) : Set (punctured P)) = e '' sphere 0 1 :=
  image_preimage_eq_of_subset (Subtype.range_coe ▸ h.image_sphere_subset)

/-- The boundary circle of a disc around a marked point is connected in the punctured surface. -/
theorem IsPointDisc.isConnected_preimage (h : IsPointDisc P p e) :
    IsConnected (Subtype.val ⁻¹' (e '' sphere 0 1) : Set (punctured P)) := by
  have h1 : IsConnected (e '' sphere 0 1) :=
    (isConnected_sphere (by rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num)
      0 zero_le_one).image e (h.continuousOn.mono sphere_subset_closedBall)
  rw [← h.image_preimage] at h1
  exact ⟨h1.nonempty.of_image,
    Topology.IsInducing.subtypeVal.isPreconnected_image.1 h1.isPreconnected⟩

variable [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  (o : Manifold.Orientation (𝓡 2) S) (A : ℂˣ)

omit [T2Space S] [IsManifold (𝓡 2) ∞ S] in
/-- The band over the boundary circle of a disc around a marked point, as a subset of the thickened
punctured surface. -/
theorem IsPointDisc.coe_eq (h : IsPointDisc P p e)
    {K : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured P × ℝ)}
    (hK : shadow K = (e '' sphere 0 1) ×ˢ Icc (-1) 1) :
    (K : Set (punctured P × ℝ)) = (Subtype.val ⁻¹' (e '' sphere 0 1)) ×ˢ Icc (-1 : ℝ) 1 := by
  refine (Subtype.val_injective.prodMap injective_id).image_injective ?_
  rw [prodMap_image_prod, image_id, h.image_preimage]
  exact hK

/-- A framed link which is a vertical band has the class of the curve below it. -/
theorem mk_eq_curveClass {F : Type*} [TopologicalSpace F] [T2Space F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
    (o : Manifold.Orientation (𝓡 2) F) {K : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    {C : Set F} (hK : (K : Set (F × ℝ)) = C ×ˢ Icc (-1 : ℝ) 1) :
    Skein.SkeinModule.mk (Skein.thickenedOrientation o) ℂ A K = Skein.curveClass o ℂ A C := by
  rw [Skein.curveClass_of_boundaryless, ← hK, Skein.FramedLink.ofSet_coe]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] in
/-- The inclusion of the punctured surface presents it as a punctured surface. -/
theorem isPuncturedSurface_val {g : ℕ} (hS : Surface.IsOfType S g 0 0) (hP : P.Finite) :
    Surface.IsPuncturedSurface (Subtype.val : punctured P → S) g (closure P).ncard := by
  have hr : (range (Subtype.val : punctured P → S))ᶜ = closure P := by
    rw [Subtype.range_coe]
    exact compl_compl _
  refine ⟨hS, (punctured P).isOpen.isOpenEmbedding_subtypeVal, ?_, by rw [hr]⟩
  rw [hr, hP.isClosed.closure_eq]
  exact hP

/-- The bands over the boundary circles of two discs around the same marked point of a closed
surface with finitely many marked points have the same class, and this class is central. -/
theorem mk_eq_mk_of_isPointDisc {g : ℕ} (hS : Surface.IsOfType S g 0 0) (hP : P.Finite)
    {e' : ℂ → S} (h : IsPointDisc P p e) (h' : IsPointDisc P p e')
    {K K' : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured P × ℝ)}
    (hK : shadow K = (e '' sphere 0 1) ×ˢ Icc (-1) 1)
    (hK' : shadow K' = (e' '' sphere 0 1) ×ˢ Icc (-1) 1) :
    Skein.SkeinModule.mk (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A K =
        Skein.SkeinModule.mk (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A K' ∧
      Skein.SkeinModule.mk (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A K ∈
        Subalgebra.center ℂ (Skein.SkeinAlgebra (o.restrictOpens (punctured P)) ℂ A) := by
  have hι := isPuncturedSurface_val hS hP
  have hr : (range (Subtype.val : punctured P → S))ᶜ = closure P := by
    rw [Subtype.range_coe]
    exact compl_compl _
  have hp : p ∉ range (Subtype.val : punctured P → S) := by
    rw [← mem_compl_iff, hr]
    exact (h.inter_closure.ge rfl).2
  obtain ⟨γ, hinj, hsm, himm, hint, hγ⟩ :=
    exists_circle_of_coe_eq K h.isConnected_preimage (h.coe_eq hK)
  obtain ⟨γ', hinj', hsm', himm', hint', hγ'⟩ :=
    exists_circle_of_coe_eq K' h'.isConnected_preimage (h'.coe_eq hK')
  have hl : Surface.IsPeripheralLoopAround (range (Subtype.val : punctured P → S))ᶜ p
      (Subtype.val '' range γ) := by
    rw [hr, hγ, h.image_preimage]
    exact h.isPeripheralLoopAround
  have hl' : Surface.IsPeripheralLoopAround (range (Subtype.val : punctured P → S))ᶜ p
      (Subtype.val '' range γ') := by
    rw [hr, hγ', h'.image_preimage]
    exact h'.isPeripheralLoopAround
  rw [mk_eq_curveClass A _ (h.coe_eq hK), mk_eq_curveClass A _ (h'.coe_eq hK'), ← hγ, ← hγ']
  exact ⟨Skein.KCF.curveClass_eq_of_isPeripheralLoopAround _ A _ hι hp γ γ' hinj hsm himm hint hl
      hinj' hsm' himm' hint' hl',
    Skein.KCF.curveClass_mem_center_of_isPeripheralLoopAround _ A _ hι hp γ hinj hsm himm hint hl⟩

/-! ### The class of a small loop -/

open Classical in
/-- The class of a small loop around the marked point `p` in the skein algebra of the punctured
surface: the class of the vertical band of heights `[-1, 1]` over the boundary circle of a disc
around `p`.  It does not depend on the disc when `S` is closed and `P` finite. -/
def pointClass (P : Set S) (p : S) : Skein.SkeinAlgebra (o.restrictOpens (punctured P)) ℂ A :=
  if h : ∃ (K : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured P × ℝ)) (e : ℂ → S),
      IsPointDisc P p e ∧ shadow K = (e '' sphere 0 1) ×ˢ Icc (-1) 1 then
    Skein.SkeinModule.mk (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A h.choose
  else 1

/-- The band over the boundary circle of any disc around a marked point has the class of the small
loops around it. -/
theorem mk_eq_pointClass {g : ℕ} (hS : Surface.IsOfType S g 0 0) (hP : P.Finite)
    (h : IsPointDisc P p e)
    {K : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured P × ℝ)}
    (hK : shadow K = (e '' sphere 0 1) ×ˢ Icc (-1) 1) :
    Skein.SkeinModule.mk (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A K =
      pointClass o A P p := by
  have hex : ∃ (K : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured P × ℝ)) (e : ℂ → S),
      IsPointDisc P p e ∧ shadow K = (e '' sphere 0 1) ×ˢ Icc (-1) 1 := ⟨K, e, h, hK⟩
  obtain ⟨e', h', hK'⟩ := hex.choose_spec
  rw [pointClass, dif_pos hex]
  exact (mk_eq_mk_of_isPointDisc o A hS hP h h' hK hK').1

/-- The class of a small loop around a marked point is central. -/
theorem pointClass_mem_center {g : ℕ} (hS : Surface.IsOfType S g 0 0) (hP : P.Finite) (p : S) :
    pointClass o A P p ∈
      Subalgebra.center ℂ (Skein.SkeinAlgebra (o.restrictOpens (punctured P)) ℂ A) := by
  by_cases hex : ∃ (K : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured P × ℝ)) (e : ℂ → S),
      IsPointDisc P p e ∧ shadow K = (e '' sphere 0 1) ×ˢ Icc (-1) 1
  · obtain ⟨K, e, h, hK⟩ := hex
    rw [← mk_eq_pointClass o A hS hP h hK]
    exact (mk_eq_mk_of_isPointDisc o A hS hP h h hK hK).2
  · rw [pointClass, dif_neg hex]
    exact Subalgebra.one_mem _

/-- Let `L` be a framed link with no point above the boundary circle of a disc around a marked
point.  The framed link made of `L` and the band over this circle has the product of the class of
the small loops around the marked point and of the class of `L`. -/
theorem mk_eq_pointClass_mul {g : ℕ} (hS : Surface.IsOfType S g 0 0) (hP : P.Finite)
    (h : IsPointDisc P p e)
    {L L' : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured P × ℝ)}
    (hL : Disjoint (shadow L) ((e '' sphere 0 1) ×ˢ univ))
    (hL' : shadow L' = shadow L ∪ (e '' sphere 0 1) ×ˢ Icc (-1) 1) :
    Skein.SkeinModule.mk (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A L' =
      pointClass o A P p * Skein.SkeinModule.mk
        (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A L := by
  set C : Set (punctured P) := Subtype.val ⁻¹' (e '' sphere 0 1) with hC
  have hLC : Disjoint (L : Set (punctured P × ℝ)) (C ×ˢ univ) := by
    rw [disjoint_left]
    exact fun q hq hqC => disjoint_left.1 hL (mem_image_of_mem _ hq) ⟨hqC.1, trivial⟩
  have hL'eq : (L' : Set (punctured P × ℝ)) =
      (L : Set (punctured P × ℝ)) ∪ C ×ˢ Icc (-1 : ℝ) 1 := by
    refine (Subtype.val_injective.prodMap injective_id).image_injective ?_
    rw [image_union, prodMap_image_prod, image_id, h.image_preimage]
    exact hL'
  have hCc : IsCompact C := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, h.image_preimage]
    exact (isCompact_sphere _ _).image_of_continuousOn
      (h.continuousOn.mono sphere_subset_closedBall)
  obtain ⟨K, hK⟩ := exists_coe_eq_of_coe_eq_union L' L.isCompact_coe.isClosed
    (hCc.prod isCompact_Icc).isClosed (hLC.mono_right (prod_mono_right (subset_univ _))) hL'eq
  have hKs : shadow K = (e '' sphere 0 1) ×ˢ Icc (-1) 1 := by
    rw [shadow, hK, prodMap_image_prod, image_id, h.image_preimage]
  rw [← mk_eq_pointClass o A hS hP h hKs]
  refine (Skein.SkeinAlgebra.mk_mul_mk_of_disjoint _ ℂ A ?_
    (by rw [hK, union_comm]; exact hL'eq)).symm
  rw [hK, disjoint_left]
  rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', hqq⟩
  exact disjoint_left.1 hLC hq' ⟨hqq ▸ hq.1, trivial⟩

end FurtherNotions.MarkedPoints
