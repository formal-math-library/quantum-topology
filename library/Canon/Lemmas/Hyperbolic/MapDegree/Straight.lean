/-
Homotopies between maps of a glued space with the same ideal simplices.
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.EdgePoints
import Canon.Lemmas.Hyperbolic.MapDegree.OffVertices
import Canon.Lemmas.Hyperbolic.SiteCells.Segment
import Canon.Lemmas.Links2.IdealTetrahedron
import Canon.Lemmas.FurtherNotions.IdealDegree.EdgeIdealization

/-!
# Homotopies between maps with the same ideal simplices

Let two idealizations of maps of a glued space to a hyperbolic manifold have the same points at
infinity, and let their lifts go to the ideal simplices with these points and tend to them at the
corners. The segments between the lifts stay in the ideal simplices and tend to the same points, so
they give a homotopy of the maps away from the vertices. As an ideal simplex has finite volume, over
almost every point of the manifold this homotopy is proper.

## Main results

* `Hyperbolic.IdealizationData.exists_homotopy`
* `Hyperbolic.IdealizationData.exists_homotopy_edgeLift`
-/

noncomputable section

open Set Filter Topology Complex MeasureTheory Hyperbolic.SiteCells FurtherNotions.IdealDegree
open scoped MatrixGroups OnePoint unitInterval

namespace Hyperbolic

/-- When points of hyperbolic space tend to a point at infinity, the values of its null vector get
small against those of a positive vector. -/
theorem tendsto_polar_of_tendsto_idealNhds {α : Type*} {l : Filter α} {p : α → UpperHalfSpace}
    {w : OnePoint ℂ} (h : Tendsto p l (idealNhds w)) :
    Tendsto (fun a => polar (infinityVector w) (ofPoint (p a)) /
      polar ((1, 1, 0) : SiteCells.Space) (ofPoint (p a))) l (𝓝 0) := by
  have hT (q : UpperHalfSpace) :
      polar ((1, 1, 0) : SiteCells.Space) (ofPoint q) = (normSq q.z + q.t ^ 2 + 1) / q.t := by
    simp [polar_apply, ofPoint]
    ring
  have hn (q : UpperHalfSpace) : 0 < normSq q.z + q.t ^ 2 + 1 := by
    have := normSq_nonneg q.z
    positivity
  induction w using OnePoint.rec with
  | infty =>
    rw [tendsto_idealNhds_infty_iff, ← Metric.cobounded_eq_cocompact,
      ← tendsto_norm_atTop_iff_cobounded] at h
    have e (a : α) : polar (infinityVector ∞) (ofPoint (p a)) /
        polar ((1, 1, 0) : SiteCells.Space) (ofPoint (p a)) =
          (normSq (p a).z + (p a).t ^ 2 + 1)⁻¹ := by
      rw [hT, show polar (infinityVector ∞) (ofPoint (p a)) = 1 / (p a).t by
        simp [infinityVector, PreBloch.coord, polar_infty_ofPoint],
        div_div_div_cancel_right₀ (p a).t_pos.ne', one_div]
    simp_rw [e]
    refine tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun a => ?_)
      ((tendsto_pow_atTop two_ne_zero).comp h))
    exact (norm_sq_le_normSq_add (p a)).1.trans (le_add_of_nonneg_right zero_le_one)
  | coe b =>
    rw [tendsto_idealNhds_coe_iff] at h
    have e (a : α) : polar (infinityVector b) (ofPoint (p a)) /
        polar ((1, 1, 0) : SiteCells.Space) (ofPoint (p a)) =
          (normSq ((p a).z - b) + (p a).t ^ 2) / (normSq (p a).z + (p a).t ^ 2 + 1) := by
      have := (p a).t_pos.ne'
      have := (hn (p a)).ne'
      rw [hT]
      simp [infinityVector, PreBloch.coord, polar_apply, ofPoint, normSq_apply] at this ⊢
      field_simp
      ring
    have hc : Continuous fun x : ℂ × ℝ =>
        (normSq (x.1 - b) + x.2 ^ 2) / (normSq x.1 + x.2 ^ 2 + 1) :=
      ((continuous_normSq.comp (continuous_fst.sub continuous_const)).add
        (continuous_snd.pow 2)).div (((continuous_normSq.comp continuous_fst).add
          (continuous_snd.pow 2)).add continuous_const) fun x => by
            have := normSq_nonneg x.1
            positivity
    simp_rw [e]
    simpa [Function.comp_def] using (hc.tendsto (b, 0)).comp h

/-- The vector of a point of a segment. -/
theorem exists_ofPoint_segmentPoint (p q : UpperHalfSpace) (s : I) :
    ∃ c : ℝ, 0 < c ∧ ofPoint (segmentPoint p q s) = c • segmentVec p q s := by
  have hs := Real.sqrt_pos.2 (segmentVec_mem_future p q s).2
  exact ⟨_, inv_pos.2 hs, (eq_inv_smul_iff₀ hs.ne').2 (smul_ofPoint_rayPoint _)⟩

/-- A segment whose ends tend to a point at infinity tends to it. -/
theorem tendsto_segmentPoint {α : Type*} {l : Filter α} {p q : α → UpperHalfSpace} (s : α → I)
    {w : OnePoint ℂ} (hp : Tendsto p l (idealNhds w)) (hq : Tendsto q l (idealNhds w)) :
    Tendsto (fun a => segmentPoint (p a) (q a) (s a)) l (idealNhds w) := by
  have hN := infinityVector_mem_causal w
  have hT : ((1, 1, 0) : SiteCells.Space) ∈ future := by simp [future, quad]
  have h1 := (tendsto_polar_of_tendsto_idealNhds hp).add (tendsto_polar_of_tendsto_idealNhds hq)
  rw [add_zero] at h1
  have h0 (x : UpperHalfSpace) := polar_nonneg hN.1 (future_subset_causal (ofPoint_mem_future x))
  have hpos (x : UpperHalfSpace) : 0 < polar ((1, 1, 0) : SiteCells.Space) (ofPoint x) := by
    rw [polar_comm]
    exact polar_pos (ofPoint_mem_future x) (future_subset_causal hT) (by simp)
  refine tendsto_idealNhds_of_polar (squeeze_zero (fun a => div_nonneg (h0 _) (hpos _).le)
    (fun a => ?_) h1)
  obtain ⟨c, hc, e⟩ := exists_ofPoint_segmentPoint (p a) (q a) (s a)
  have hsum : 0 < polar ((1, 1, 0) : SiteCells.Space) (segmentVec (p a) (q a) (s a)) := by
    rw [polar_comm]
    exact polar_pos (segmentVec_mem_future _ _ _) (future_subset_causal hT) (by simp)
  rw [e, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ hc.ne',
    div_le_iff₀ hsum, segmentVec]
  simp only [map_add, map_smul, smul_eq_mul]
  have h2 (x : UpperHalfSpace) := div_nonneg (h0 x) (hpos x).le
  have h3 (x : UpperHalfSpace) :=
    div_mul_cancel₀ (polar (infinityVector w) (ofPoint x)) (hpos x).ne'
  linear_combination ((s a : ℝ) - 1) * h3 (p a) - (s a : ℝ) * h3 (q a) +
    mul_nonneg (mul_nonneg (h2 (p a)) (s a).2.1) (hpos (q a)).le +
    mul_nonneg (mul_nonneg (h2 (q a)) (sub_nonneg.2 (s a).2.2)) (hpos (p a)).le

/-- Ideal simplices are convex. -/
theorem segmentPoint_mem_idealSimplex {v : Fin 4 → OnePoint ℂ} {p q : UpperHalfSpace}
    (hp : p ∈ idealSimplex v) (hq : q ∈ idealSimplex v) (s : I) :
    segmentPoint p q s ∈ idealSimplex v := by
  rw [idealSimplex_eq_sector] at *
  obtain ⟨c, hc, e⟩ := exists_ofPoint_segmentPoint p q s
  obtain ⟨a, ha, hpa⟩ := hp
  obtain ⟨b, hb, hqb⟩ := hq
  refine ⟨fun i => c * ((1 - s) * a i + s * b i), fun i => mul_nonneg hc.le (add_nonneg
    (mul_nonneg (sub_nonneg.2 s.2.2) (ha i)) (mul_nonneg s.2.1 (hb i))), ?_⟩
  rw [e, segmentVec, hpa, hqb]
  simp only [Finset.smul_sum, mul_smul, add_smul, smul_add, Finset.sum_add_distrib]

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} {K : OrderedGluing}
  {f f' : K.Space → CuspCompactification Γ}

/-- Points of hyperbolic space that tend to a point at infinity leave finite sets. -/
theorem eventually_notMem_of_tendsto_idealNhds {α : Type*} {l : Filter α} {p : α → UpperHalfSpace}
    {w : OnePoint ℂ} (h : Tendsto p l (idealNhds w)) {P : Set UpperHalfSpace} (hP : P.Finite) :
    ∀ᶠ a in l, p a ∉ P := by
  let e (q : UpperHalfSpace) : OnePoint (ℂ × ℝ) := ((q.z, q.t) : ℂ × ℝ)
  refine ((tendsto_comap_iff.1 h).eventually_mem
    ((hP.image e).isClosed.isOpen_compl.mem_nhds ?_)).mono fun a ha ha' => ha ⟨p a, ha', rfl⟩
  rintro ⟨x, -, hx⟩
  induction w using OnePoint.rec with
  | infty => exact OnePoint.coe_ne_infty _ hx
  | coe b => exact x.t_pos.ne' (congrArg Prod.snd (OnePoint.coe_injective hx))

/-- A homotopy of a tetrahedron without its corners in hyperbolic space that tends to points at
infinity at the corners meets a finite set in a compact set of times and points. -/
theorem isCompact_setOf_mem_of_finite {L : I × stdSimplex ℝ (Fin 4) → UpperHalfSpace}
    (hc : ContinuousOn L {q | ∀ i, q.2 ≠ stdSimplex.vertex i}) {v : Fin 4 → OnePoint ℂ}
    (hl : ∀ i, Tendsto L (⊤ ×ˢ 𝓝[≠] stdSimplex.vertex i) (idealNhds (v i)))
    {P : Set UpperHalfSpace} (hP : P.Finite) :
    IsCompact {q | (∀ i, q.2 ≠ stdSimplex.vertex i) ∧ L q ∈ P} := by
  have : CompactSpace (stdSimplex ℝ (Fin 4)) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin 4))
  have h (i : Fin 4) : ∃ U : Set (stdSimplex ℝ (Fin 4)), IsOpen U ∧ stdSimplex.vertex i ∈ U ∧
      ∀ s, ∀ x ∈ U, x ≠ stdSimplex.vertex i → L (s, x) ∉ P := by
    have h := eventually_notMem_of_tendsto_idealNhds (hl i) hP
    rw [top_prod, eventually_comap, eventually_iff, mem_nhdsWithin] at h
    obtain ⟨U, hU, hi, h⟩ := h
    exact ⟨U, hU, hi, fun s x hx hxi => h ⟨hx, hxi⟩ (s, x) rfl⟩
  choose U hU hi hUP using h
  have hC : IsClosed {q : I × stdSimplex ℝ (Fin 4) | ∀ i, q.2 ∉ U i} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => ((hU i).preimage continuous_snd).isClosed_compl
  have hCU : {q : I × stdSimplex ℝ (Fin 4) | ∀ i, q.2 ∉ U i} ⊆
      {q | ∀ i, q.2 ≠ stdSimplex.vertex i} := fun q hq i e => hq i (e ▸ hi i)
  convert ((hc.mono hCU).preimage_isClosed_of_isClosed hC hP.isClosed).isCompact using 1
  ext q
  exact ⟨fun hq => ⟨fun i hqi => hUP i q.1 q.2 hqi (hq.1 i) hq.2, hq.2⟩, fun hq => ⟨hCU hq.1, hq.2⟩⟩

/-- **Maps with the same ideal simplices are homotopic** away from the vertices, by a homotopy that
is proper over almost every point of the manifold. -/
theorem IdealizationData.exists_homotopy (D : IdealizationData Γ K f) (D' : IdealizationData Γ K f')
    (h : D.point = D'.point)
    (hD : ∀ t x, (∀ i, x ≠ stdSimplex.vertex i) → D.lift t x ∈ idealSimplex (D.point t))
    (hl : ∀ t i, Tendsto (D.lift t) (𝓝[≠] stdSimplex.vertex i) (idealNhds (D.point t i)))
    (hD' : ∀ t x, (∀ i, x ≠ stdSimplex.vertex i) → D'.lift t x ∈ idealSimplex (D.point t))
    (hl' : ∀ t i, Tendsto (D'.lift t) (𝓝[≠] stdSimplex.vertex i) (idealNhds (D.point t i))) :
    ∃ H : I → K.Space → CuspCompactification Γ, H 0 = f ∧ H 1 = f' ∧
      ContinuousOn (fun q : I × K.Space => H q.1 q.2) (univ ×ˢ K.offVertices) ∧
      ∀ᵐ p : UpperHalfSpace, IsCompact {q : I × K.Space | q.2 ∈ K.offVertices ∧
        H q.1 q.2 = CuspCompactification.mk (CuspidalHalfSpace.ofPoint p)} := by
  classical
  let L : I → Fin K.numTet → stdSimplex ℝ (Fin 4) → UpperHalfSpace := fun s t x =>
    segmentPoint (D.lift t x) (D'.lift t x) s
  let G : I → Fin K.numTet → stdSimplex ℝ (Fin 4) → CuspCompactification Γ := fun s t x =>
    CuspCompactification.mk (CuspidalHalfSpace.ofPoint (L s t x))
  have hG (s) {t t' u u'} (e : K.toSpace t u = K.toSpace t' u')
      (hu : ∀ i, u ≠ stdSimplex.vertex i) : G s t u = G s t' u' := by
    refine OrderedGluing.eq_of_toSpace_eq (fun a x hx => ?_) e hu
    obtain ⟨g, hg, h1, h2⟩ := D.exists_glue a
    obtain ⟨g', -, h1', h2'⟩ := D'.exists_glue a
    have e : moebius g = moebius g' :=
      Published2.IdealTetrahedron.moebius_eq_of_eq (D.distinct a.1) a.2 fun i hi => by
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
        rw [h2, h, h2']
    refine (CuspCompactification.mk_ofPoint_eq_mk_ofPoint_iff _ _).2 ⟨_, hg, ?_⟩
    exact (segmentPoint_smul g _ _ s).symm.trans
      (congrArg₂ (segmentPoint · · s) (h1 x hx) ((DFunLike.congr_fun e _).trans (h1' x hx)))
  let H : I → K.Space → CuspCompactification Γ := fun s x =>
    if x ∈ K.offVertices then G s (Quot.out x).1 (Quot.out x).2 else if s = 0 then f x else f' x
  have hH (s t u) (hu : ∀ i, u ≠ stdSimplex.vertex i) : H s (K.toSpace t u) = G s t u := by
    refine (if_pos (OrderedGluing.toSpace_mem_offVertices_iff.2 hu)).trans (hG s ?_ hu).symm
    exact (Quot.out_eq (K.toSpace t u)).symm
  have hLc (t) : ContinuousOn (fun q : I × stdSimplex ℝ (Fin 4) => L q.1 t q.2)
      {q | ∀ i, q.2 ≠ stdSimplex.vertex i} := by
    have hc : Continuous fun y : UpperHalfSpace × UpperHalfSpace × I =>
        segmentPoint y.1 y.2.1 y.2.2 := continuous_segmentPoint continuous_fst
      (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)
    have h1 : ContinuousOn (fun q : I × stdSimplex ℝ (Fin 4) => D.lift t q.2)
        {q | ∀ i, q.2 ≠ stdSimplex.vertex i} :=
      (D.continuousOn_lift t).comp continuousOn_snd fun _ hq => hq
    have h2 : ContinuousOn (fun q : I × stdSimplex ℝ (Fin 4) => D'.lift t q.2)
        {q | ∀ i, q.2 ≠ stdSimplex.vertex i} :=
      (D'.continuousOn_lift t).comp continuousOn_snd fun _ hq => hq
    have h3 : ContinuousOn (fun q : I × stdSimplex ℝ (Fin 4) => (D.lift t q.2, D'.lift t q.2, q.1))
        {q | ∀ i, q.2 ≠ stdSimplex.vertex i} := h1.prodMk (h2.prodMk continuousOn_fst)
    have h4 := hc.comp_continuousOn h3
    exact h4
  refine ⟨H, funext fun x => ?_, funext fun x => ?_, ?_, ?_⟩
  · by_cases hx : x ∈ K.offVertices
    · obtain ⟨⟨t, u⟩, rfl⟩ := Quot.exists_rep x
      have hu := OrderedGluing.toSpace_mem_offVertices_iff.1 hx
      refine (hH 0 t u hu).trans (Eq.trans ?_ (D.lift_spec t u hu))
      simp only [G, L, segmentPoint_zero]
    · exact (if_neg hx).trans (if_pos rfl)
  · by_cases hx : x ∈ K.offVertices
    · obtain ⟨⟨t, u⟩, rfl⟩ := Quot.exists_rep x
      have hu := OrderedGluing.toSpace_mem_offVertices_iff.1 hx
      refine (hH 1 t u hu).trans (Eq.trans ?_ (D'.lift_spec t u hu))
      simp only [G, L, segmentPoint_one]
    · exact (if_neg hx).trans (if_neg one_ne_zero)
  · refine OrderedGluing.continuousOn_offVertices_iff.2 fun t => ?_
    refine (ContinuousOn.congr ?_ fun q hq => hH q.1 t q.2 hq)
    exact ((continuous_quot_mk.comp
      CuspidalHalfSpace.isOpenEmbedding_ofPoint.continuous).comp_continuousOn (hLc t))
  · let S : CompleteStructure (MulAction.orbitRel.Quotient Γ UpperHalfSpace) :=
      ⟨Γ, D.regime.free, D.regime.properlyDiscontinuous, Homeomorph.refl _⟩
    have hfin (t) := ae_finite_setOf_smul_mem S (volume_sector_infinityVector_lt_top (D.point t))
    filter_upwards [ae_all_iff.2 hfin] with p hp
    have e : {q : I × K.Space | q.2 ∈ K.offVertices ∧
        H q.1 q.2 = CuspCompactification.mk (CuspidalHalfSpace.ofPoint p)} =
        ⋃ t, (fun q : I × stdSimplex ℝ (Fin 4) => (q.1, K.toSpace t q.2)) ''
          {q | (∀ i, q.2 ≠ stdSimplex.vertex i) ∧ L q.1 t q.2 ∈ (fun γ : S.Γ => γ • p) ''
            {γ : S.Γ | γ • p ∈ sector (infinityVector ∘ D.point t)}} := by
      ext ⟨s, x⟩
      constructor
      · rintro ⟨hx, hHx⟩
        obtain ⟨⟨t, u⟩, rfl⟩ := Quot.exists_rep x
        have hu := OrderedGluing.toSpace_mem_offVertices_iff.1 hx
        obtain ⟨γ, hγ, e⟩ := (CuspCompactification.mk_ofPoint_eq_mk_ofPoint_iff _ _).1
          (hHx.symm.trans (hH s t u hu))
        refine mem_iUnion.2 ⟨t, (s, u), ⟨hu, ⟨γ, hγ⟩, ?_, e⟩, rfl⟩
        show γ p ∈ sector (infinityVector ∘ D.point t)
        rw [e, ← idealSimplex_eq_sector]
        exact segmentPoint_mem_idealSimplex (hD t u hu) (hD' t u hu) s
      · intro hx
        obtain ⟨t, ⟨s', u⟩, ⟨hu, γ, -, e⟩, e'⟩ := mem_iUnion.1 hx
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
        refine ⟨OrderedGluing.toSpace_mem_offVertices_iff.2 hu, (hH _ t u hu).trans ?_⟩
        exact ((CuspCompactification.mk_ofPoint_eq_mk_ofPoint_iff _ _).2 ⟨γ.1, γ.2, e⟩).symm
    rw [e]
    exact isCompact_iUnion fun t => (isCompact_setOf_mem_of_finite (hLc t) (fun i =>
      tendsto_segmentPoint Prod.fst ((hl t i).comp tendsto_snd) ((hl' t i).comp tendsto_snd))
        ((hp t).image _)).image (continuous_fst.prodMk
          ((continuous_quot_mk.comp (Continuous.prodMk_right t)).comp continuous_snd))

/-- **Straight maps.** A map of the glued space whose lifts go to ideal simplices and tend to their
vertices is homotopic to one whose lifts are combinations of the null vectors of the vertices. -/
theorem IdealizationData.exists_homotopy_edgeLift (D : IdealizationData Γ K f)
    (hD : ∀ t x, (∀ i, x ≠ stdSimplex.vertex i) → D.lift t x ∈ idealSimplex (D.point t))
    (hl : ∀ t i, Tendsto (D.lift t) (𝓝[≠] stdSimplex.vertex i) (idealNhds (D.point t i))) :
    ∃ (f' : K.Space → CuspCompactification Γ) (D' : IdealizationData Γ K f')
      (y : Fin K.numTet → Fin 4 → Fin 4 → UpperHalfSpace)
      (H : I → K.Space → CuspCompactification Γ),
      D'.point = D.point ∧ (D'.lift = fun t => edgeLift (D.point t) (y t)) ∧ H 0 = f ∧ H 1 = f' ∧
      ContinuousOn (fun q : I × K.Space => H q.1 q.2) (univ ×ˢ K.offVertices) ∧
      ∀ᵐ p : UpperHalfSpace, IsCompact {q : I × K.Space | q.2 ∈ K.offVertices ∧
        H q.1 q.2 = CuspCompactification.mk (CuspidalHalfSpace.ofPoint p)} := by
  let S : CompleteStructure (MulAction.orbitRel.Quotient Γ UpperHalfSpace) :=
    ⟨Γ, D.regime.free, D.regime.properlyDiscontinuous, Homeomorph.refl _⟩
  have hS : S.IsOriented := D.regime.le_range
  obtain ⟨f', D', hp, hlift⟩ := exists_idealizationData_edgeLift hS D.distinct
    (y := fun t i j => D.lift t (stdSimplex.edgeMiddle i j)) (D.exists_glue_edgeMiddle hS)
  obtain ⟨H, hH⟩ := D.exists_homotopy D' hp.symm hD hl
    (fun t x hx => hlift ▸ edgeLift_mem_idealSimplex (D.distinct t) _ hx)
    fun t i => hlift ▸ tendsto_edgeLift (D.distinct t) _ i
  exact ⟨f', D', _, H, hp, hlift, hH⟩

end Hyperbolic

end
