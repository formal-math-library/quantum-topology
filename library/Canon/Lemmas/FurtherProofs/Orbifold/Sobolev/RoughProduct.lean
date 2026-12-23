/-
Products of sections of class `L²_1` with sections which are smooth off a thin set.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SliceForms
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothAt
import Canon.Lemmas.FurtherProofs.Orbifold.SecondOrder.BoundedSection
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.ThinSet

/-!
# Products with rough sections

Let a section over a closed orbifold be smooth off a thin set, and let it be bounded there with its
covariant derivative.  A parallel pairing carries the product with a section of class `L²_1` over
the cylinder to a section of this class.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.aestronglyMeasurable_of_isThin`: rough sections are
  measurable.
* `FurtherProofs.Orbifold.MetricBundle.exists_pairJets_of_isThin`: products with rough sections.
-/

open scoped Manifold ContDiff ENNReal Topology NNReal
open Set MeasureTheory Filter Manifold

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold.MetricBundle

open OrbifoldSpace
open InstantonKnot (IsThin headForm mapForm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {V'' : Type*} [NormedAddCommGroup V''] [InnerProductSpace ℝ V''] [FiniteDimensional ℝ V'']

section Measurable

variable [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [T2Space M]
  [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] {n : ℕ} {T : MetricFrame I M n} {S : Set M}

/-- **Sections which are smooth off a closed null set** are measurable with their derivatives. -/
theorem aestronglyMeasurable_of_isSmoothAt {F : MetricBundle T V} {a : M → V} (hS : IsClosed S)
    (h0 : T.volume S = 0) (ha : ∀ x ∉ S, F.IsSmoothAt a x) :
    AEStronglyMeasurable a T.volume ∧ AEStronglyMeasurable (F.gradient a) T.volume := by
  have := secondCountableTopology_quotient I M
  have h1 (x : M) (hx : x ∈ Sᶜ) : ∃ O, IsOpen O ∧ x ∈ O ∧
      AEStronglyMeasurable a (T.volume.restrict O) ∧
        AEStronglyMeasurable (F.gradient a) (T.volume.restrict O) := by
    obtain ⟨η, hη, hη0, hη1, -⟩ := exists_isSmoothFunction_zero_one_nhds I hS
      (isClosed_singleton (x := x)) (disjoint_singleton_right.2 hx)
    obtain ⟨O, hO1, hO, hxO⟩ := eventually_nhds_iff.1 (eventually_nhdsSet_iff_forall.1 hη1 x rfl)
    have h2 : F.IsSmooth fun y => η y • a y :=
      InstantonKnot.MetricBundle.isSmooth_smul_of_eventually hη
        (continuous_proj.tendsto_nhdsSet (mapsTo_preimage _ _) |>.eventually hη0)
          fun y hy => isSmoothAt_proj.1 (ha _ hy)
    have h3 {y : M} (hy : y ∈ O) : (fun y => η y • a y) =ᶠ[𝓝 y] a := by
      filter_upwards [hO.mem_nhds hy] with z hz
      rw [hO1 z hz, one_smul]
    exact ⟨O, hO, hxO, h2.stronglyMeasurable.aestronglyMeasurable.congr
      (ae_restrict_of_forall_mem hO.measurableSet fun y hy => (h3 hy).self_of_nhds),
      h2.stronglyMeasurable_gradient.aestronglyMeasurable.congr
        (ae_restrict_of_forall_mem hO.measurableSet fun y hy => gradient_congr (h3 hy))⟩
  choose! O hO hxO ha hga using h1
  obtain ⟨t, htS, ht, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := Sᶜ) fun x hx =>
    mem_nhdsWithin_of_mem_nhds ((hO x hx).mem_nhds (hxO x hx))
  have := ht.to_subtype
  have h2 : T.volume.restrict (⋃ x : t, O x) = T.volume :=
    Measure.restrict_eq_self_of_ae_mem <| (measure_eq_zero_iff_ae_notMem.1 h0).mono fun x hx => by
      simpa using hcov hx
  rw [← h2]
  exact ⟨.iUnion fun x => ha x (htS x.2), .iUnion fun x => hga x (htS x.2)⟩

/-- **Sections which are smooth off a thin set** are measurable with their derivatives. -/
theorem aestronglyMeasurable_of_isThin {F : MetricBundle T V} {a : M → V}
    (hS : IsThin T.cover (proj ⁻¹' S)) (ha : ∀ x ∉ S, F.IsSmoothAt a x) :
    AEStronglyMeasurable a T.volume ∧ AEStronglyMeasurable (F.gradient a) T.volume :=
  aestronglyMeasurable_of_isSmoothAt (isClosed_of_isThin hS)
    (measure_eq_zero_iff_ae_notMem.2 <| T.ae_volume_iff.2 <|
      measure_eq_zero_iff_ae_notMem.1 hS.measure_eq_zero) ha

omit [I.Boundaryless] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- A set whose parts in compact sets are thin is closed. -/
theorem isClosed_of_forall_isThin (hS : ∀ K, IsCompact K → IsThin T.cover (proj ⁻¹' (K ∩ S))) :
    IsClosed S := by
  have := locallyCompactSpace_quotient I M
  refine isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨K, hK, hxK⟩ := exists_compact_mem_nhds x
  have h1 := isClosed_of_isThin (hS K hK)
  refine (h1.closure_subset (mem_closure_iff_nhds.2 fun U hU => ?_)).2
  obtain ⟨y, hy, hyS⟩ := mem_closure_iff_nhds.1 hx _ (Filter.inter_mem hU hxK)
  exact ⟨y, hy.1, hy.2, hyS⟩

omit [T2Space M] in
/-- A set whose parts in compact sets are thin is a null set. -/
theorem volume_eq_zero_of_forall_isThin
    (hS : ∀ K, IsCompact K → IsThin T.cover (proj ⁻¹' (K ∩ S))) : T.volume S = 0 := by
  have := sigmaCompactSpace_quotient I M
  have h1 : S = ⋃ k, compactCovering M k ∩ S := by
    rw [← iUnion_inter, iUnion_compactCovering, univ_inter]
  rw [h1]
  exact measure_iUnion_null fun k => measure_eq_zero_iff_ae_notMem.2 <| T.ae_volume_iff.2 <|
    measure_eq_zero_iff_ae_notMem.1 (hS _ (isCompact_compactCovering M k)).measure_eq_zero

end Measurable

section Product

variable {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] {n : ℕ} {T : MetricFrame I M n}
  {F : MetricBundle T V} {F' : MetricBundle T V'} {F'' : MetricBundle T V''}
  {B : V →ₗ[ℝ] V' →ₗ[ℝ] V''} {U : Set M} {a : M → V} {g : M → PiLp 2 fun _ : Fin n => V}
  {u : M → V'}

/-- A section which is smooth on a set, times a section with support there. -/
private theorem isSmooth_pairing (hB : IsParallelPairing F F' F'' B)
    (ha : ∀ x ∈ U, F.IsSmoothAt a x) (hg : ∀ x ∈ U, g x = F.gradient a x) (hu : F'.IsSmooth u)
    (hU : tsupport u ⊆ U) : F''.IsSmooth (fun x => B (a x) (u x)) ∧ ∀ x,
      F''.gradient (fun x => B (a x) (u x)) x =
        mapForm n (B (a x)) (F'.gradient u x) + mapForm n (B.flip (u x)) (g x) := by
  have h0 {x : M} (hx : x ∉ tsupport u) : (fun y => B (a y) (u y)) =ᶠ[𝓝 x] 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
    rw [hy, Pi.zero_apply, map_zero, Pi.zero_apply]
  refine ⟨isSmooth_iff.2 fun x => ?_, fun x => ?_⟩ <;> by_cases hx : x ∈ tsupport u
  · exact hB.isSmoothAt (ha x (hU hx)) (hu.isSmoothAt x)
  · exact (isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq (h0 hx)
  · rw [hg x (hU hx)]
    exact hB.gradient (ha x (hU hx)).isDiffAt (hu.isDiffAt x)
  · rw [gradient_eq_zero_of_notMem_tsupport (notMem_tsupport_iff_eventuallyEq.2 (h0 hx)),
      gradient_eq_zero_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport hx, map_zero,
      map_zero, zero_add]
    rfl

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- **Products with sections which are smooth on a set**, if the sections with support there are
dense. -/
theorem exists_pairJets (hB : IsParallelPairing F F' F'' B) (hD : Dense {J : F'.jets |
    ∃ u, F'.IsJet J.1 u ∧ HasCompactSupport u ∧ tsupport u ⊆ U}) :
    ∃ K : ℝ≥0, ∀ (C : ℝ≥0) (a : M → V) (g : M → PiLp 2 fun _ : Fin n => V),
      (∀ x ∈ U, F.IsSmoothAt a x) → (∀ x ∈ U, g x = F.gradient a x) →
        AEStronglyMeasurable a T.volume → AEStronglyMeasurable g T.volume →
          (∀ᵐ x ∂T.volume, ‖a x‖ ≤ C) → (∀ᵐ x ∂T.volume, ‖g x‖ ≤ C) →
            ∃ A : F'.jets →L[ℝ] F''.jets, ‖A‖ ≤ K * C ∧ ∀ J,
              F''.jetValue (A J) =ᵐ[T.volume] (fun x => B (a x) (F'.jetValue J x)) ∧
              F''.jetGradient (A J) =ᵐ[T.volume] fun x => mapForm n (B (a x)) (F'.jetGradient J x) +
                mapForm n (B.flip (F'.jetValue J x)) (g x) := by
  set B0 := B.toContinuousBilinearMap
  set B1 := (mapForm n ∘ₗ B).toContinuousBilinearMap
  set B2 := (mapForm n ∘ₗ B.flip).flip.toContinuousBilinearMap
  refine ⟨‖B0‖₊ + ‖B1‖₊ + ‖B2‖₊, fun C a g ha hg ham hgm haC hgC => ?_⟩
  have hm {W W₁ W₂ : Type _} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W₁]
      [NormedSpace ℝ W₁] [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] (A : W →L[ℝ] W₁ →L[ℝ] W₂)
      {f : M → W} (hf : AEStronglyMeasurable f T.volume) (hC : ∀ᵐ x ∂T.volume, ‖f x‖ ≤ C) :
      MemLp (fun x => A (f x)) ∞ T.volume := memLp_top_of_bound
    (A.continuous.comp_aestronglyMeasurable hf) (‖A‖ * C) (hC.mono fun x => A.le_opNorm_of_le)
  have h0 := hm B0 ham haC
  have h1 := hm B1 ham haC
  have h2 := hm B2 hgm hgC
  set G : JetSpace T V' →L[ℝ] JetSpace T V'' :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap ∘L
      (fieldMulL T.volume _ h0 ∘L WithLp.fstL 2 ℝ _ _).prod
        (fieldMulL T.volume _ h1 ∘L WithLp.sndL 2 ℝ _ _ +
          fieldMulL T.volume _ h2 ∘L WithLp.fstL 2 ℝ _ _)
  have hG1 (J : JetSpace T V') : (G J).fst =ᵐ[T.volume] fun x => B (a x) (J.fst x) :=
    coeFn_fieldMulL h0 J.fst
  have hG2 (J : JetSpace T V') : (G J).snd =ᵐ[T.volume] fun x =>
      mapForm n (B (a x)) (J.snd x) + mapForm n (B.flip (J.fst x)) (g x) := by
    filter_upwards [coeFn_fieldMulL h1 J.snd, coeFn_fieldMulL h2 J.fst,
      Lp.coeFn_add (fieldMulL T.volume _ h1 J.snd) (fieldMulL T.volume _ h2 J.fst)] with x h3 h4 h5
    refine h5.trans ?_
    rw [Pi.add_apply, h3, h4]
    rfl
  have hG (J : F'.jets) : G J.1 ∈ F''.jets := by
    refine isClosed_property hD.denseRange_val (F''.compactJets.isClosed_topologicalClosure.preimage
      (G.continuous.comp continuous_subtype_val)) (fun ⟨J, u, hJ, hc, hU⟩ => ?_) J
    obtain ⟨h3, h4⟩ := isSmooth_pairing hB ha hg hJ.isSmooth hU
    refine mem_jets (hc.mono (Function.support_subset_iff'.2 fun x hx => ?_)) ⟨h3, ?_, ?_⟩
    · rw [Function.notMem_support.1 hx, map_zero]
    · filter_upwards [hG1 J.1, hJ.fst_ae_eq] with x h5 h6
      exact h5.trans (by rw [h6])
    · filter_upwards [hG2 J.1, hJ.fst_ae_eq, hJ.snd_ae_eq] with x h5 h6 h7
      exact h5.trans (by rw [h6, h7, h4])
  refine ⟨G.restrict fun J hJ => hG ⟨J, hJ⟩, ?_, fun J => ⟨hG1 J.1, hG2 J.1⟩⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun J => ?_
  have h3 : ‖J.1.fst‖ ≤ ‖J‖ := WithLp.norm_fst_le _ J.1
  have h4 : ‖J.1.snd‖ ≤ ‖J‖ := WithLp.norm_snd_le _ J.1
  have h5 : ‖(G J.1).fst‖ ≤ ‖B0‖ * C * ‖J‖ := (norm_fieldMulL_apply_le h0 J.1.fst
    (haC.mono fun x hx _ => B0.le_opNorm_of_le hx)).trans (by gcongr)
  have h6 : ‖(G J.1).snd‖ ≤ ‖B1‖ * C * ‖J‖ + ‖B2‖ * C * ‖J‖ := (norm_add_le _ _).trans
    (add_le_add ((norm_fieldMulL_apply_le h1 J.1.snd
      (haC.mono fun x hx _ => B1.le_opNorm_of_le hx)).trans (by gcongr))
      ((norm_fieldMulL_apply_le h2 J.1.fst
        (hgC.mono fun x hx _ => B2.le_opNorm_of_le hx)).trans (by gcongr)))
  have h7 : ‖G J.1‖ ≤ ‖(G J.1).fst‖ + ‖(G J.1).snd‖ := by
    rw [WithLp.prod_norm_eq_of_L2, Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [norm_nonneg (G J.1).fst, norm_nonneg (G J.1).snd]⟩
  refine h7.trans ((add_le_add h5 h6).trans_eq ?_)
  push_cast
  ring

end Product

section Cylinder

variable [MeasurableSpace E] [BorelSpace E] {X : Type*} [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [OrbifoldSpace I X] [MeasurableSpace X] [BorelSpace X] {n : ℕ}
  {T : MetricFrame I X n} {F : MetricBundle T V} {F' : MetricBundle T.cylinder V'}
  {F'' : MetricBundle T.cylinder V''} {B : V →ₗ[ℝ] V' →ₗ[ℝ] V''} {S : Set X}

/-- **Products with sections which are smooth off a thin set.** -/
theorem exists_pairJets_of_isThin (hB : IsParallelPairing F.cylinder F' F'' B)
    (hS : IsThin T.cover (proj ⁻¹' S)) :
    ∃ K : ℝ≥0, ∀ (C : ℝ≥0) (a : X → V), (∀ x ∉ S, F.IsSmoothAt a x) → (∀ x ∉ S, ‖a x‖ ≤ C) →
      (∀ x ∉ S, ‖F.gradient a x‖ ≤ C) → ∃ A : F'.jets →L[ℝ] F''.jets, ‖A‖ ≤ K * C ∧ ∀ J,
        F''.jetValue (A J) =ᵐ[T.cylinder.volume] (fun p => B (a p.2) (F'.jetValue J p)) ∧
        F''.jetGradient (A J) =ᵐ[T.cylinder.volume] fun p =>
          mapForm (n + 1) (B (a p.2)) (F'.jetGradient J p) +
            mapForm (n + 1) (B.flip (F'.jetValue J p)) (headForm n V (F.gradient a p.2)) := by
  obtain ⟨K, hK⟩ := exists_pairJets hB (F'.dense_isJet_of_isThin hS)
  refine ⟨K, fun C a ha haC hgC => ?_⟩
  obtain ⟨h1, h2⟩ := aestronglyMeasurable_of_isThin hS ha
  have hq : Measure.QuasiMeasurePreserving (Prod.snd : ℝ × X → X) T.cylinder.volume T.volume := by
    rw [T.volume_cylinder]
    exact Measure.quasiMeasurePreserving_snd
  have h5 : ∀ᵐ x ∂T.volume, x ∉ S :=
    T.ae_volume_iff.2 (measure_eq_zero_iff_ae_notMem.1 hS.measure_eq_zero)
  have h0 : ∀ᵐ p ∂T.cylinder.volume, p.2 ∉ S := hq.ae h5
  have h3 (p : ℝ × X) (hp : p.2 ∉ S) : F.cylinder.IsSmoothAt (fun p => a p.2) p :=
    ContMDiffAt.comp (g := F.cover.read (T.cover.index (lift p.2)) (a ∘ proj)) (lift p) (ha p.2 hp)
      contMDiffAt_snd
  refine hK C (fun p => a p.2) (fun p => headForm n V (F.gradient a p.2)) (fun p hp => h3 p hp.2)
    (fun p hp => ?_) (h1.comp_quasiMeasurePreserving hq) ?_ (h0.mono fun p hp => haC _ hp)
    (h0.mono fun p hp => (InstantonKnot.norm_headForm _).trans_le (hgC _ hp))
  · have h4 := (h3 p hp.2).isDiffAt
    refine PiLp.ext (Fin.cases ?_ fun i => ?_)
    · exact ((cylinder_deriv_zero h4).trans (deriv_const p.1 (a p.2))).symm
    · exact (cylinder_deriv_succ h4 i).symm
  · exact (headForm n V).toContinuousLinearMap.continuous.comp_aestronglyMeasurable
      (h2.comp_quasiMeasurePreserving hq)

end Cylinder

end FurtherProofs.Orbifold.MetricBundle
