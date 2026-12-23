/-
The derivatives of the terms of tame perturbations on the necks of a four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.EllipticOrder
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.TameFamily
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Terms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Family
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.SliceCondition
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Equation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.LineJets

/-!
# Derivatives of the terms on necks

On a neck of a four-manifold a tame perturbation of the slices is a term of the Seiberg-Witten
equations.  At a smooth pair the term is a smooth section.  If pairs are a Cauchy sequence in `L²_m`
of each compact set, with `m` at least one, so are the terms.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.NeckTerm.isSmooth_term`: the terms are smooth.
* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.exists_paths`: pairs on a neck as paths.
* `FurtherProofs.MonopoleKnot.SpincBundle.NeckTerm.exists_tendsto_eLpNorm_sub`: the terms of
  Cauchy sequences.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open Set Manifold MeasureTheory Filter MonopoleFloer
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot hiding cylinderFrame isLocalFrameOn_cylinderFrame

/-- The value of a pair on the cylinder depends on the paths at one time. -/
theorem SliceDatum.pathEquiv_congr (D : SliceDatum)
    {a b : (ℝ → D.Slice → ℝ) × (ℝ → MonopoleFloer.Field D.Slice)} {p : ℝ × D.Slice}
    (h : a.1 p.1 = b.1 p.1) (h' : a.2 p.1 = b.2 p.1) : D.pathEquiv a p = D.pathEquiv b p := by
  show toPath _ _ _ a.1 a.2 p = toPath _ _ _ b.1 b.2 p
  simp only [toPath, h, h']

/-- Paths are subtracted point by point. -/
private theorem SliceDatum.pathEquiv_sub (D : SliceDatum)
    (a b : (ℝ → D.Slice → ℝ) × (ℝ → MonopoleFloer.Field D.Slice)) (p : ℝ × D.Slice) :
    D.pathEquiv (a - b) p = D.pathEquiv a p - D.pathEquiv b p :=
  congrFun (map_sub D.pathLinear a b) p

namespace SpincBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}
  {v w : M → PairSpace}

/-- The values of the equations are identified on a neck. -/
theorem Neck.isIdentification_targets (N : S.Neck) :
    N.datum.spinc.targets.IsIdentification S.targets N.map :=
  SpincBundle.isIdentification_targets N.isIdentification_minus

/-- The term of a perturbation on a neck. -/
private theorem Neck.term_map (N : S.Neck) (β : ℝ → ℝ) (v : M → PairSpace)
    {p : ℝ × N.datum.Slice} (hp : p ∈ N.map.source) : N.term β v (N.map p) =
      N.datum.pathEquiv (0, fun t => β t • N.datum.perturbation (N.slice v t)) p := by
  rw [Neck.term, if_pos (N.map.map_source hp), N.map.left_inv hp]
  exact (toPath_smul _ _ _ 0 _ p β).symm.trans (N.datum.pathEquiv_congr
    (a := (fun t => β t • (0 : ℝ → N.datum.Slice → ℝ) t,
      fun t => β t • N.datum.perturbation (N.slice v t))) (smul_zero (β p.1)) rfl)

namespace NeckTerm

variable (N : S.NeckTerm)

private theorem mem_source {p : ℝ × N.datum.Slice} (hp : p ∈ tsupport N.weight ×ˢ univ) :
    p ∈ N.map.source := N.source_map ▸ ⟨N.tsupport_weight_subset hp.1, trivial⟩

/-- **The term of a perturbation at a smooth pair** is a smooth section. -/
theorem isSmooth_term (hv : S.pairs.IsSmooth v) : S.targets.IsSmooth (N.term N.weight v) := by
  refine MetricBundle.isSmooth_iff.2 fun x => ?_
  by_cases hx : x ∈ N.support
  · obtain ⟨p, hp, rfl⟩ := hx
    have hps := N.mem_source hp
    obtain ⟨c, z, hz, hcz⟩ :=
      Neck.exists_path hv (N.isOpen_times.mem_nhds (N.tsupport_weight_subset hp.1))
    have h1 := isSmoothFamily_smul (IsSmoothMap.isSmoothFamily (q := N.datum.perturbation)
      N.datum.isTame.smooth (z := z) ⟨(contDiff_fst.comp contDiff_snd).comp_contMDiff hz,
        (contDiff_snd.comp contDiff_snd).comp_contMDiff hz⟩) N.contDiff_weight
    have h2 : N.datum.spinc.pairs.IsSmooth
        (N.datum.pathEquiv (0, fun t => N.weight t • N.datum.perturbation (z t))) :=
      SliceDatum.isSmooth_pathEquiv.2
        ((contMDiff_const (c := (0 : ℝ))).prodMk_space (h1.1.prodMk_space h1.2))
    refine (N.isIdentification_targets.isSmoothAt_comp_iff hps).1
      (((SliceDatum.isSmooth_targets.2 h2).isSmoothAt p).congr_of_eventuallyEq ?_)
    filter_upwards [N.map.open_source.mem_nhds hps, (continuousAt_fst (p := p)).eventually hcz]
      with q hq hq'
    refine (N.term_map _ _ hq).trans (SliceDatum.pathEquiv_congr _ rfl ?_)
    simp only [hq'.2]
  · refine (MetricBundle.isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq ?_
    filter_upwards [N.isClosed_image.isOpen_compl.mem_nhds hx] with y hy
    exact N.term_eq_zero _ hy

end NeckTerm

variable [MeasurableSpace E] [BorelSpace E] [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- Pairs cut off in the time on a neck. -/
private theorem Neck.exists_cutoff (N : S.Neck) {J : Set ℝ} (hJ : IsCompact J)
    (hJN : J ⊆ N.times) : ∃ (χ : ℝ → ℝ) (L : Set M), ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ t ∈ J, ∀ᶠ s in 𝓝 t, χ s = 1) ∧ IsCompact L ∧
      (∀ v, S.pairs.IsSmooth v → N.datum.spinc.pairs.IsSmooth fun p => χ p.1 • v (N.map p)) ∧
      ∀ m, ∃ C : ℝ≥0, ∀ v, S.pairs.IsSmooth v →
        eLpNorm (N.datum.spinc.pairs.orderSize m fun p => χ p.1 • v (N.map p)) 2
          N.datum.metric.cylinder.volume ≤
            C * eLpNorm (S.pairs.orderSize m v) 2 (T.volume.restrict L) := by
  obtain ⟨J', hJ', hJJ', hJ'N⟩ := exists_compact_between hJ N.isOpen_times hJN
  obtain ⟨χ, δ, χ', h1, hc, h⟩ := N.exists_isSharedCutoff hJ' hJ'N
  obtain ⟨y⟩ : Nonempty N.datum.Slice := inferInstance
  set Z := tsupport fun p : ℝ × N.datum.Slice => χ p.1
  have hZ : Z ⊆ N.map.source := h.tsupport_subset
  set L := N.map '' Z
  have hL : IsCompact L := hc.isCompact.image_of_continuousOn (N.map.continuousOn.mono hZ)
  have hχ : ContDiff ℝ ∞ χ :=
    (h.contMDiff.comp (contMDiff_id.prodMk (contMDiff_const (c := y)))).contDiff
  refine ⟨χ, L, hχ, ?_, fun t ht => ?_, hL,
    fun v hv => h.isSmooth_smul_comp N.isIdentification_pairs hv, fun m => ?_⟩
  · exact HasCompactSupport.intro (hc.isCompact.image continuous_fst) fun t ht =>
      by_contra fun h' => ht ⟨(t, y), subset_tsupport _ h', rfl⟩
  · filter_upwards [isOpen_interior.mem_nhds (hJJ' ht)] with s hs using h1 s (interior_subset hs)
  · have hs {v : M → PairSpace} (hv : S.pairs.IsSmooth v) : S.pairs.IsSmooth fun x => χ' x • v x :=
      hv.smul h.contMDiff'
    obtain ⟨C, hC⟩ := MetricBundle.exists_orderSize_field_le (F := S.pairs) (F' := S.pairs)
      (Y := fun x => χ' x • ContinuousLinearMap.id ℝ PairSpace) (fun u hu => hs hu) hL m
    refine ⟨C, fun v hv => ?_⟩
    set V : ℝ × N.datum.Slice → PairSpace := fun p => χ p.1 • v (N.map p)
    set g := S.pairs.orderSize m v
    have h2 (p : ℝ × N.datum.Slice) : N.datum.spinc.pairs.orderSize m V p ≤
        C * N.map.source.indicator (L.indicator g ∘ N.map) p := by
      by_cases hp : p ∈ Z
      · have h3 : V =ᶠ[𝓝 p] (fun x => χ' x • v x) ∘ N.map := by
          filter_upwards [N.map.open_source.mem_nhds (hZ hp)] with q hq
          simp only [V, Function.comp_apply, h.apply_eq q hq]
        rw [indicator_of_mem (hZ hp), Function.comp_apply, indicator_of_mem (mem_image_of_mem _ hp),
          MetricBundle.orderSize_congr_of_eventuallyEq m h3,
          N.isIdentification_pairs.orderSize_comp m (hZ hp) ((hs hv).isSmoothAt _)]
        exact hC v hv _ (mem_image_of_mem _ hp)
      · rw [MetricBundle.orderSize_eq_zero_of_notMem_tsupport m fun h' =>
          hp (tsupport_smul_subset_left _ _ h')]
        exact zero_le
    have hg : AEStronglyMeasurable (L.indicator g) (T.volume.restrict N.map.target) :=
      (MetricBundle.measurable_orderSize m hv).aestronglyMeasurable.indicator hL.measurableSet
    refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul'
      (g := N.map.source.indicator (L.indicator g ∘ N.map)) (ae_of_all _ fun p => h2 p) 2).trans
        (mul_le_mul' le_rfl ?_)
    have h4 := h.toIsIdentification
    rw [eLpNorm_indicator_eq_eLpNorm_restrict N.map.open_source.measurableSet,
      ← eLpNorm_map_measure (by rwa [h4.map_restrict]) h4.aemeasurable, h4.map_restrict]
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_eq
      (eLpNorm_indicator_eq_eLpNorm_restrict hL.measurableSet)

end SpincBundle

/-- Paths on a slice as functions with values in a vector space. -/
private def pathValue {Y : Type*} (c : ℝ → Y → ℝ) (z : ℝ → MonopoleFloer.Field Y) (p : ℝ × Y) :
    ℝ × (Fin 3 → ℝ) × ℍ[ℝ] := (c p.1 p.2, (z p.1).1 p.2, (z p.1).2 p.2)

namespace SliceDatum

variable (D : SliceDatum)

/-- Derivatives of paths in square mean. -/
private theorem exists_sobolevSize_le (B : ℝ × (Fin 3 → ℝ) × ℍ[ℝ] →L[ℝ] PairSpace) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ (K : Set (ℝ × D.Slice)) c z,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) ∞ (pathValue c z) →
        sobolevSize (cylinderFrame D.frame) K m (fun p => B (pathValue c z p)) ≤
          C * eLpNorm (D.spinc.pairs.orderSize m (D.pathEquiv (c, z))) 2
            (D.metric.cylinder.volume.restrict K) := by
  obtain ⟨C, hC⟩ := D.exists_supSize_le_orderSize m
  refine ⟨5 ^ m * (‖B‖₊ * C), fun K c z h => (sobolevSize_le_eLpNorm K m _).trans ?_⟩
  rw [ENNReal.coe_mul, mul_assoc]
  refine mul_le_mul' ?_ (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (ae_of_all _ fun p => ?_) 2)
  · norm_num
  · refine (supSize_clm_le (isLocalFrameOn_cylinderFrame D.isLocalFrameOn) B h).trans ?_
    rw [ENNReal.coe_mul, mul_assoc]
    exact mul_le_mul' le_rfl (hC (c, z) h p)

/-- Covariant derivatives of the values of the equations in square mean. -/
private theorem exists_eLpNorm_targets_le (m : ℕ) : ∃ C : ℝ≥0, ∀ (K : Set (ℝ × D.Slice)) z,
    IsSmoothFamily z → eLpNorm (D.spinc.targets.orderSize m (D.pathEquiv (0, z))) 2
      (D.metric.cylinder.volume.restrict K) ≤
        C * sobolevSize (cylinderFrame D.frame) K m (slabField 0 z) := by
  obtain ⟨C, hC⟩ := D.exists_orderSize_targets_le m
  have he := isLocalFrameOn_cylinderFrame D.isLocalFrameOn
  set B : PairSpace →L[ℝ] ℝ × (Fin 3 → ℝ) × ℍ[ℝ] := .inr ℝ ℝ _ ∘L pairToField
  refine ⟨C * ‖B‖₊, fun K z hz => ?_⟩
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, PairSpace) ∞ (slabField 0 z) :=
    contMDiff_slabField contMDiff_const hz
  refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (ae_of_all _ fun p => ?_) 2).trans
    (mul_le_mul' le_rfl (eLpNorm_supSize_le he K m h1))
  refine (hC (0, z) (contMDiff_const.prodMk_space (hz.1.prodMk_space hz.2)) p).trans ?_
  rw [ENNReal.coe_mul, mul_assoc]
  exact mul_le_mul' le_rfl (supSize_clm_le he B h1)

end SliceDatum

namespace SpincBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T}

/-- **Pairs over a compact set of times of a neck** are smooth paths, which depend continuously on
the pairs in `L²_m`. -/
theorem Neck.exists_paths (N : S.Neck) {J : Set ℝ} (hJ : IsCompact J) (hJN : J ⊆ N.times) :
    ∃ (χ : ℝ → ℝ) (L : Set M), ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ t ∈ J, ∀ᶠ s in 𝓝 t, χ s = 1) ∧ IsCompact L ∧
      (∀ v, S.pairs.IsSmooth v → IsSmoothFamily fun t => χ t • N.slice v t) ∧
      ∀ m, ∃ C : ℝ≥0, ∀ v w, S.pairs.IsSmooth v → S.pairs.IsSmooth w →
        ∀ K : Set (ℝ × N.datum.Slice), sobolevSize (cylinderFrame N.datum.frame) K m
          (slabField 0 (fun t => χ t • N.slice v t) - slabField 0 fun t => χ t • N.slice w t) ≤
            C * eLpNorm (S.pairs.orderSize m fun x => v x - w x) 2 (T.volume.restrict L) := by
  set D := N.datum
  have he := D.isLocalFrameOn
  obtain ⟨χ, L, hχ, hχc, hχ1, hL, hVs, hVC⟩ := N.exists_cutoff hJ hJN
  let c (v : M → PairSpace) (t : ℝ) : D.Slice → ℝ := χ t • N.time v t
  let z (v : M → PairSpace) (t : ℝ) : MonopoleFloer.Field D.Slice := χ t • N.slice v t
  have hpath (v : M → PairSpace) : D.pathEquiv (c v, z v) = fun p => χ p.1 • v (N.map p) :=
    funext fun p => (toPath_smul _ _ _ _ _ _ _).trans (congrArg _ (N.toPath_time_slice v p))
  have hcz {v : M → PairSpace} (hv : S.pairs.IsSmooth v) :
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) ∞ (pathValue (c v) (z v)) :=
    SliceDatum.isSmooth_pathEquiv.1 ((hpath v).symm ▸ hVs v hv)
  refine ⟨χ, L, hχ, hχc, hχ1, hL, fun v hv => ⟨(contDiff_fst.comp contDiff_snd).comp_contMDiff
    (hcz hv), (contDiff_snd.comp contDiff_snd).comp_contMDiff (hcz hv)⟩, fun m => ?_⟩
  obtain ⟨C, hC⟩ := hVC m
  obtain ⟨C', hC'⟩ := D.exists_sobolevSize_le (fieldToPair ∘L .snd ℝ ℝ _) m
  refine ⟨C' * C, fun v w hv hw K => ?_⟩
  have h2 : D.pathEquiv (c v - c w, z v - z w) = fun q => χ q.1 • (v (N.map q) - w (N.map q)) :=
    funext fun q => by
      refine (D.pathEquiv_sub (c v, z v) (c w, z w) q).trans ?_
      rw [hpath, hpath, smul_sub]
  have h3 := hC' K (c v - c w) (z v - z w) ((hcz hv).sub (hcz hw))
  have h4 : slabField 0 (z v) - slabField 0 (z w) = fun q => (fieldToPair ∘L .snd ℝ ℝ _)
      (pathValue (c v - c w) (z v - z w) q) :=
    funext fun q => (map_sub fieldToPair (cylinderField (z v) q) (cylinderField (z w) q)).symm
  refine (congrArg _ h4).trans_le (h3.trans ?_)
  rw [ENNReal.coe_mul, mul_assoc, h2]
  exact mul_le_mul' le_rfl ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans
    (hC (fun x => v x - w x) (hv.sub hw)))

namespace NeckTerm

variable (N : S.NeckTerm) {K : Set M}

/-- The terms in `L²_m` of a compact set are bounded by paths on the slice. -/
private theorem exists_eLpNorm_sub_le (hK : IsCompact K) {J : Set ℝ} (hJ : IsCompact J)
    (hJK : ∀ p ∈ tsupport N.weight ×ˢ univ, N.map p ∈ K → p.1 ∈ J) (m : ℕ) : ∃ C : ℝ≥0,
      ∀ v w z z', S.pairs.IsSmooth v → S.pairs.IsSmooth w → IsSmoothFamily z → IsSmoothFamily z' →
        (∀ t ∈ J, ∀ᶠ s in 𝓝 t, N.weight s • N.datum.perturbation (N.slice v s) = z s ∧
          N.weight s • N.datum.perturbation (N.slice w s) = z' s) →
        eLpNorm (S.targets.orderSize m fun x => N.term N.weight v x - N.term N.weight w x) 2
          (T.volume.restrict K) ≤ C * sobolevSize (cylinderFrame N.datum.frame) (J ×ˢ univ) m
            (slabField 0 z - slabField 0 z') := by
  set D := N.datum
  obtain ⟨C, hC⟩ := D.exists_eLpNorm_targets_le m
  refine ⟨C, fun v w z z' hv hw hz hz' h => ?_⟩
  set Δ : M → PairSpace := fun x => N.term N.weight v x - N.term N.weight w x
  have hΔ : S.targets.IsSmooth Δ := (N.isSmooth_term hv).sub (N.isSmooth_term hw)
  set g := S.targets.orderSize m Δ
  have hz₀ : IsSmoothFamily (z - z') := ⟨hz.1.sub hz'.1, hz.2.sub hz'.2⟩
  set f := D.spinc.targets.orderSize m (D.pathEquiv (0, z - z'))
  have h0 {x : M} (hx : x ∉ N.support) : g x = 0 :=
    MetricBundle.orderSize_eq_zero_of_notMem_tsupport m fun h' => hx <| closure_minimal
      (Function.support_subset_iff'.2 fun y hy => by simp only [Δ, N.term_eq_zero _ hy, sub_self])
        N.isClosed_image h'
  have h1 (p : ℝ × D.Slice) (hp : p ∈ N.map.source) :
      K.indicator g (N.map p) ≤ (J ×ˢ univ).indicator f p := by
    by_cases hpK : N.map p ∈ K ∩ N.support
    · obtain ⟨q, hq, hqp⟩ := hpK.2
      obtain rfl : q = p := N.map.injOn (N.mem_source hq) hp hqp
      have hqJ := hJK q hq hpK.1
      rw [indicator_of_mem hpK.1, indicator_of_mem (mk_mem_prod hqJ (mem_univ _))]
      refine (N.isIdentification_targets.orderSize_comp m hp (hΔ.isSmoothAt _)).symm.trans_le
        (MetricBundle.orderSize_congr_of_eventuallyEq m ?_).le
      filter_upwards [N.map.open_source.mem_nhds hp,
        (continuousAt_fst (p := q)).eventually (h q.1 hqJ)] with r hr hr'
      have h2 := (N.term_map N.weight v hr).trans (D.pathEquiv_congr (b := (0, z)) rfl hr'.1)
      have h3 := (N.term_map N.weight w hr).trans (D.pathEquiv_congr (b := (0, z')) rfl hr'.2)
      refine (congrArg₂ (· - ·) h2 h3).trans ((D.pathEquiv_sub (0, z) (0, z') r).symm.trans ?_)
      rw [Prod.mk_sub_mk, sub_zero]
    · rw [indicator_apply_eq_zero.2 fun hx => h0 fun hx' => hpK ⟨hx, hx'⟩]
      exact zero_le
  have h2 := N.isIdentification_plus.toIsIdentification
  have h3 : slabField 0 (z - z') = slabField 0 z - slabField 0 z' :=
    funext fun q => map_sub fieldToPair (cylinderField z q) (cylinderField z' q)
  calc eLpNorm g 2 (T.volume.restrict K)
      = eLpNorm (K.indicator g) 2 (T.volume.restrict N.map.target) := by
        rw [← eLpNorm_indicator_eq_eLpNorm_restrict hK.measurableSet]
        refine (eLpNorm_restrict_eq_of_support_subset fun x hx => by_contra fun hx' => hx ?_).symm
        refine indicator_apply_eq_zero.2 fun _ => h0 fun h' => hx' ?_
        obtain ⟨p, hp, rfl⟩ := h'
        exact N.map.map_source (N.mem_source hp)
    _ = eLpNorm (K.indicator g ∘ N.map) 2 (D.metric.cylinder.volume.restrict N.map.source) := by
        rw [← h2.map_restrict, eLpNorm_map_measure ?_ h2.aemeasurable]
        exact ((MetricBundle.measurable_orderSize m hΔ).indicator
          hK.measurableSet).aestronglyMeasurable
    _ ≤ eLpNorm ((J ×ˢ univ).indicator f) 2 D.metric.cylinder.volume :=
        (eLpNorm_mono_enorm_ae (ae_restrict_of_forall_mem N.map.open_source.measurableSet
          h1)).trans (eLpNorm_mono_measure _ Measure.restrict_le_self)
    _ ≤ C * sobolevSize (cylinderFrame D.frame) (J ×ˢ univ) m (slabField 0 (z - z')) := by
        rw [eLpNorm_indicator_eq_eLpNorm_restrict (hJ.measurableSet.prod MeasurableSet.univ)]
        exact hC _ _ hz₀
    _ = _ := by rw [h3]

/-- **The terms of a Cauchy sequence** in `L²_m` of a compact set are a Cauchy sequence in `L²_m` of
a smaller one, if `m` is at least one. -/
theorem exists_tendsto_eLpNorm_sub (hK : IsCompact K) : ∃ L, IsCompact L ∧ ∀ m, 1 ≤ m →
    ∀ v : ℕ → M → PairSpace, (∀ a, S.pairs.IsSmooth (v a)) →
      Tendsto (fun p : ℕ × ℕ => eLpNorm (S.pairs.orderSize m fun x => v p.1 x - v p.2 x) 2
        (T.volume.restrict L)) atTop (𝓝 0) →
      Tendsto (fun p : ℕ × ℕ => eLpNorm (S.targets.orderSize m fun x =>
        N.term N.weight (v p.1) x - N.term N.weight (v p.2) x) 2 (T.volume.restrict K))
          atTop (𝓝 0) := by
  set D := N.datum
  have he := D.isLocalFrameOn
  have hsub : N.support ⊆ N.map.target := by
    rintro _ ⟨p, hp, rfl⟩
    exact N.map.map_source (N.mem_source hp)
  -- the times at which the perturbation acts on `K`
  set J := (fun x => (N.map.symm x).1) '' (K ∩ N.support)
  have hJ : IsCompact J := (hK.inter_right N.isClosed_image).image_of_continuousOn
    (continuous_fst.comp_continuousOn (N.map.continuousOn_symm.mono
      (inter_subset_right.trans hsub)))
  have hJN : J ⊆ N.times := by
    rintro _ ⟨_, ⟨-, p, hp, rfl⟩, rfl⟩
    simp only [N.map.left_inv (N.mem_source hp)]
    exact N.tsupport_weight_subset hp.1
  have hJK (p) (hp : p ∈ tsupport N.weight ×ˢ univ) (h : N.map p ∈ K) : p.1 ∈ J :=
    ⟨N.map p, ⟨h, mem_image_of_mem _ hp⟩, congrArg Prod.fst (N.map.left_inv (N.mem_source hp))⟩
  obtain ⟨χ, L, hχ, hχc, hχ1, hL, hz, hC⟩ := N.exists_paths hJ hJN
  refine ⟨L, hL, fun m hm v hv h => ?_⟩
  -- the perturbation with the weight as a tame family
  set β : ℝ → ℝ := fun t => χ t * N.weight t
  have hβ : ContDiff ℝ ∞ β := hχ.mul N.contDiff_weight
  have hβc : HasCompactSupport β := hχc.mul_right
  have hp : IsTameFamily he D.field ⊤ fun _ t x => β t • D.perturbation x := by
    refine (isTameFamily_const he D.contMDiff_field D.field_ne_zero D.isTame).smul
      D.contMDiff_field D.field_ne_zero (fun _ => hβ) (fun k => ?_) (β₀ := β) fun k => ?_
    · obtain ⟨B, hB⟩ := (hβ.continuous_iteratedFDeriv (m := k)
        (by exact_mod_cast le_top)).bounded_above_of_compact_support (hβc.iteratedFDeriv k)
      exact ⟨B, fun _ t => by simpa [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hB t⟩
    · exact fun u hu t => ⟨univ, univ_mem, .of_forall fun _ _ _ => refl_mem_uniformity hu⟩
  obtain ⟨R, hR⟩ := hJ.isBounded.subset_ball 0
  rw [Real.ball_eq_Ioo] at hR
  obtain ⟨C, hC⟩ := hC m
  obtain ⟨C', hC'⟩ := N.exists_eLpNorm_sub_le hK hJ hJK m
  have h1 := hp.tendsto_sobolevSize he hm le_top tendsto_id (fun a => hz _ (hv a)) (fun K' _ _ =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.coe_ne_top (r := C))))
      (fun _ => zero_le) fun p => hC _ _ (hv p.1) (hv p.2) K') (hJ.prod isCompact_univ)
        (prod_mono hR subset_rfl)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ENNReal.Tendsto.const_mul h1 (Or.inr (ENNReal.coe_ne_top (r := C'))))
    (fun _ => zero_le) fun p => hC' _ _ _ _ (hv p.1) (hv p.2) (hp.smooth 0 _ (hz _ (hv _)))
      (hp.smooth 0 _ (hz _ (hv _))) fun t ht => ?_
  filter_upwards [hχ1 t ht] with s hs
  simp only [β, hs, one_smul, one_mul]
  exact ⟨rfl, rfl⟩

end NeckTerm

end SpincBundle

end FurtherProofs.MonopoleKnot
