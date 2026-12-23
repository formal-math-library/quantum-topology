/-
Fields of linear maps between bundles over orbifolds act on sections of class `L²_1`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.JetMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Restrict
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.Jets

/-!
# Fields of linear maps on sections of class `L²_1` over orbifolds

Let `Y` be a field of linear maps between the fibres of two metric bundles over one orbifold, for
two Riemannian metrics.  If it carries smooth sections to smooth sections and bounds them and their
covariant derivatives, then it acts on the sections of class `L²_1`.  At a singular point the
sections over the orbifold do not see the field, so the condition is one on the sections over the
manifold.

## Main definitions

* `FurtherProofs.Orbifold.MetricBundle.IsJetField F F' Y C`: such fields, with the bound `C`.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.isJetField_iff_cover`: these are the fields which act on
  the sections of class `L²_1` over the manifold.
* `FurtherProofs.Orbifold.MetricBundle.IsJetField.exists_jetMap`: the map of the spaces.
* `FurtherProofs.Orbifold.MetricBundle.IsJetField.exists_jetEquiv`: isomorphisms.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

section Measure

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X} {C : ℝ≥0}
  {V V' W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup V'] [NormedAddCommGroup W]

/-- Functions bounded by square integrable ones for another measure. -/
private theorem eLpNorm_le_of_le (hν : ν ≤ (C : ℝ≥0∞) • μ) (hC : 1 ≤ C) {g : X → W}
    (f : Lp V 2 μ) (f' : Lp V' 2 μ) (h : ∀ᵐ x ∂ν, ‖g x‖ ≤ C * (‖f x‖ + ‖f' x‖)) :
    eLpNorm g 2 ν ≤ ENNReal.ofReal (C ^ 2 * (‖f‖ + ‖f'‖)) := by
  have h1 : ∀ᵐ x ∂ν, ‖g x‖ ≤ C * ‖‖f x‖ + ‖f' x‖‖ := h.mono fun x hx => by
    rwa [Real.norm_of_nonneg (by positivity)]
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul h1 2).trans ?_
  refine (mul_le_mul_right (PropertyP.eLpNorm_le_mul_of_le_smul hν hC one_le_two _) _).trans ?_
  have h2 : eLpNorm (fun x => ‖f x‖ + ‖f' x‖) 2 μ ≤ ENNReal.ofReal (‖f‖ + ‖f'‖) := by
    refine (eLpNorm_add_le (Lp.aestronglyMeasurable f).norm (Lp.aestronglyMeasurable f').norm
      one_le_two).trans ?_
    rw [eLpNorm_norm, eLpNorm_norm, ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
      Lp.norm_def, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f),
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f')]
  refine (mul_le_mul_right (mul_le_mul_right h2 _) _).trans_eq ?_
  rw [ENNReal.ofReal_coe_nnreal, ← mul_assoc, ENNReal.ofReal_mul (by positivity), pow_two,
    ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]

end Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] {n : ℕ}
  {T T' : MetricFrame I M n}

/-- The volume of one metric is bounded by a multiple of that of another one if this is so on the
manifold over the orbifold. -/
theorem MetricFrame.volume_le_iff_cover [I.Boundaryless] {c : ℝ≥0∞} :
    T'.volume ≤ c • T.volume ↔ T'.cover.volume ≤ c • T.cover.volume := by
  refine ⟨fun h => Measure.le_iff.2 fun s hs => ?_, fun h => ?_⟩
  · have h1 : Measurable (s.indicator (1 : Cover I M → ℝ≥0∞)) := measurable_one.indicator hs
    rw [Measure.smul_apply, smul_eq_mul, ← lintegral_indicator_one hs,
      ← lintegral_indicator_one hs, T'.lintegral_cover h1, T.lintegral_cover h1, ← smul_eq_mul,
      ← lintegral_smul_measure]
    exact lintegral_mono' h le_rfl
  · rw [MetricFrame.volume, MetricFrame.volume, ← Measure.map_smul, ← Measure.restrict_smul]
    exact Measure.map_mono (Measure.restrict_mono_measure h _) continuous_proj.measurable

namespace MetricBundle

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T' W} {Y : M → V →L[ℝ] W} {C : ℝ≥0} {w : M → V}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- The size of the covariant derivative of a section of a subbundle. -/
theorem norm_gradient_restrict [FiniteDimensional ℝ V] {V₀ : Submodule ℝ V} (h : F.IsInvariant V₀)
    (w : M → V₀) (x : M) : ‖(restrict h).gradient w x‖ = ‖F.gradient (fun y => (w y : V)) x‖ :=
  InstantonKnot.MetricBundle.norm_gradient_restrict h (w ∘ proj) (lift x)

/-- The field `Y` of linear maps carries smooth sections of `F` over the manifold to smooth sections
of `F'` and bounds them and their covariant derivatives, with the constant `C`. -/
structure IsJetField (F : MetricBundle T V) (F' : MetricBundle T' W) (Y : M → V →L[ℝ] W)
    (C : ℝ≥0) : Prop where
  volume_le : T'.volume ≤ (C : ℝ≥0∞) • T.volume
  one_le : 1 ≤ C
  isSmooth_cover {u : Cover I M → V} : F.cover.IsSmooth u →
    F'.cover.IsSmooth fun y => Y (proj y) (u y)
  norm_le (x : M) : ‖Y x‖ ≤ C
  norm_gradient_cover_le {u : Cover I M → V} (y : Cover I M) : F.cover.IsSmooth u →
    ‖F'.cover.gradient (fun z => Y (proj z) (u z)) y‖ ≤ C * (‖F.cover.gradient u y‖ + ‖u y‖)

/-- **The fields which act on the sections of class `L²_1` over the manifold.** -/
theorem isJetField_iff_cover [I.Boundaryless] : IsJetField F F' Y C ↔
    InstantonKnot.MetricBundle.IsJetField F.cover F'.cover (fun y => Y (proj y)) C :=
  ⟨fun h => ⟨MetricFrame.volume_le_iff_cover.1 h.volume_le, h.one_le, h.isSmooth_cover,
    fun y => h.norm_le (proj y), h.norm_gradient_cover_le⟩,
    fun h => ⟨MetricFrame.volume_le_iff_cover.2 h.volume_le, h.one_le, h.isSmooth,
      fun x => by simpa only [proj_lift] using h.norm_le (lift x), h.norm_gradient_le⟩⟩

namespace IsJetField

variable (hY : IsJetField F F' Y C)
include hY

/-- Smooth sections over the orbifold go to such sections. -/
theorem isSmooth {u : M → V} (hu : F.IsSmooth u) : F'.IsSmooth fun x => Y x (u x) :=
  hY.isSmooth_cover hu

theorem norm_gradient_le {u : M → V} (x : M) (hu : F.IsSmooth u) :
    ‖F'.gradient (fun y => Y y (u y)) x‖ ≤ C * (‖F.gradient u x‖ + ‖u x‖) := by
  have h := hY.norm_gradient_cover_le (lift x) hu
  rwa [Function.comp_apply, proj_lift] at h

/-- The volumes have the same null sets. -/
theorem absolutelyContinuous : T'.volume ≪ T.volume :=
  Measure.absolutelyContinuous_of_le_smul hY.volume_le

theorem mono [I.Boundaryless] {C' : ℝ≥0} (hC : C ≤ C') : IsJetField F F' Y C' :=
  isJetField_iff_cover.2 ((isJetField_iff_cover.1 hY).mono hC)

/-- Fields of linear maps on subbundles. -/
theorem restrict [I.Boundaryless] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {V₀ : Submodule ℝ V} {W₀ : Submodule ℝ W} (hV₀ : F.IsInvariant V₀) (hW₀ : F'.IsInvariant W₀)
    (h : ∀ x, ∀ p ∈ V₀, Y x p ∈ W₀) : IsJetField (MetricBundle.restrict hV₀)
      (MetricBundle.restrict hW₀) (fun x => (Y x).restrict (h x)) C :=
  isJetField_iff_cover.2 ((isJetField_iff_cover.1 hY).restrict hV₀ hW₀ fun y => h (proj y))

/-- The image of a smooth section of class `L²_1`. -/
private theorem eLpNorm_le {J : JetSpace T V} (hJ : F.IsJet J w) :
    eLpNorm (fun x => Y x (w x)) 2 T'.volume ≤ ENNReal.ofReal (C ^ 2 * (‖J.fst‖ + ‖J.snd‖)) ∧
      eLpNorm (F'.gradient fun x => Y x (w x)) 2 T'.volume ≤
        ENNReal.ofReal (C ^ 2 * (‖J.fst‖ + ‖J.snd‖)) := by
  constructor
  · refine eLpNorm_le_of_le hY.volume_le hY.one_le J.fst J.snd ?_
    filter_upwards [hY.absolutelyContinuous.ae_le hJ.fst_ae_eq] with x hx
    rw [hx]
    exact ((Y x).le_of_opNorm_le (hY.norm_le x) _).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) C.coe_nonneg)
  · refine eLpNorm_le_of_le hY.volume_le hY.one_le J.fst J.snd ?_
    filter_upwards [hY.absolutelyContinuous.ae_le hJ.fst_ae_eq,
      hY.absolutelyContinuous.ae_le hJ.snd_ae_eq] with x h1 h2
    rw [h1, h2, add_comm]
    exact hY.norm_gradient_le x hJ.isSmooth

private theorem norm_le_of_isJet {J : JetSpace T V} {K : JetSpace T' W} (hJ : F.IsJet J w)
    (hK : F'.IsJet K fun x => Y x (w x)) : ‖K‖ ≤ 4 * C ^ 2 * ‖J‖ := by
  have h1 : C ^ 2 * (‖J.fst‖ + ‖J.snd‖) ≤ 2 * C ^ 2 * ‖J‖ := by
    nlinarith [WithLp.norm_fst_le (x := J), WithLp.norm_snd_le (x := J), sq_nonneg (C : ℝ)]
  have h2 : ‖K.fst‖ ≤ 2 * C ^ 2 * ‖J‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae hK.fst_ae_eq]
    exact (ENNReal.toReal_le_of_le_ofReal (by positivity) (hY.eLpNorm_le hJ).1).trans h1
  have h3 : ‖K.snd‖ ≤ 2 * C ^ 2 * ‖J‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae hK.snd_ae_eq]
    exact (ENNReal.toReal_le_of_le_ofReal (by positivity) (hY.eLpNorm_le hJ).2).trans h1
  have h4 : ‖K‖ ^ 2 = ‖K.fst‖ ^ 2 + ‖K.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 K
  refine le_trans (b := ‖K.fst‖ + ‖K.snd‖) ?_ (by linarith)
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  nlinarith [norm_nonneg K.fst, norm_nonneg K.snd]

omit hY in
/-- The smooth sections with compact support. -/
private def testSections (F : MetricBundle T V) [FiniteDimensional ℝ V] : Submodule ℝ (M → V) where
  carrier := {w | HasCompactSupport w ∧ F.IsSmooth w}
  add_mem' h h' := ⟨h.1.add h'.1, h.2.add h'.2⟩
  zero_mem' := ⟨HasCompactSupport.zero, isSmooth_zero⟩
  smul_mem' c _ h := ⟨h.1.smul_left (f := fun _ => c), h.2.const_smul c⟩

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [I.Boundaryless] [T2Space M]

/-- **The map of the spaces of sections of class `L²_1`** of a field of linear maps. -/
theorem exists_jetMap : ∃ Φ : F.jets →L[ℝ] F'.jets,
    (∀ J, ‖Φ J‖ ≤ 4 * C ^ 2 * ‖J‖) ∧
    (∀ (J : F.jets) (w : M → V), F.IsJet J.1 w → F'.IsJet (Φ J).1 fun x => Y x (w x)) ∧
    ∀ J, F'.jetValue (Φ J) =ᵐ[T'.volume] fun x => Y x (F.jetValue J x) := by
  have hc {w : M → V} (hw : HasCompactSupport w) : HasCompactSupport fun x => Y x (w x) :=
    hw.mono fun x hx h => hx ((congrArg (Y x) h).trans (map_zero _))
  choose e he using fun w : testSections F => w.2.2.exists_isJet w.2.1
  choose f hf using fun w : testSections F => (hY.isSmooth w.2.2).exists_isJet (hc w.2.1)
  let e' : testSections F →ₗ[ℝ] F.jets :=
    { toFun := e
      map_add' := fun w v => Subtype.ext ((he (w + v)).eq ((he w).add (he v)))
      map_smul' := fun c w => Subtype.ext ((he (c • w)).eq ((he w).smul c)) }
  let f' : testSections F →ₗ[ℝ] F'.jets :=
    { toFun := f
      map_add' := fun w v => Subtype.ext ((hf (w + v)).eq
        ((funext fun x => map_add (Y x) (w.1 x) (v.1 x)) ▸ (hf w).add (hf v)))
      map_smul' := fun c w => Subtype.ext ((hf (c • w)).eq
        ((funext fun x => map_smul (Y x) c (w.1 x)) ▸ (hf w).smul c)) }
  have hd : DenseRange e' := fun J => jets_induction (P := fun J => J ∈ closure (range e'))
    isClosed_closure (fun J w hw hJ => subset_closure
      ⟨⟨w, hw, hJ.isSmooth⟩, Subtype.ext ((he _).eq hJ)⟩) J
  have hn (w : testSections F) : ‖f' w‖ ≤ 4 * C ^ 2 * ‖e' w‖ := hY.norm_le_of_isJet (he w) (hf w)
  set Φ := f'.extendOfNorm e'
  have hΦ (w : testSections F) : Φ (e w) = f w := LinearMap.extendOfNorm_eq hd ⟨_, hn⟩ w
  have hΦn (J : F.jets) : ‖Φ J‖ ≤ 4 * C ^ 2 * ‖J‖ :=
    LinearMap.norm_extendOfNorm_apply_le hd _ hn J
  refine ⟨Φ, hΦn, fun J w hJ => ?_, fun J => ?_⟩
  · have h1 := hY.isSmooth hJ.isSmooth
    obtain ⟨K, hK⟩ : ∃ K, F'.IsJet K fun x => Y x (w x) := by
      have h2 : MemLp (fun x => Y x (w x)) 2 T'.volume :=
        ⟨h1.stronglyMeasurable.aestronglyMeasurable,
          (hY.eLpNorm_le hJ).1.trans_lt ENNReal.ofReal_lt_top⟩
      have h3 : MemLp (F'.gradient fun x => Y x (w x)) 2 T'.volume :=
        ⟨h1.stronglyMeasurable_gradient.aestronglyMeasurable,
          (hY.eLpNorm_le hJ).2.trans_lt ENNReal.ofReal_lt_top⟩
      exact ⟨WithLp.toLp 2 (h2.toLp _, h3.toLp _), h1, h2.coeFn_toLp, h3.coeFn_toLp⟩
    suffices h : K = (Φ J).1 from h ▸ hK
    refine sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
    obtain ⟨v, hv⟩ := hd.exists_dist_lt J (ε := ε / (8 * C ^ 2 + 1)) (by positivity)
    have h2 : ‖K - (f v).1‖ ≤ 4 * C ^ 2 * ‖J - e v‖ :=
      hY.norm_le_of_isJet (hJ.sub (he v))
        ((funext fun x => (map_sub (Y x) (w x) (v.1 x)).symm) ▸ hK.sub (hf v))
    have h3 : ‖f v - Φ J‖ ≤ 4 * C ^ 2 * ‖J - e v‖ := by
      rw [← hΦ, ← map_sub, ← norm_neg, ← map_neg, neg_sub]
      exact hΦn _
    have h4 : ‖J - e v‖ * (8 * C ^ 2 + 1) < ε := by
      rwa [dist_eq_norm, lt_div_iff₀ (by positivity)] at hv
    have h5 := (norm_sub_le_norm_sub_add_norm_sub K (f v).1 (Φ J).1).trans
      (add_le_add h2 (h3 : ‖(f v).1 - (Φ J).1‖ ≤ _))
    nlinarith [norm_nonneg (J - e v)]
  · obtain ⟨K, hK, hlim⟩ := mem_closure_iff_seq_limit.1 (hd J)
    choose v hv using hK
    have h1 : Tendsto (fun m => F.jetValue (e (v m))) atTop (𝓝 (F.jetValue J)) :=
      ((F.jetValue.continuous.tendsto J).comp hlim).congr fun m => congrArg F.jetValue (hv m).symm
    have h2 : Tendsto (fun m => F'.jetValue (f (v m))) atTop (𝓝 (F'.jetValue (Φ J))) :=
      (((F'.jetValue ∘L Φ).continuous.tendsto J).comp hlim).congr fun m =>
        congrArg F'.jetValue ((congrArg Φ (hv m).symm).trans (hΦ (v m)))
    obtain ⟨a, ha, h3⟩ := (tendstoInMeasure_of_tendsto_Lp h1).exists_seq_tendsto_ae
    obtain ⟨b, hb, h4⟩ := (tendstoInMeasure_of_tendsto_Lp
      (h2.comp ha.tendsto_atTop)).exists_seq_tendsto_ae
    filter_upwards [hY.absolutelyContinuous.ae_le h3, h4,
      hY.absolutelyContinuous.ae_le (ae_all_iff.2 fun m => (he (v m)).fst_ae_eq),
      ae_all_iff.2 fun m => (hf (v m)).fst_ae_eq] with x h5 h6 h7 h8
    refine tendsto_nhds_unique h6 ((((Y x).continuous.tendsto _).comp
      (h5.comp hb.tendsto_atTop)).congr fun m => ?_)
    exact (congrArg (Y x) (h7 _)).trans (h8 _).symm

/-- **Isomorphisms of the spaces of sections of class `L²_1`.** -/
theorem exists_jetEquiv {Z : M → W →L[ℝ] V} {C' : ℝ≥0} (hZ : IsJetField F' F Z C')
    (h : ∀ x p, Z x (Y x p) = p) (h' : ∀ x p, Y x (Z x p) = p) : ∃ Φ : F.jets ≃L[ℝ] F'.jets,
      (∀ J, ‖Φ J‖ ≤ 4 * C ^ 2 * ‖J‖) ∧ (∀ J, ‖Φ.symm J‖ ≤ 4 * C' ^ 2 * ‖J‖) ∧
      (∀ (J : F.jets) (w : M → V), F.IsJet J.1 w → F'.IsJet (Φ J).1 fun x => Y x (w x)) ∧
      (∀ (J : F'.jets) (w : M → W), F'.IsJet J.1 w → F.IsJet (Φ.symm J).1 fun x => Z x (w x)) ∧
      ∀ J, F'.jetValue (Φ J) =ᵐ[T'.volume] fun x => Y x (F.jetValue J x) := by
  obtain ⟨Φ, h1, h2, h3⟩ := hY.exists_jetMap
  obtain ⟨Ψ, h4, h5, -⟩ := hZ.exists_jetMap
  refine ⟨.equivOfInverse Φ Ψ (fun J => ?_) fun J => ?_, h1, h4, h2, h5, h3⟩
  · refine jets_induction (P := fun J => Ψ (Φ J) = J)
      (isClosed_eq (Ψ.continuous.comp Φ.continuous) continuous_id) (fun J w _ hJ => ?_) J
    exact Subtype.ext (((funext fun x => h x (w x)) ▸ h5 _ _ (h2 _ _ hJ)).eq hJ)
  · refine jets_induction (P := fun J => Φ (Ψ J) = J)
      (isClosed_eq (Φ.continuous.comp Ψ.continuous) continuous_id) (fun J w _ hJ => ?_) J
    exact Subtype.ext (((funext fun x => h' x (w x)) ▸ h2 _ _ (h5 _ _ hJ)).eq hJ)

end IsJetField

end MetricBundle

end FurtherProofs.Orbifold
