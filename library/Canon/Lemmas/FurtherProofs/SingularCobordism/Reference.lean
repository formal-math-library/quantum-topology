/-
The connection over a cobordism between given connections of its ends, over the orbifold.
-/
import Canon.InstantonFloer.CobordismOperator
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.FarGauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Carried
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Below
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ExtendSection
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationValues
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.Series
import Canon.Lemmas.FurtherProofs.SingularCobordism.Extension
import Canon.Lemmas.FurtherProofs.SingularCobordism.Slices
import Canon.Lemmas.FurtherProofs.SingularForms.Volume

/-!
# The connection between given connections of the ends of a cobordism

Singular connections of the two links at the ends of a cobordism are joined by a singular connection
over the cobordism, with smooth functions of the time.  It is a connection over the orbifold of the
cobordism: on an end it is a function of the time times a smooth form of the slice, so its
derivatives are bounded also near the time where the end begins.

## Main results

* `FurtherProofs.Orbifold.IsCobordism.exists_isField_between`,
  `FurtherProofs.Orbifold.IsCobordism.exists_isConnection_reference`: the connection.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set SingularInstanton Filter
open FurtherProofs.InstantonKnot (IsSmoothOver component readPath)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- A form of the slice of an end, from the time `c` on. -/
private def endPath (ε c : ℝ) (θ : Form) : PairPath := fun t =>
  (0, Real.smoothTransition (ε * (t - c)) • θ)

private theorem readPath_endPath {X : Type*} {R : Gram4} {r : X → ℝ × ℍ[ℝ]} {ε c : ℝ} {θ : Form}
    {x : X} (hx : ε * ((r x).1 - c) ≤ 0) : readPath R r (endPath ε c θ) x = 0 := by
  refine PiLp.ext fun μ => ?_
  change ∑ ν, R (r x).1 (r x).2 μ ν • component (endPath ε c θ) ν (r x).1 (r x).2 = 0
  refine Finset.sum_eq_zero fun ν _ => Fin.cases (smul_zero _) (fun a => ?_) ν
  simp [component, endPath, Real.smoothTransition.zero_of_nonpos hx]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 4}
  {F : QuaternionBundle T} {V : ℝ → Set ℍ[ℝ]} {G R : Gram4} {A₀ : PairPath} {r : X → ℝ × ℍ[ℝ]}

private theorem isOpen_mem (h : IsCobordism V G A₀ R F r) :
    IsOpen {x : X | (r x).2 ∈ V (r x).1} := by
  convert h.isReading.isOpen.preimage h.continuous using 1
  ext y
  simp [h.norm_eq_one]

/-- The time is not constant. -/
private theorem frequently_ne (h : IsCobordism V G A₀ R F r) {x : X} (hx : (r x).2 ∈ V (r x).1)
    (c : ℝ) : ∃ᶠ z in 𝓝 x, (r z).1 ≠ c := by
  intro h0
  have hx' : ((r ∘ proj) (lift x : Cover I X)).2 ∈ V ((r ∘ proj) (lift x : Cover I X)).1 := by
    rwa [Function.comp_apply, proj_lift]
  have h1 : (fun y : Cover I X => ((r ∘ proj) y).1) =ᶠ[𝓝 (lift x)] fun _ => c := by
    have h2 := (continuous_proj (I := I) (X := X)).continuousAt (x := lift x)
    rw [ContinuousAt, proj_lift] at h2
    filter_upwards [h2.eventually h0] with y hy using not_not.1 hy
  have h2 := (h.isReading.contMDiff.mdifferentiable (by simp) (lift x)).hasMFDerivAt
  have h3 : HasMFDerivAt I 𝓘(ℝ, ℝ) (fun y : Cover I X => ((r ∘ proj) y).1) (lift x) _ :=
    (ContinuousLinearMap.fst ℝ ℝ ℍ[ℝ]).hasFDerivAt.hasMFDerivAt.comp (lift x) h2
  have h4 := hasMFDerivAt_unique h3 ((hasMFDerivAt_const c (lift x)).congr_of_eventuallyEq h1)
  have h5 := congrArg Prod.fst (h.isReading.mfderiv_frame 0 hx')
  have h6 := (h5.symm.trans (congrArg (fun L : TangentSpace I (lift x : Cover I X) →L[ℝ] ℝ =>
    L (T.cover.frame 0 (lift x))) h4) :)
  refine (h.isReading.det_pos hx').ne' (Matrix.det_eq_zero_of_row_eq_zero 0 fun μ => ?_)
  exact Fin.cases h6 (fun a => h.isReading.apply_zero_succ a hx') μ

section End

variable {κ : Type*} {N : κ → SliceDatum (𝓡 3)} {ς : κ → ℝ} {W : F.Ends N ς} {k : κ} {V' : Set ℍ[ℝ]}
  {G' R' : Gram} {M θ : Form} {r' : (N k).Slice → ℍ[ℝ]} {c : ℝ}

variable (N ς k V' R' M θ r') in
/-- The form over the cylinder. -/
private def endForm (p : ℝ × (N k).Slice) : FormSpace :=
  Real.smoothTransition (ς k * p.1) • liftForm (toForm V' R' r' (N k).bundle (θ - M) p.2)

private theorem isConnection_endForm [CompactSpace (Cover (𝓡 3) (N k).Slice)]
    (h' : IsSphere V' G' M R' (N k).bundle r') (hθ : θ ∈ configurationSpace V' G' M) :
    (N k).bundle.cylinder.IsConnection (endForm N ς k V' R' M θ r') := by
  have hb := h'.isConnection_toForm hθ
  refine ⟨.smul ?_ (MetricBundle.isSmooth_forms_cylinder_iff.2 ⟨MetricBundle.isSmooth_zero,
    hb.path.isSmooth⟩), fun p i => ?_⟩
  · exact (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).contMDiff.comp
      contMDiff_fst
  · refine Fin.cases ?_ (fun i => ?_) i
    · simp [endForm, InstantonKnot.liftForm]
    · simp [endForm, InstantonKnot.liftForm, hb.2 p.2 i]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem readPath_map (hk : W.IsReadAt k V R r V' R' r' c) {p : ℝ × (N k).Slice}
    (hp : 0 < ς k * p.1) (hx : r' p.2 ∈ V') :
    readPath R r (endPath (ς k) c (θ - M)) ((W.endAt k).map p) = endForm N ς k V' R' M θ r' p := by
  rw [hk.readPath_map hp hx, endForm, toForm_apply _ hx]
  refine PiLp.ext (Fin.cases ?_ fun i => ?_)
  · simp [endPath, InstantonKnot.liftForm]
  · simp [endPath, InstantonKnot.liftForm, InstantonKnot.readForm, Finset.smul_sum,
      smul_comm (R' _ _ _)]

variable (h : IsCobordism V G A₀ R F r) (hk : W.IsReadAt k V R r V' R' r' c)
include h hk

/-- The complement at the beginning of an end lies in that of the slice. -/
private theorem mem_of_mem {t : ℝ} {q : ℍ[ℝ]} (hq : q ∈ V t) (ht : 0 ≤ ς k * (t - c)) :
    q ∈ V' := by
  obtain ⟨x, hx⟩ := h.mem_range hq
  have hq1 : ‖q‖ = 1 := (congrArg (fun p => ‖p.2‖) hx).symm.trans (h.norm_eq_one x)
  have h1 : Continuous fun s : ℝ => (t + ς k * s, q) := by fun_prop
  have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), q ∈ V (t + ς k * s) := by
    filter_upwards [(h.isReading.isOpen.preimage h1).mem_nhds (by simpa [hq1] using hq)] with s hs
    simpa [hq1] using hs
  obtain ⟨s, hs, hs0⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have h3 : 0 < ς k * (t + ς k * s - c) := by
    rw [show ς k * (t + ς k * s - c) = ς k * (t - c) + ς k * ς k * s by ring, W.sign_mul_self k]
    linarith [show 0 < s from hs0]
  rwa [show t + ς k * s = t + ς k * s - c + c by ring, hk.slice_eq _ h3] at hs

variable (h' : IsSphere V' G' M R' (N k).bundle r') (hθ : θ ∈ configurationSpace V' G' M)
include h' hθ

private theorem isSmoothOver_endPath (μ : Fin 4) :
    IsSmoothOver V (component (endPath (ς k) c (θ - M)) μ) := by
  refine fun q hq => ContDiffAt.contDiffWithinAt (Fin.cases contDiffAt_const (fun a => ?_) μ)
  change ContDiffAt ℝ ∞ (fun q : ℝ × ℍ[ℝ] =>
    Real.smoothTransition (ς k * (q.1 - c)) • (θ - M) a (‖q.2‖⁻¹ • q.2)) q
  rcases lt_or_ge (ς k * (q.1 - c)) 0 with h0 | h0
  · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
    have h1 : Continuous fun q : ℝ × ℍ[ℝ] => ς k * (q.1 - c) := by fun_prop
    filter_upwards [(isOpen_Iio.preimage h1).mem_nhds h0] with z hz
    rw [Real.smoothTransition.zero_of_nonpos (le_of_lt hz), zero_smul]
  · have h1 : ContDiffAt ℝ ∞ (fun x => (θ - M) a (‖x‖⁻¹ • x)) q.2 :=
      (hθ.2.1 a).contDiffAt (h'.isReading.isOpen.mem_nhds (mem_of_mem h hk hq h0))
    exact (Real.smoothTransition.contDiff.comp (contDiff_const.mul
      (contDiff_fst.sub contDiff_const))).contDiffAt.smul (h1.comp q contDiffAt_snd)

omit h' in
private theorem re_endPath (μ : Fin 4) (t : ℝ) (q : ℍ[ℝ]) (hq : q ∈ V t) :
    (component (endPath (ς k) c (θ - M)) μ t q).re = 0 := by
  refine Fin.cases rfl (fun a => ?_) μ
  change (Real.smoothTransition (ς k * (t - c)) • (θ - M) a q).re = 0
  rcases le_total (ς k * (t - c)) 0 with h1 | h1
  · rw [Real.smoothTransition.zero_of_nonpos h1, zero_smul, Quaternion.re_zero]
  · rw [Quaternion.re_smul, (hθ.2.2.1 q (mem_of_mem h hk hq h1)).2 a, smul_zero]

private theorem isSmoothAt_endPath {x : X} (hx : (r x).2 ∈ V (r x).1) :
    F.forms.IsSmoothAt (readPath R r (endPath (ς k) c (θ - M))) x :=
  h.isReading.isSmoothAt_readPath (isSmoothOver_endPath h hk h' hθ) (y := lift x)
    (by rwa [Function.comp_apply, proj_lift])

variable [I.Boundaryless] [T2Space X] [CompactSpace (Cover (𝓡 3) (N k).Slice)]

/-- The derivatives are bounded before any given time. -/
private theorem exists_orderSize_le (m : ℕ) (B : ℝ) : ∃ C : ℝ≥0, ∀ x, (r x).2 ∈ V (r x).1 →
    ς k * ((r x).1 - c) < B →
      F.forms.orderSize m (readPath R r (endPath (ς k) c (θ - M))) x ≤ C := by
  set f := readPath R r (endPath (ς k) c (θ - M))
  obtain ⟨C, hC⟩ := (isConnection_endForm (ς := ς) h' hθ).1.exists_orderSize_le_of_isCompact
    ((isCompact_Icc (a := -|B|) (b := |B|)).prod isCompact_univ) m
  have hO := isOpen_mem h
  have hτ : Continuous fun x => ς k * ((r x).1 - c) :=
    continuous_const.mul ((continuous_fst.comp h.continuous).sub continuous_const)
  have h1 {x} (hx : (r x).2 ∈ V (r x).1) (hxB : ς k * ((r x).1 - c) < B) (hx0 : (r x).1 ≠ c) :
      F.forms.orderSize m f x ≤ C := by
    have h2 : ς k * ((r x).1 - c) ≠ 0 :=
      mul_ne_zero (left_ne_zero_of_mul_eq_one (W.sign_mul_self k)) (sub_ne_zero.2 hx0)
    rcases h2.lt_or_gt with h2 | h2
    · have h3 : f =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isOpen_Iio.preimage hτ).mem_nhds h2] with z hz
          using readPath_endPath (le_of_lt hz)
      rw [MetricBundle.orderSize_congr_of_eventuallyEq m h3,
        MetricBundle.orderSize_eq_zero_of_notMem_tsupport m (by simp)]
      exact zero_le
    · obtain ⟨t, ht⟩ : ∃ t, (r x).1 = t + c := ⟨_, (sub_add_cancel _ _).symm⟩
      rw [ht, add_sub_cancel_right] at h2 hxB
      obtain ⟨y, hy, hyx⟩ := hk.exists_map_eq h.injective h'.subset_range h2 hx ht
      have hp := ((W.endAt k).mem_source_map (t, y)).2 h2
      have hy' : r' y ∈ V' := hy ▸ mem_of_mem h hk hx (by simpa [ht] using h2.le)
      have h3 : f ∘ (W.endAt k).map =ᶠ[𝓝 (t, y)] endForm N ς k V' R' M θ r' := by
        have h4 : Continuous fun p : ℝ × (N k).Slice => r' p.2 := h'.continuous.comp continuous_snd
        filter_upwards [(W.endAt k).map.open_source.mem_nhds hp,
          (h'.isReading.isOpen.preimage h4).mem_nhds (x := (t, y))
            (by simpa [h'.norm_eq_one] using hy')] with p hp hp'
        exact readPath_map hk (((W.endAt k).mem_source_map p).1 hp)
          (by simpa [h'.norm_eq_one] using hp')
      rw [← hyx, ← (W.endAt k).isIdentification.forms.orderSize_comp m hp (hyx ▸
        isSmoothAt_endPath h hk h' hθ hx), MetricBundle.orderSize_congr_of_eventuallyEq m h3]
      refine hC (t, y) ⟨abs_le.1 ?_, mem_univ _⟩
      rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with h4 | h4 <;> rw [h4] at h2 hxB <;>
        [rw [one_mul] at h2 hxB; rw [neg_one_mul] at h2 hxB]
      · exact (abs_of_pos h2).trans_le (hxB.le.trans (le_abs_self B))
      · exact (abs_of_neg (neg_pos.1 h2)).trans_le (hxB.le.trans (le_abs_self B))
  refine ⟨C, fun x hx hxB => ?_⟩
  obtain ⟨f₁, hf₁, h3⟩ := MetricBundle.exists_isSmooth_eventuallyEq (F := F.forms)
    isClosed_singleton hO (singleton_subset_iff.2 hx) fun x => isSmoothAt_endPath h hk h' hθ
  rw [← MetricBundle.orderSize_congr_of_eventuallyEq m (h3 x rfl)]
  refine (isClosed_le (hf₁.continuous_orderSize m) continuous_const).mem_of_frequently_of_tendsto
    (((frequently_ne h hx c).and_eventually ((h3 x rfl).eventually_nhds.and
      ((hO.eventually_mem hx).and ((isOpen_Iio.preimage hτ).eventually_mem hxB)))).mono
        fun z hz => ?_) tendsto_id
  exact (MetricBundle.orderSize_congr_of_eventuallyEq m hz.2.1).trans_le
    (h1 hz.2.2.1 hz.2.2.2 hz.1)

/-- A connection which is given on one end of a cobordism, and zero elsewhere. -/
private theorem exists_isField_end : ∃ a, F.theory.IsField a ∧
    (∀ x, (r x).2 ∈ V (r x).1 → a x = readPath R r (endPath (ς k) c (θ - M)) x) ∧
    (∀ p, 0 < ς k * p.1 → a ((W.endAt k).map p) = endForm N ς k V' R' M θ r' p) ∧
    ∀ x, ς k * ((r x).1 - c) < 0 → a x = 0 := by
  have hτ : Continuous fun x => ς k * ((r x).1 - c) :=
    continuous_const.mul ((continuous_fst.comp h.continuous).sub continuous_const)
  obtain ⟨a, ha, hav⟩ := h.exists_isConnection (isSmoothOver_endPath h hk h' hθ)
    (re_endPath h hk hθ) fun m K hK => by
      obtain ⟨B, hB⟩ := (hK.image (hτ.comp continuous_proj)).bddAbove
      obtain ⟨C, hC⟩ := exists_orderSize_le h hk h' hθ m (B + 1)
      refine ⟨C, fun y hy hyV => Eq.trans_le ?_ (hC (proj y) hyV
        ((hB (mem_image_of_mem _ hy)).trans_lt (lt_add_one B)))⟩
      exact F.forms.isBelow_cover.orderSize_comp m (isSmoothAt_endPath h hk h' hθ hyV)
  -- the points of the end over the complement
  have hp {x : X} (hx : (r x).2 ∈ V (r x).1) (hx0 : 0 < ς k * ((r x).1 - c)) :
      ∃ p ∈ (W.endAt k).map.source, (W.endAt k).map p = x ∧
        a x = endForm N ς k V' R' M θ r' p := by
    obtain ⟨y, hy, hyx⟩ := hk.exists_map_eq h.injective h'.subset_range hx0 hx
      (sub_add_cancel _ _).symm
    refine ⟨_, ((W.endAt k).mem_source_map _).2 hx0, hyx, (hav x hx).trans ?_⟩
    conv_lhs => rw [← hyx]
    exact readPath_map hk hx0 (hy ▸ mem_of_mem h hk hx hx0.le)
  -- smooth forms are determined by their values over the complement
  have key {b : X → FormSpace} {x : X} (hb : F.forms.IsSmoothAt b x)
      (e : ∀ᶠ z in 𝓝 x, (r z).2 ∈ V (r z).1 → a z = b z) : a x = b x := by
    have h1 := InstantonKnot.MetricBundle.IsSmoothAt.eq_of_dense (F := F.onCover.forms)
      (s := a ∘ proj) (t := b ∘ proj) (x := lift x) (ha.1.isSmoothAt x) hb h.dense (by
        have h2 := (continuous_proj (I := I) (X := X)).continuousAt (x := lift x)
        rw [ContinuousAt, proj_lift] at h2
        exact h2.eventually e)
    rwa [Function.comp_apply, Function.comp_apply, proj_lift] at h1
  refine ⟨a, ⟨ha, ?_⟩, hav, fun p hp0 => ?_, fun x hx => ?_⟩
  · obtain ⟨C, hC⟩ := (isCompact_range (h'.isConnection_toForm hθ).1.continuous_norm).bddAbove
    refine ⟨|C|, fun x => ?_⟩
    have h1 : IsClosed {y : Cover I X | ‖a (proj y)‖ ≤ |C|} :=
      isClosed_le (ha.1.continuous_norm.comp continuous_proj) continuous_const
    have h2 := h1.closure_subset_iff.2 (fun y hy => ?_) (h.dense (lift x))
    · rwa [mem_ofPred_eq, proj_lift] at h2
    rcases le_or_gt (ς k * ((r (proj y)).1 - c)) 0 with h3 | h3
    · rw [mem_ofPred_eq, hav _ hy, readPath_endPath h3, norm_zero]
      exact abs_nonneg C
    · obtain ⟨p, -, -, hp⟩ := hp hy h3
      rw [mem_ofPred_eq, hp, endForm, norm_smul, InstantonKnot.norm_liftForm]
      refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans
        ((hC (mem_range_self p.2)).trans (le_abs_self C))
      rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
  · have hp1 := ((W.endAt k).mem_source_map p).2 hp0
    have h1 : F.forms.IsSmoothAt (endForm N ς k V' R' M θ r' ∘ (W.endAt k).map.symm)
        ((W.endAt k).map p) := by
      refine ((W.endAt k).isIdentification.forms.isSmoothAt_comp_iff hp1).1
        (((isConnection_endForm (ς := ς) h' hθ).1.isSmoothAt p).congr_of_eventuallyEq ?_)
      filter_upwards [(W.endAt k).map.open_source.mem_nhds hp1] with q hq
      exact congrArg _ ((W.endAt k).map.left_inv hq)
    refine (key h1 ?_).trans (congrArg _ ((W.endAt k).map.left_inv hp1))
    filter_upwards [(W.endAt k).map.open_target.mem_nhds ((W.endAt k).map.map_source hp1)]
      with z hz hzV
    have h2 := ((W.endAt k).mem_source_map _).1 ((W.endAt k).map.map_target hz)
    have h3 := congrArg Prod.fst (hk.map_eq _ h2)
    rw [(W.endAt k).map.right_inv hz] at h3
    obtain ⟨q, hq, rfl, h4⟩ := hp hzV (by rwa [h3, add_sub_cancel_right])
    rw [h4, Function.comp_apply, (W.endAt k).map.left_inv hq]
  · refine key (MetricBundle.isSmooth_zero.isSmoothAt x) ?_
    filter_upwards [(isOpen_Iio.preimage hτ).mem_nhds hx] with z hz hzV
    exact (hav z hzV).trans (readPath_endPath (le_of_lt hz))

end End

variable [I.Boundaryless] [T2Space X] {N₁ N₀ : SliceDatum (𝓡 3)}
  [CompactSpace (Cover (𝓡 3) N₁.Slice)] [CompactSpace (Cover (𝓡 3) N₀.Slice)]
  {W : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀} {V₁ V₀ : Set ℍ[ℝ]}
  {G₁ G₀ R₁ R₀ : Gram} {M₁ M₀ θ₁ θ₀ : Form} {r₁ : N₁.Slice → ℍ[ℝ]} {r₀ : N₀.Slice → ℍ[ℝ]}

/-- **A connection over a cobordism between given connections of the ends** is smooth over the
orbifold, where the ends begin at the times `c₁` and `c₀`. -/
theorem IsCobordism.exists_isField_between (h : IsCobordism V G A₀ R F r)
    (h₁ : IsSphere V₁ G₁ M₁ R₁ N₁.bundle r₁) (h₀ : IsSphere V₀ G₀ M₀ R₀ N₀.bundle r₀)
    {c₁ c₀ : ℝ} (hc : c₁ ≤ c₀)
    (hk₁ : QuaternionBundle.Ends.IsReadAt W (.inl 0) V R r V₁ R₁ r₁ c₁)
    (hk₀ : QuaternionBundle.Ends.IsReadAt W (.inr 0) V R r V₀ R₀ r₀ c₀)
    (hθ₁ : θ₁ ∈ configurationSpace V₁ G₁ M₁) (hθ₀ : θ₀ ∈ configurationSpace V₀ G₀ M₀)
    {B : PairPath} (hB : ∀ t, B t = A₀ t + (0, Real.smoothTransition (c₁ - t) • (θ₁ - M₁) +
      Real.smoothTransition (t - c₀) • (θ₀ - M₀))) :
    ∃ a, F.theory.IsField a ∧ (∀ x, (r x).2 ∈ V (r x).1 → a x = readPath R r (B - A₀) x) ∧
      (∀ t < -1, ∀ y, a ((W.endAt (.inl 0)).map (t, y)) =
        liftForm (toForm V₁ R₁ r₁ N₁.bundle (θ₁ - M₁) y)) ∧
      ∀ t > 1, ∀ y, a ((W.endAt (.inr 0)).map (t, y)) =
        liftForm (toForm V₀ R₀ r₀ N₀.bundle (θ₀ - M₀) y) := by
  have hN (k : Fin 1 ⊕ Fin 1) : CompactSpace (Cover (𝓡 3)
      (Sum.elim (fun _ : Fin 1 => N₁) (fun _ : Fin 1 => N₀) k).Slice) := by
    rcases k with k | k <;> assumption
  obtain ⟨a, ⟨ha, C, hC⟩, hav, hae, ha0⟩ := exists_isField_end h hk₁ h₁ hθ₁
  obtain ⟨b, ⟨hb, D, hD⟩, hbv, hbe, hb0⟩ := exists_isField_end h hk₀ h₀ hθ₀
  refine ⟨a + b, ⟨ha.add hb, C + D, fun x => (norm_add_le _ _).trans (add_le_add (hC x) (hD x))⟩,
    fun x hx => ?_, fun t ht y => ?_, fun t ht y => ?_⟩
  · rw [Pi.add_apply, hav x hx, hbv x hx, ← InstantonKnot.readPath_add]
    refine congrArg (fun u => readPath R r u x) (funext fun t => ?_)
    simp [endPath, hB]
  · have h1 : 0 < -1 * t := by linarith
    have h2 : 1 * ((r ((W.endAt (.inl 0)).map (t, y))).1 - c₀) < 0 := by
      rw [hk₁.map_eq (t, y) h1]
      linarith
    rw [Pi.add_apply, hae (t, y) h1, hb0 _ h2, add_zero]
    refine (congrArg (· • liftForm _) (Real.smoothTransition.one_of_one_le ?_)).trans (one_smul ℝ _)
    change 1 ≤ -1 * t
    linarith
  · have h1 : 0 < 1 * t := by linarith
    have h2 : -1 * ((r ((W.endAt (.inr 0)).map (t, y))).1 - c₁) < 0 := by
      rw [hk₀.map_eq (t, y) h1]
      linarith
    rw [Pi.add_apply, hbe (t, y) h1, ha0 _ h2, zero_add]
    refine (congrArg (· • liftForm _) (Real.smoothTransition.one_of_one_le ?_)).trans (one_smul ℝ _)
    change 1 ≤ 1 * t
    linarith

/-- **The reference connection of a cobordism** is smooth over the orbifold. -/
theorem IsCobordism.exists_isConnection_reference (h : IsCobordism V G A₀ R F r)
    (h₁ : IsSphere V₁ G₁ M₁ R₁ N₁.bundle r₁) (h₀ : IsSphere V₀ G₀ M₀ R₀ N₀.bundle r₀)
    (hk₁ : QuaternionBundle.Ends.IsReadAt W (.inl 0) V R r V₁ R₁ r₁ 0)
    (hk₀ : QuaternionBundle.Ends.IsReadAt W (.inr 0) V R r V₀ R₀ r₀ 1)
    (hθ₁ : θ₁ ∈ configurationSpace V₁ G₁ M₁) (hθ₀ : θ₀ ∈ configurationSpace V₀ G₀ M₀) :
    ∃ a, F.theory.IsField a ∧ (∀ x, (r x).2 ∈ V (r x).1 →
        a x = readPath R r (reference A₀ M₁ M₀ θ₁ θ₀ - A₀) x) ∧
      (∀ t < -1, ∀ y, a ((W.endAt (.inl 0)).map (t, y)) =
        liftForm (toForm V₁ R₁ r₁ N₁.bundle (θ₁ - M₁) y)) ∧
      ∀ t > 1, ∀ y, a ((W.endAt (.inr 0)).map (t, y)) =
        liftForm (toForm V₀ R₀ r₀ N₀.bundle (θ₀ - M₀) y) :=
  h.exists_isField_between h₁ h₀ zero_le_one hk₁ hk₀ hθ₁ hθ₀ fun t => by simp [reference]

end FurtherProofs.Orbifold
