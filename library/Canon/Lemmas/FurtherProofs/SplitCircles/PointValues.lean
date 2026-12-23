/-
The values of a one-form whose pairings are integrals along loops.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ImaginaryForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Parametrisation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.BoxExistence
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.LoopGauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.Push

/-!
# The values of a one-form

Let the pairings of a one-form with all others be integrals along curves which fill an open set.
Then the form is dual to the velocities of the curves there, up to the volume in coordinates.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsConnection.eq_zero_of_forall_integral`: a form
  without pairings over an open set vanishes there.
* `FurtherProofs.InstantonKnot.LoopGauge.abs_det_smul_eq`: the values of a form whose pairings are
  integrals along curves.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter Module

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  {n : ℕ} {T : MetricFrame I N n} {F : QuaternionBundle T} {G : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- **Smooth sections with a given value.** -/
theorem MetricBundle.exists_isSmooth_apply_eq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (F : MetricBundle T V) (x : N) (v : V) :
    ∃ a, F.IsSmooth a ∧ a x = v := by
  set k := T.index x
  obtain ⟨β, -, hβ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1
    ((T.isOpen_source k).mem_nhds (T.mem_source_index x))
  refine ⟨fun y => β y • (F.turn k y).symm (F.turn k x v), isSmooth_iff.2 fun y => ?_, by simp⟩
  by_cases hy : y ∈ tsupport β
  · exact (isSmoothAt_iff (hβ hy)).2 (((β.contMDiff y).smul (contMDiffAt_const
      (c := F.turn k x v))).congr_of_eventuallyEq (.of_forall fun z => by simp [read]))
  · refine (isSmooth_zero.isSmoothAt y).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with z hz
    simp only [hz, Pi.zero_apply, zero_smul]

/-- **Connections with a given value.** -/
theorem QuaternionBundle.exists_isConnection_apply_eq (F : QuaternionBundle T) (x : N)
    {v : PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hv : ∀ i, (v i).re = 0) :
    ∃ a, F.IsConnection a ∧ a x = v := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨a, ha, h⟩ := F.imaginaryForms.exists_isSmooth_apply_eq x (imaginaryPart v)
  exact ⟨_, QuaternionBundle.isConnection_toForm ha,
    (congrArg toForm h).trans (toForm_imaginaryPart hv)⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N]
  [BoundarylessManifold I N]

/-- **Forms without pairings** over an open set vanish there. -/
theorem QuaternionBundle.IsConnection.eq_zero_of_forall_integral (hG : F.IsConnection G) {O : Set N}
    (hO : IsOpen O) (h : ∀ a, F.IsConnection a → (∀ x ∉ O, a x = 0) →
      ∫ x, ⟪G x, a x⟫ ∂T.volume = 0) {x : N} (hx : x ∈ O) : G x = 0 := by
  obtain ⟨β, -, hβ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1
    (hO.mem_nhds hx)
  have h1 := h _ (hG.smul β.contMDiff) fun y hy => by
    rw [image_eq_zero_of_notMem_tsupport fun hy' => hy (hβ hy'), zero_smul]
  simp only [real_inner_smul_right, real_inner_self_eq_norm_sq] at h1
  have h2 : Continuous fun y => ‖G y‖ := continuous_iff_continuousAt.2 fun y =>
    (hG.1.isSmoothAt y).continuousAt_norm
  by_contra h0
  exact (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (β.continuous.mul (h2.pow 2)) β.hasCompactSupport.mul_right
      (fun y => mul_nonneg β.nonneg (sq_nonneg _)) (x := x) (by simpa using h0)).ne' h1

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {l : ℝ × Y → N}

omit [T2Space N] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N]
  [BoundarylessManifold I N] in
/-- The determinant of a map to a manifold with an orthonormal frame is continuous. -/
theorem MetricFrame.continuous_det_coeff (T : MetricFrame I N n) (hl : ContMDiff 𝓘(ℝ, ℝ × Y) I ∞ l)
    (b : Basis (Fin n) ℝ (ℝ × Y)) : Continuous fun p => Matrix.det (.of fun i j : Fin n =>
      T.coeff j (l p) (mfderiv 𝓘(ℝ, ℝ × Y) I l p (b i))) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  set k := T.index (l p)
  have hk : l p ∈ T.source k := T.mem_source_index (l p)
  have h1 (i j : Fin n) : ContinuousAt (fun p => (T.isLocalFrameOn k).coeff j (l p)
      (mfderiv 𝓘(ℝ, ℝ × Y) I l p (b i))) p :=
    (contMDiffAt_coeff_comp (T.isLocalFrameOn k) (T.isOpen_source k) hk
      (((hl.contMDiff_tangentMap (m := ∞) (by simp)) _).comp p (f := fun p =>
        (⟨p, b i⟩ : TangentBundle 𝓘(ℝ, ℝ × Y) (ℝ × Y)))
          (contMDiffAt_vectorSpace_iff_contDiffAt.2 contDiffAt_const)) j).continuousAt
  have h2 := (continuous_id.matrix_det (R := ℝ) (n := Fin n)).continuousAt.comp
    (continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => h1 i j)
  refine h2.congr ?_
  filter_upwards [hl.continuous.continuousAt.preimage_mem_nhds ((T.isOpen_source k).mem_nhds hk)]
    with r hr
  have h3 : (fun i j => (T.isLocalFrameOn k).coeff j (l r) (mfderiv 𝓘(ℝ, ℝ × Y) I l r (b i))) =
      (.of fun i j : Fin n => T.coeff j (l r) (mfderiv 𝓘(ℝ, ℝ × Y) I l r (b i)) :
        Matrix (Fin n) (Fin n) ℝ) * (T.turn k (l r)).transpose := by
    ext i j
    rw [T.coeff_gauge hr, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun m _ => mul_comm _ _
  refine (congrArg Matrix.det h3).trans ?_
  rw [Matrix.det_mul, Matrix.det_transpose,
    (Matrix.mem_specialOrthogonalGroup_iff.1 (T.turn_mem k (l r))).2, mul_one]

omit [T2Space N] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I N] in
/-- The determinant of an immersion. -/
theorem MetricFrame.det_coeff_ne_zero (T : MetricFrame I N n) {p : ℝ × Y}
    (hp : Function.Injective (mfderiv 𝓘(ℝ, ℝ × Y) I l p)) (b : Basis (Fin n) ℝ (ℝ × Y)) :
    Matrix.det (.of fun i j : Fin n =>
      T.coeff j (l p) (mfderiv 𝓘(ℝ, ℝ × Y) I l p (b i))) ≠ 0 := fun h => by
  obtain ⟨v, hv, h⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  let L : ℝ × Y →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × Y) I l p
  let C (j : Fin n) : E →ₗ[ℝ] ℝ := T.coeff j (l p)
  have h1 (j : Fin n) : C j (L (∑ i, v i • b i)) = 0 := by
    simp only [map_sum, map_smul]
    exact congrFun h j
  have h2 : L (∑ i, v i • b i) = 0 := (T.sum_coeff_smul (l p) (L (∑ i, v i • b i))).symm.trans
    (Finset.sum_eq_zero fun j _ => (congrArg (· • T.frame j (l p)) (h1 j)).trans (zero_smul ℝ _))
  exact hv (funext (Fintype.linearIndependent_iff.1 b.linearIndependent v
    (hp (h2.trans (map_zero L).symm))))

variable [FiniteDimensional ℝ Y] [MeasureSpace Y] [BorelSpace Y]

/-- **The values of a form** whose pairings are integrals along curves. -/
theorem LoopGauge.abs_det_smul_eq {s : Set (ℝ × Y)} (K : LoopGauge F l s)
    (hl : ContMDiff 𝓘(ℝ, ℝ × Y) I ∞ l) {b : Basis (Fin n) ℝ (ℝ × Y)} (hb : b.addHaar = volume)
    {O : Set (ℝ × Y)} (hO : IsOpen O) (hOs : O ⊆ s) (hinj : InjOn l O)
    (himm : ∀ p ∈ O, Function.Injective (mfderiv 𝓘(ℝ, ℝ × Y) I l p)) (hG : F.IsConnection G)
    {w : ℝ × Y → ℍ[ℝ]} (hw : ContinuousOn w O) (hw0 : ∀ p ∈ O, (w p).re = 0)
    (h : ∀ a, F.IsConnection a → (∀ x ∉ l '' O, a x = 0) →
      ∫ x, ⟪G x, a x⟫ ∂T.volume = ∫ p in O, ⟪w p, K.along a p⟫) {p : ℝ × Y} (hp : p ∈ O) :
    |Matrix.det (.of fun i j : Fin n => T.coeff j (l p) (mfderiv 𝓘(ℝ, ℝ × Y) I l p (b i)))| •
      G (l p) = K.dual p (w p) := by
  have : (volume : Measure (ℝ × Y)).IsAddHaarMeasure := hb ▸ inferInstance
  set D : ℝ × Y → ℝ := fun p => Matrix.det (.of fun i j : Fin n =>
    T.coeff j (l p) (mfderiv 𝓘(ℝ, ℝ × Y) I l p (b i))) with hD
  have hDc : Continuous D := T.continuous_det_coeff hl b
  rw [← sub_eq_zero]
  set v := |D p| • G (l p) - K.dual p (w p) with hv
  obtain ⟨a, ha, hav⟩ := F.exists_isConnection_apply_eq (l p) (v := v) fun i => by
    rw [hv, PiLp.sub_apply, PiLp.smul_apply, Quaternion.re_sub, Quaternion.re_smul, hG.2,
      K.re_dual (hw0 p hp), smul_zero, sub_zero]
  set g : ℝ × Y → ℝ := fun p => |D p| * ⟪G (l p), a (l p)⟫ - ⟪w p, K.along a p⟫ with hg
  have hgp : g p = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hg]
    dsimp only
    rw [← K.inner_dual p (w p) a, hav]
    conv_rhs => rw [hv, inner_sub_left, real_inner_smul_left]
  have hac : ContinuousOn (K.along a) O :=
    (K.contDiffOn_along hl (ha.1.isSmoothFamily (P := ℝ) (U := univ))).continuousOn.comp
      (Continuous.prodMk_right (0 : ℝ)).continuousOn fun r hr => ⟨mem_univ _, hOs hr⟩
  have hGa : Continuous fun p => ⟪G (l p), a (l p)⟫ :=
    (hG.1.contMDiff_inner ha.1).continuous.comp hl.continuous
  have hgc : ContinuousOn g O :=
    (hDc.abs.mul hGa).continuousOn.sub (hw.inner hac)
  by_contra hv0
  have hpos : 0 < g p := hgp ▸ pow_pos (norm_pos_iff.2 hv0) 2
  have hd : finrank ℝ (ℝ × Y) = finrank ℝ E := (finrank_eq_card_basis b).trans
    (finrank_eq_card_basis ((T.isLocalFrameOn _).toBasisAt (T.mem_source_index (l p)))).symm
  obtain ⟨B, hpB, hB⟩ := exists_box T hl hd (himm p hp) (O := {r | r ∈ O ∧ 0 < g r ∧
    l r ∈ (chartAt H (l p)).source}) (by
      filter_upwards [hO.mem_nhds hp, (hgc.continuousAt (hO.mem_nhds hp)).eventually
        (lt_mem_nhds hpos), hl.continuous.continuousAt.preimage_mem_nhds
          ((chartAt H (l p)).open_source.mem_nhds (mem_chart_source H (l p)))] with r h1 h2 h3
            using ⟨h1, h2, h3⟩)
  set S := B.map.source with hS
  have hSo : IsOpen S := B.map.open_source
  have hSO : S ⊆ O := fun r hr => (hB hr).1
  have hST : l '' S = B.map.target := (B.eqOn.image_eq).symm.trans B.map.image_source_eq_target
  obtain ⟨β, -, hβ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) (l p)).mem_iff.1
    (B.map.open_target.mem_nhds (hST ▸ mem_image_of_mem l hpB))
  have hβ0 {x : N} (hx : x ∉ l '' S) : β x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hx' => hx (hST ▸ hβ hx')
  have hβS {r : ℝ × Y} (hr : r ∈ O) (hrS : r ∉ S) : β (l r) = 0 :=
    hβ0 fun ⟨r', hr', h⟩ => hrS (hinj (hSO hr') hr h ▸ hr')
  have hint {f : ℝ × Y → ℝ} (hf : ContinuousOn f O) : IntegrableOn (fun r => β (l r) * f r) S := by
    have hK : IsCompact (B.map.invFun '' tsupport β) :=
      β.hasCompactSupport.isCompact.image_of_continuousOn
        (B.map.contMDiffOn_invFun.continuousOn.mono hβ)
    have hKS : B.map.invFun '' tsupport β ⊆ S := by
      rintro _ ⟨x, hx, rfl⟩
      exact B.map.map_target (hβ hx)
    refine (((β.continuous.comp hl.continuous).continuousOn.mul (hf.mono (hKS.trans
      hSO))).integrableOn_compact hK).of_forall_sdiff_eq_zero hSo.measurableSet fun r hr => ?_
    exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport fun h' =>
      hr.2 ⟨l r, h', B.invFun_map hr.1⟩) _
  have h1 := h _ (ha.smul β.contMDiff) fun x hx => by
    rw [hβ0 fun hx' => hx (image_mono hSO hx'), zero_smul]
  have h2 : ∫ x, ⟪G x, β x • a x⟫ ∂T.volume = ∫ r in S, β (l r) * (|D r| * ⟪G (l r), a (l r)⟫) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := l '' S) fun x hx => by
      rw [hβ0 hx, zero_smul, inner_zero_right], T.setIntegral_image b hSo.measurableSet
        (fun r _ => hl.mdifferentiable (by simp) r) (hinj.mono hSO) (fun r _ i =>
          (T.sum_coeff_smul (l r) _).symm) (fun r hr => T.det_coeff_ne_zero (himm r (hSO hr)) b)
            (fun r hr => (hB hr).2.2) ?_ ?_, hb]
    · refine integral_congr_ae (ae_of_all _ fun r => ?_)
      simp only [real_inner_smul_right, smul_eq_mul]
      exact mul_left_comm _ _ _
    · exact hDc.aemeasurable
    · exact (hG.1.contMDiff_inner (ha.smul β.contMDiff).1).continuous.aestronglyMeasurable
  have h3 : ∫ r in O, ⟪w r, K.along (fun x => β x • a x) r⟫ =
      ∫ r in S, β (l r) * ⟪w r, K.along a r⟫ := by
    have h4 (r : ℝ × Y) : ⟪w r, K.along (fun x => β x • a x) r⟫ = β (l r) * ⟪w r, K.along a r⟫ := by
      simp only [K.along_apply, PiLp.smul_apply, map_smul, smul_comm _ (β (l r)), ← Finset.smul_sum,
        real_inner_smul_right]
    simp only [h4]
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hO.measurableSet hSO fun r hr => ?_)
    rw [hβS hr.1 hr.2, zero_mul]
  have h4 : ∫ r in S, β (l r) * g r = 0 := by
    have h5 := integral_sub (hint (hDc.abs.mul hGa).continuousOn) (hint (hw.inner hac))
    refine Eq.trans ?_ (h5.trans (sub_eq_zero.2 (h2.symm.trans (h1.trans h3))))
    exact integral_congr_ae (ae_of_all _ fun r => mul_sub _ _ _)
  refine ((setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_iff' hSo.measurableSet).2
    (ae_of_all _ fun r hr => mul_nonneg β.nonneg (hB hr).2.1.le)) (hint hgc)).2 ?_).ne' h4
  have h5 : IsOpen (S ∩ (β ∘ l) ⁻¹' {0}ᶜ) :=
    hSo.inter ((β.continuous.comp hl.continuous).isOpen_preimage _ isOpen_compl_singleton)
  refine (h5.measure_pos volume ⟨p, hpB, by simp⟩).trans_le (measure_mono fun r hr => ?_)
  exact ⟨mul_ne_zero hr.2 (hB hr.1).2.1.ne', hr.1⟩

end FurtherProofs.InstantonKnot
