/-
One-forms with values in equivalent bundles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Pull
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.ChangeForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.WholeIdentification

/-!
# One-forms under equivalences

Let two manifolds with bundles be equivalent, by a diffeomorphism and an isomorphism of the bundles
which is an isometry off a compact set.  Then the null sets and the square integrable one-forms with
values in the bundles correspond.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsEquivalence.isChange`: one-forms with values in the
  second bundle and in the one which is pulled back.
* `FurtherProofs.InstantonKnot.MetricBundle.IsEquivalence.ae_iff`: null sets.
* `FurtherProofs.InstantonKnot.MetricBundle.IsEquivalence.memLp_formMap_iff`: square integrable
  one-forms.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Matrix MatrixOrder
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle.IsEquivalence

/-- A positive matrix whose product with a rotation is the identity is the identity. -/
private theorem eq_one_of_mul_eq_one {n : ℕ} {G R : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) (h : R * G = 1) : G = 1 ∧ R = 1 := by
  have h1 : G = Rᵀ := by
    rw [← one_mul G, ← transpose_mul_of_mem hR, Matrix.mul_assoc, h, mul_one]
  have h2 : Gᵀ = G := by simpa using hG.isHermitian.eq
  have h3 : G * G = 1 := by
    nth_rewrite 1 [← h2]
    rw [h1, Matrix.transpose_transpose, ← h1, h]
  have h4 : G = 1 := (CFC.sqrt_unique h3 hG.posSemidef.nonneg).symm.trans CFC.sqrt_one
  exact ⟨h4, by rwa [h4, mul_one] at h⟩

/-- Bounded fields of linear maps act on functions in Lebesgue spaces. -/
private theorem eLpNorm_apply_le {X V W : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {μ ν : Measure X} {C : ℝ≥0}
    (hν : ν ≤ (C : ℝ≥0∞) • μ) (hC : 1 ≤ C) {Y : X → V →L[ℝ] W} (hY : StronglyMeasurable Y)
    (hY' : ∀ x, ‖Y x‖ ≤ C) {f : X → V} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun x => Y x (f x)) ν ∧ ∀ p : ℝ≥0∞, 1 ≤ p →
      eLpNorm (fun x => Y x (f x)) p ν ≤ (C * C : ℝ≥0) * eLpNorm f p μ := by
  refine ⟨(isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
    (hY.aestronglyMeasurable.prodMk hf)).mono_ac (Measure.absolutelyContinuous_of_le_smul hν),
      fun p hp => ?_⟩
  have h1 : eLpNorm f p ν ≤ C * eLpNorm f p μ := by
    refine (eLpNorm_mono_measure f hν).trans ((eLpNorm_smul_measure_le _ f p μ).trans ?_)
    rw [smul_eq_mul]
    gcongr
    refine (ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_coe_iff.2 hC) ?_).trans_eq
      (ENNReal.rpow_one _)
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hp)
  refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (c := C) (g := f)
    (ae_of_all _ fun x => (Y x).le_of_opNorm_le (hY' x) _) p).trans ?_
  rw [ENNReal.smul_def, smul_eq_mul, ENNReal.coe_mul, mul_assoc]
  gcongr

section Frames

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N] {n : ℕ} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {F : MetricBundle T V} {F' : MetricBundle T' V} {j : OpenPartialHomeomorph N M}
  {U : N → V ≃ₗᵢ[ℝ] V} {K : Set N} (h : F'.IsEquivalence F j U K)
include h

theorem isLocalDiffeomorph : IsLocalDiffeomorph I' I ∞ j :=
  h.diffeomorph.isLocalDiffeomorph

variable [CompleteSpace E']

/-- The frames of the second manifold and those which are pulled back. -/
private theorem frame_eq (i : Fin n) (x : N) : T'.frame i x =
    ∑ l, T'.derivMatrix T j x i l • (T.pull h.isLocalDiffeomorph).frame l x := by
  refine (h.isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) x).injective ?_
  refine (MetricFrame.mfderiv_frame_eq_sum T' T j x i).trans ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun l _ => ((map_smul _ _ _).trans
    (congrArg (_ • ·) (T.mfderiv_frame_pull h.isLocalDiffeomorph l x))).symm

private theorem isPositive_pull :
    T'.IsPositive (T.pull h.isLocalDiffeomorph) (.refl N) where
  contMDiffOn := contMDiff_id.contMDiffOn
  contMDiffOn_symm := contMDiff_id.contMDiffOn
  exists_matrix x _ := ⟨_, h.det_derivMatrix_pos x, fun i => by
    refine Eq.trans ?_ (h.frame_eq i x)
    exact congrArg (fun L : TangentSpace I' x →L[ℝ] TangentSpace I' x => L (T'.frame i x))
      mfderiv_id⟩

theorem isCovered_pull : F'.IsCovered (F.pull h.isLocalDiffeomorph) (.refl N) U :=
  fun k l x _ hk hl => h.isCovered k l x (h.mem_source x) hk hl

variable [FiniteDimensional ℝ V] in
theorem isCovered_pull_symm :
    (F.pull h.isLocalDiffeomorph).IsCovered F' (.refl N) fun x => (U x).symm :=
  h.isCovered_pull.symm contMDiff_id.contMDiffOn

variable [FiniteDimensional ℝ V] in
/-- The bundle which is pulled back is identified with the given one. -/
theorem isIdentification_pull : (F.pull h.isLocalDiffeomorph).IsIdentification F j :=
  F.isIdentification_pull h.isLocalDiffeomorph fun _ _ => rfl

variable [FiniteDimensional ℝ V] in
/-- Off `K` the bundle which is pulled back is identified with the second one. -/
private theorem isIdentification_pull_compl [T2Space N] :
    (F.pull h.isLocalDiffeomorph).IsIdentification F'
      (.ofSet Kᶜ h.isCompact.isClosed.isOpen_compl) := by
  have hK := h.isCompact.isClosed.isOpen_compl
  refine ((h.isIdentification_pull.restrOpen hK).trans h.isIdentification.symm).of_eqOnSource
    ⟨?_, fun x _ => (h.symm_apply_apply x).symm⟩
  ext x
  simp [h.source_eq, hK.interior_eq]

variable [MeasurableSpace N] [BorelSpace N] [T2Space N]

/-- The derivative of the diffeomorphism is a positive matrix and then a rotation. -/
private theorem exists_posDef : ∃ (G : (T.pull h.isLocalDiffeomorph).Stretch)
    (R : N → Matrix (Fin n) (Fin n) ℝ), (∀ x, R x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) ∧
      (∀ i l, StronglyMeasurable fun x => R x i l) ∧
        (∀ x, T'.derivMatrix T j x = R x * G.toFun x) ∧ ∀ x ∉ K, G.toFun x = 1 ∧ R x = 1 := by
  obtain ⟨G, R, hG, hR, hRm, h1⟩ := h.isPositive_pull.exists_posDef
  have h2 (x : N) : T'.derivMatrix T j x = R x * G.toFun x :=
    (T.pull h.isLocalDiffeomorph).eq_of_sum_smul_frame_eq fun i =>
      (h.frame_eq i x).symm.trans (h1 i x)
  exact ⟨G, R, hR, hRm, h2, fun x hx => eq_one_of_mul_eq_one (hG x) (hR x)
    ((h2 x).symm.trans (h.derivMatrix_eq_one hx))⟩

theorem stronglyMeasurable_derivMatrix (i l : Fin n) :
    StronglyMeasurable fun x => T'.derivMatrix T j x i l := by
  obtain ⟨G, R, -, hRm, h1, -⟩ := h.exists_posDef
  simp only [h1, Matrix.mul_apply]
  exact Finset.stronglyMeasurable_fun_sum _ fun m _ =>
    (hRm i m).mul (G.stronglyMeasurable_apply m l)

private theorem stronglyMeasurable_inv_derivMatrix (i l : Fin n) :
    StronglyMeasurable fun x => (T'.derivMatrix T j x)⁻¹ i l := by
  obtain ⟨G, R, hR, hRm, h1, -⟩ := h.exists_posDef
  have h2 (x : N) : (T'.derivMatrix T j x)⁻¹ = G.inv.toFun x * (R x)ᵀ := by
    rw [h1, Matrix.mul_inv_rev, Matrix.inv_eq_left_inv (transpose_mul_of_mem (hR x))]
    rfl
  simp only [h2, Matrix.mul_apply]
  exact Finset.stronglyMeasurable_fun_sum _ fun m _ =>
    (G.inv.stronglyMeasurable_apply i m).mul (hRm l m)

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
  [BoundarylessManifold I' N] [SigmaCompactSpace N]

/-- **One-forms with values in the two bundles** over the second manifold. -/
theorem isChange : MetricBundle.IsChange (F.pull h.isLocalDiffeomorph).forms F'.forms
    (fun x => formMap (T'.derivMatrix T j x) ((U x).symm : V →L[ℝ] V))
    (fun x => formMap (T'.derivMatrix T j x)⁻¹ (U x : V →L[ℝ] V))
    (fun x => formMap (T'.derivMatrix T j x)
      (formMap (T'.derivMatrix T j x) ((U x).symm : V →L[ℝ] V))) K := by
  obtain ⟨G, R, hR, hRm, h2, h3⟩ := h.exists_posDef
  have h4 := isChange_forms (F := F.pull h.isLocalDiffeomorph) (F' := F') G hR hRm
    (fun i x => by rw [← h2]; exact h.frame_eq i x) h.isCovered_pull_symm
    h.isCompact.isClosed.isOpen_compl (by rw [compl_compl]; exact h.isCompact)
    h.isIdentification_pull_compl (fun x hx => (h3 x hx).1) (fun x hx => (h3 x hx).2)
    fun x hx => by rw [h.lift_eq hx]; rfl
  simpa only [← h2, compl_compl, LinearIsometryEquiv.symm_symm] using h4

/-- One-forms which correspond are of about the same size. -/
theorem exists_norm_formMap_le : ∃ C : ℝ, ∀ x a,
    ‖formMap (T'.derivMatrix T j x) ((U x).symm : V →L[ℝ] V) a‖ ≤ C * ‖a‖ ∧
      ‖a‖ ≤ C * ‖formMap (T'.derivMatrix T j x) ((U x).symm : V →L[ℝ] V) a‖ := by
  obtain ⟨C, hC⟩ := h.isChange.exists_isJetField
  obtain ⟨C', hC'⟩ := h.isChange.exists_isJetField_symm
  refine ⟨max C C', fun x a => ⟨?_, ?_⟩⟩
  · exact ContinuousLinearMap.le_of_opNorm_le _ ((hC.norm_le x).trans (le_max_left _ _)) a
  · exact (congrArg norm (h.isChange.left_inv x a)).symm.trans_le
      (ContinuousLinearMap.le_of_opNorm_le _ ((hC'.norm_le x).trans (le_max_right _ _)) _)

end Frames

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I' N]
  [SigmaCompactSpace N] [T2Space N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {j : OpenPartialHomeomorph N M}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {F' : MetricBundle T' V} {U : N → V ≃ₗᵢ[ℝ] V} {K : Set N}
  (h : F'.IsEquivalence F j U K)
include h

omit [T2Space M] in
/-- **Null sets correspond.** -/
theorem ae_iff (p : M → Prop) : (∀ᵐ x ∂T'.volume, p (j x)) ↔ ∀ᵐ y ∂T.volume, p y := by
  obtain ⟨C, hC⟩ := h.isChange.exists_isJetField
  obtain ⟨C', hC'⟩ := h.isChange.exists_isJetField_symm
  have h1 : (∀ᵐ x ∂T'.volume, p (j x)) ↔ ∀ᵐ x ∂(T.pull h.isLocalDiffeomorph).volume, p (j x) :=
    ⟨fun h => hC'.absolutelyContinuous.ae_le h, fun h => hC.absolutelyContinuous.ae_le h⟩
  have h2 := h.isIdentification_pull.toIsIdentification
  refine h1.trans ⟨fun h3 => ?_, fun h3 => ?_⟩
  · filter_upwards [h2.symm.ae_comp h3] with y hy
    simpa only [h.apply_symm_apply] using hy (h.mem_target y)
  · filter_upwards [h2.ae_comp h3] with x hx using hx (h.mem_source x)

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
/-- **The norms of one-forms which correspond** in Lebesgue spaces. -/
theorem exists_eLpNorm_le : ∃ C : ℝ≥0, ∀ f : M → PiLp 2 fun _ : Fin n => V,
    let g (x : N) := formMap (T'.derivMatrix T j x) ((U x).symm : V →L[ℝ] V) (f (j x))
    (AEStronglyMeasurable f T.volume → AEStronglyMeasurable g T'.volume ∧
      ∀ p : ℝ≥0∞, 1 ≤ p → eLpNorm g p T'.volume ≤ C * eLpNorm f p T.volume) ∧
    (AEStronglyMeasurable g T'.volume → AEStronglyMeasurable f T.volume ∧
      ∀ p : ℝ≥0∞, 1 ≤ p → eLpNorm f p T.volume ≤ C * eLpNorm g p T'.volume) := by
  obtain ⟨C, hC⟩ := h.isChange.exists_isJetField
  obtain ⟨C', hC'⟩ := h.isChange.exists_isJetField_symm
  have hm := h.isIdentification_pull.toIsIdentification.map_restrict
  have hj := h.diffeomorph.toHomeomorph.measurableEmbedding
  rw [h.source_eq, h.target_eq, Measure.restrict_univ, Measure.restrict_univ] at hm
  refine ⟨max (C * C) (C' * C'), fun f => ?_⟩
  have h1 := hj.aestronglyMeasurable_map_iff (μ := (T.pull h.isLocalDiffeomorph).volume) (g := f)
  have h2 (p : ℝ≥0∞) := hj.eLpNorm_map_measure (μ := (T.pull h.isLocalDiffeomorph).volume) (g := f)
    (p := p)
  have h3 : ⇑h.diffeomorph.toHomeomorph = j := rfl
  simp only [h3, hm] at h1 h2
  refine ⟨fun hf => ?_, fun hf => ?_⟩
  · refine (eLpNorm_apply_le hC.volume_le hC.one_le (stronglyMeasurable_formMap
      h.stronglyMeasurable_derivMatrix h.isCovered_pull_symm.stronglyMeasurable) hC.norm_le
        (h1.1 hf)).imp_right fun h4 p hp => (h4 p hp).trans ?_
    rw [h2]
    gcongr
    exact le_max_left _ _
  · have h4 := eLpNorm_apply_le hC'.volume_le hC'.one_le (stronglyMeasurable_formMap
      h.stronglyMeasurable_inv_derivMatrix h.isCovered_pull.stronglyMeasurable) hC'.norm_le hf
    simp only [h.isChange.left_inv] at h4
    refine ⟨h1.2 h4.1, fun p hp => (h2 p).trans_le ((h4.2 p hp).trans ?_)⟩
    gcongr
    exact le_max_right _ _

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
/-- One-forms which correspond are square integrable together. -/
theorem memLp_formMap_iff {f : M → PiLp 2 fun _ : Fin n => V} : MemLp (fun x =>
    formMap (T'.derivMatrix T j x) ((U x).symm : V →L[ℝ] V) (f (j x))) 2 T'.volume ↔
      MemLp f 2 T.volume := by
  obtain ⟨C, hC⟩ := h.exists_eLpNorm_le
  refine ⟨fun hf => ((hC f).2 hf.1).imp_right fun h1 => ?_,
    fun hf => ((hC f).1 hf.1).imp_right fun h1 => ?_⟩ <;>
  exact (h1 2 one_le_two).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.2)

end FurtherProofs.InstantonKnot.MetricBundle.IsEquivalence
