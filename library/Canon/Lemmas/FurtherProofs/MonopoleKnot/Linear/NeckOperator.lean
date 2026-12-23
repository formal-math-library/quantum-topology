/-
The derivative of the perturbation on a neck of a four-manifold as an operator.
-/
import Canon.Lemmas.MeasureTheory.FieldMulL
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.FarOut
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.NeckSections

/-!
# The perturbation on a neck as an operator

The derivative of the perturbation on a neck is an operator on square-integrable pairs if it is
bounded on the slices, uniformly in the time.  It sees only the part of the neck where the
perturbation acts, and commutes with the functions of the time.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.NeckTerm.exists_operator`.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MonopoleFloer Filter MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

/-- Multiplication by a bounded function. -/
private theorem exists_mulL {X V : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {θ : X → ℝ} (hθ : AEStronglyMeasurable θ μ) {c : ℝ}
    (hc : ∀ x, |θ x| ≤ c) :
    ∃ Q : Lp V 2 μ →L[ℝ] Lp V 2 μ, ∀ f, Q f =ᵐ[μ] fun x => θ x • f x := by
  have h : MemLp (fun x => θ x • ContinuousLinearMap.id ℝ V) ∞ μ := by
    refine memLp_top_of_bound (hθ.smul_const _) c (ae_of_all _ fun x => ?_)
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans (hc x)
  exact ⟨fieldMulL μ _ h, coeFn_fieldMulL h⟩

private theorem hasDerivAt_comp_mul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ → V}
    {a : V} (h : HasDerivAt f a 0) (c : ℝ) : HasDerivAt (fun s => f (s * c)) (c • a) 0 :=
  HasDerivAt.scomp_of_eq 0 h (hasDerivAt_mul_const c) (zero_mul c).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {u : M → PairSpace}

/-- Functions of the time are constant on the slices. -/
private theorem NeckTerm.term_smul (N : S.NeckTerm) {θ : M → ℝ} {g : ℝ → ℝ}
    (hg : ∀ x ∈ N.support, θ x = g (N.map.symm x).1) (w : M → PairSpace) (s : ℝ) (x : M) :
    N.term N.weight (u + s • fun x => θ x • w x) x = N.term N.weight (u + (s * θ x) • w) x := by
  refine N.term_congr fun hx h0 y => ?_
  have h1 : N.map.symm x ∈ N.times ×ˢ univ := N.source_map ▸ N.map.map_target hx
  have h2 (y) : θ (N.map ((N.map.symm x).1, y)) = g (N.map.symm x).1 := by
    rw [hg _ (mem_image_of_mem N.map (mk_mem_prod (subset_tsupport _ h0) (mem_univ y))),
      N.map.left_inv (N.source_map ▸ ⟨h1.1, mem_univ y⟩)]
  have h3 : θ x = g (N.map.symm x).1 := (congrArg θ (N.map.right_inv hx)).symm.trans (h2 _)
  simp only [Pi.add_apply, Pi.smul_apply, h2, h3, mul_smul]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- Slices where the weight vanishes do not count for the norm. -/
private theorem NeckTerm.eLpNorm_le_indicator (N : S.NeckTerm) (hu : S.pairs.IsSmooth u) {C : ℝ≥0}
    (hC : ∀ t ∈ N.times, ∀ x, IsSmoothField x → |N.weight t| * fieldNorm N.datum.frame 0
      (fieldDerivative N.datum.perturbation ![x] (N.slice u t)) ≤
        C * fieldNorm N.datum.frame 0 x) {w v : M → PairSpace} (hw : S.pairs.IsSmooth w)
    (hv : S.pairs.IsSmooth v)
    (hd : ∀ x, HasDerivAt (fun s : ℝ => N.term N.weight (u + s • w) x) (v x) 0) :
    eLpNorm v 2 T.volume ≤ (2 * C : ℝ≥0) * eLpNorm (N.support.indicator w) 2 T.volume := by
  have hs : MeasurableSet N.support := N.isClosed_image.measurableSet
  refine N.eLpNorm_le hv.stronglyMeasurable.aestronglyMeasurable
    (hw.stronglyMeasurable.indicator hs).aestronglyMeasurable
      (fun x hx => (hd x).unique ?_) fun t ht => ?_
  · simpa only [Neck.term, if_neg hx] using hasDerivAt_const (0 : ℝ) (0 : PairSpace)
  · have h1 (y) := (hd (N.map (t, y))).unique (N.hasDerivAt_term N.weight hu hw ht y)
    by_cases h0 : N.weight t = 0
    · simp [h1, h0]
    · have h2 (y) : N.support.indicator w (N.map (t, y)) = w (N.map (t, y)) :=
        indicator_of_mem (mem_image_of_mem N.map (mk_mem_prod (subset_tsupport _ h0) (mem_univ y)))
          w
      have hwt := N.isSmoothField_slice hw ht
      have hd' := isSmoothField_fieldDerivative N.datum.isTame.smooth
        (N.isSmoothField_slice hu ht) hwt
      simp only [h2]
      refine (N.toNeck.lintegral_le hw ht (isSmoothField_smul hd' (N.weight t)) (fun y => ?_)
        ?_).trans_eq (by push_cast; rfl)
      · obtain ⟨L, hL⟩ := SliceDatum.exists_pathEquiv_eq (D := N.datum) (t, y)
        rw [h1, hL, hL, ← map_smul]
        rfl
      · rw [fieldNorm_smul N.datum.isLocalFrameOn 0 hd']
        exact hC t ht _ hwt

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]

/-- An operator which sees only the values on a set. -/
private theorem apply_eq_zero_of_le {B : Lp PairSpace 2 T.volume →L[ℝ] Lp PairSpace 2 T.volume}
    {s : Set M} (hs : MeasurableSet s) {C : ℝ≥0} (hB : ∀ w, S.pairs.IsSmooth w.1 →
      eLpNorm (B (S.pairs.jetValue (S.pairs.smoothJet w))) 2 T.volume ≤
        C * eLpNorm (s.indicator w.1) 2 T.volume) {f : Lp PairSpace 2 T.volume}
    (hf : ∀ᵐ x ∂T.volume, x ∈ s → f x = 0) : B f = 0 := by
  have h1 (f : M → PairSpace) : (fun x => s.indicator (1 : M → ℝ) x • f x) = s.indicator f :=
    funext fun x => by by_cases h : x ∈ s <;> simp [h]
  obtain ⟨Q, hQ⟩ := exists_mulL (V := PairSpace) (μ := T.volume) (θ := s.indicator 1) (c := 1)
    (stronglyMeasurable_one.indicator hs).aestronglyMeasurable fun x => by
      by_cases h : x ∈ s <;> simp [h]
  simp only [h1] at hQ
  have h2 : ‖B f‖ ≤ C * ‖Q f‖ := by
    refine (S.pairs.denseRange_jetValue.comp S.pairs.denseRange_smoothJet
      S.pairs.jetValue.continuous).induction_on f (isClosed_le (by fun_prop) (by fun_prop))
        fun w => ?_
    have h3 := hB w w.2.choose_spec.isSmooth
    have h4 : Q (S.pairs.jetValue (S.pairs.smoothJet w)) =ᵐ[T.volume] s.indicator w.1 :=
      (hQ _).trans (MetricBundle.isJet_smoothJet w).fst_ae_eq.indicator
    rw [← eLpNorm_congr_ae h4] at h3
    have h5 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (Lp.eLpNorm_ne_top _)) h3
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal] at h5
  have h3 : Q f = 0 := by
    refine Lp.ext ?_
    filter_upwards [hQ f, Lp.coeFn_zero PairSpace 2 T.volume, hf] with x h3 h4 h5
    rw [h3, h4]
    exact indicator_apply_eq_zero.2 h5
  rw [h3, norm_zero, mul_zero] at h2
  exact norm_le_zero_iff.1 h2

/-- The derivative commutes with the functions of the time. -/
private theorem NeckTerm.apply_smul (N : S.NeckTerm)
    {B : Lp PairSpace 2 T.volume →L[ℝ] Lp PairSpace 2 T.volume}
    (hB : ∀ (J : S.pairs.jets) w, S.pairs.IsJet J.1 w → ∀ᵐ x ∂T.volume, HasDerivAt
      (fun s : ℝ => N.term N.weight (u + s • w) x) (B (S.pairs.jetValue J) x) 0)
    {θ : M → ℝ} (hθ : ContMDiff I 𝓘(ℝ) ∞ θ) {c : ℝ} (hc : ∀ x, |θ x| ≤ c) {g : ℝ → ℝ}
    (hg : ∀ x ∈ N.support, θ x = g (N.map.symm x).1) {f f' : Lp PairSpace 2 T.volume}
    (hf : f' =ᵐ[T.volume] fun x => θ x • f x) : B f' =ᵐ[T.volume] fun x => θ x • B f x := by
  obtain ⟨Q, hQ⟩ := exists_mulL (V := PairSpace) (μ := T.volume)
    hθ.continuous.aestronglyMeasurable hc
  have h1 : B (Q f) = Q (B f) := by
    refine S.pairs.denseRange_jetValue.induction_on f (isClosed_eq (by fun_prop) (by fun_prop))
      fun K => ?_
    refine MetricBundle.jets_induction (P := fun K => B (Q (S.pairs.jetValue K)) =
      Q (B (S.pairs.jetValue K))) (isClosed_eq (by fun_prop) (by fun_prop)) (fun K w hw hK => ?_) K
    obtain ⟨K', hK'⟩ := (hK.isSmooth.smul hθ).exists_isJet
      (hw.mono fun x hx h => hx (by simp only [h, smul_zero]))
    have h2 : Q (S.pairs.jetValue K) = S.pairs.jetValue K' := by
      refine Lp.ext ?_
      filter_upwards [hQ (S.pairs.jetValue K), hK.fst_ae_eq, hK'.fst_ae_eq] with x h3 h4 h5
      exact h3.trans ((congrArg (θ x • ·) h4).trans h5.symm)
    rw [h2]
    refine Lp.ext ?_
    filter_upwards [hB K w hK, hB K' _ hK', hQ (B (S.pairs.jetValue K))] with x h3 h4 h5
    rw [h5]
    simp only [N.term_smul hg] at h4
    exact h4.unique (hasDerivAt_comp_mul h3 (θ x))
  rw [Lp.ext (hf.trans (hQ f).symm), h1]
  exact hQ (B f)

/-- **The derivative of the perturbation on a neck** is an operator on square-integrable pairs if it
is bounded on the slices. -/
theorem NeckTerm.exists_operator (N : S.NeckTerm) (hu : S.pairs.IsSmooth u) {C : ℝ}
    (hC : ∀ t ∈ N.times, ∀ x, IsSmoothField x → |N.weight t| * fieldNorm N.datum.frame 0
      (fieldDerivative N.datum.perturbation ![x] (N.slice u t)) ≤
        C * fieldNorm N.datum.frame 0 x) :
    ∃ B : Lp PairSpace 2 T.volume →L[ℝ] Lp PairSpace 2 T.volume,
      (∀ (J : S.pairs.jets) w, S.pairs.IsJet J.1 w → ∀ᵐ x ∂T.volume, HasDerivAt
        (fun s : ℝ => N.term N.weight (u + s • w) x) (B (S.pairs.jetValue J) x) 0) ∧
      (∀ f, (∀ᵐ x ∂T.volume, x ∈ N.support → f x = 0) → B f = 0) ∧
      ∀ θ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ θ → (∃ c, ∀ x, |θ x| ≤ c) →
        (∃ g : ℝ → ℝ, ∀ x ∈ N.support, θ x = g (N.map.symm x).1) →
          ∀ f f' : Lp PairSpace 2 T.volume, f' =ᵐ[T.volume] (fun x => θ x • f x) →
            B f' =ᵐ[T.volume] fun x => θ x • B f x := by
  obtain ⟨A, hA⟩ := N.exists_deriv hu
  have h1 (w : S.pairs.smoothSections) : eLpNorm (A w) 2 T.volume ≤
      (2 * C.toNNReal : ℝ≥0) * eLpNorm (N.support.indicator w.1) 2 T.volume :=
    N.eLpNorm_le_indicator hu (fun t ht x hx => (hC t ht x hx).trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (Real.sqrt_nonneg _)))
        w.2.choose_spec.isSmooth (hA w).1 (hA w).2
  obtain ⟨B, hB⟩ := S.pairs.exists_extension A
    (fun w => (hA w).1.stronglyMeasurable.aestronglyMeasurable) fun w =>
      (h1 w).trans (mul_le_mul' le_rfl (eLpNorm_indicator_le _))
  have hd (J : S.pairs.jets) w (hJ : S.pairs.IsJet J.1 w) : ∀ᵐ x ∂T.volume, HasDerivAt
      (fun s : ℝ => N.term N.weight (u + s • w) x) (B (S.pairs.jetValue J) x) 0 := by
    have h2 := hB ⟨w, J, hJ⟩
    rw [Subtype.ext ((MetricBundle.isJet_smoothJet ⟨w, J, hJ⟩).eq hJ)] at h2
    filter_upwards [h2] with x hx
    exact hx ▸ (hA ⟨w, J, hJ⟩).2 x
  refine ⟨B, hd, fun f hf => ?_, fun θ hθ hθb hθg f f' hf => ?_⟩
  · have hs : MeasurableSet N.support := N.isClosed_image.measurableSet
    exact apply_eq_zero_of_le hs (fun w _ => (eLpNorm_congr_ae (hB w)).trans_le (h1 w)) hf
  · obtain ⟨c, hc⟩ := hθb
    obtain ⟨g, hg⟩ := hθg
    exact N.apply_smul hd hθ hc hg hf

end FurtherProofs.MonopoleKnot.SpincBundle
