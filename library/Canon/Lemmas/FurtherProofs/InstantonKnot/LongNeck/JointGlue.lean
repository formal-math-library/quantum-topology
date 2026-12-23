/-
Equivalent pairs of connections on the halves of long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.BoundedEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Join
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.MatchedGlue
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Matched

/-!
# Equivalent pairs give the same connections

Two pairs of connections on the halves of a long neck are glued to connections of the whole
manifold.  If gauge transformations of the halves with the same limits on the neck carry one pair to
the other, the glued connections are close to each other modulo a gauge transformation.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.eventually_exists_isClose_glue`: equivalent pairs.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The norm in `L⁴` of functions with values at most one. -/
private theorem eLpNorm_four_le {V : Type*} [NormedAddCommGroup V] {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → V} (hf : ∀ x, ‖f x‖ ≤ 1) :
    eLpNorm f 4 μ ≤ eLpNorm f 2 μ ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), ← ENNReal.rpow_mul,
    ENNReal.toReal_ofNat, ENNReal.toReal_ofNat, show 1 / (2 : ℝ) * (1 / 2) = 1 / 4 by norm_num]
  refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ?_) (by norm_num)
  refine ENNReal.rpow_le_rpow_of_exponent_ge ?_ (by norm_num)
  rw [← ofReal_norm, ENNReal.ofReal_le_one]
  exact hf x

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R]
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {a a₁ : L → FormSpace}
  {b b₁ : R → FormSpace}
  {η κ κ' : Type*} {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J}
  {ε : κ → ℝ} {ε' : κ' → ℝ} {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)}
  {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}

/-- The volume of a piece of the neck. -/
private theorem exists_volume_le [BoundarylessManifold I₁ L] [SigmaCompactSpace L]
    [J.Boundaryless] [Finite η] [Finite κ] (hX : ∀ i, (X i).JoinsEnds (F i) W' W'') :
    ∃ V : ℝ≥0, ∀ i, 1 < r i → (T i).volume {y | |(X i).time y - 0| < 1} ≤ V := by
  obtain ⟨C, hC⟩ := W'.isEndSystem.exists_volume_Icc_le
  refine ⟨C * 2, fun i hi => ?_⟩
  set S : Set (M i) := {y | |(X i).time y - 0| < 1}
  have hS : MeasurableSet S := (isOpen_lt ((X i).isNeckTime.contMDiff.continuous.sub
    continuous_const).abs continuous_const).measurableSet
  have h1 : S ⊆ (X i).left.target := fun y hy => by
    rw [(X i).isNeckHalf_left.target_eq]
    have h2 : |(X i).time y - 0| < 1 := hy
    show (X i).time y < r i
    linarith [(abs_lt.1 h2).2]
  have h2 := (hX i).isIdentification_left.toIsIdentification
  rw [← inter_eq_left.2 h1, ← Measure.restrict_apply hS, ← h2.map_restrict,
    Measure.map_apply_of_aemeasurable h2.aemeasurable hS,
    Measure.restrict_apply' (X i).left.open_source.measurableSet]
  refine (measure_mono fun x hx => ?_).trans ((hC (r i + 2) (r i + 4)).trans_eq ?_)
  · have h3 : |(X i).time ((X i).left x) - 0| < 1 := hx.1
    have h4 : x ∈ (X i).left.source := hx.2
    rw [(X i).isNeckHalf_left.source_eq] at h4
    rw [(X i).isNeckHalf_left.apply_eq x h4, sub_zero, abs_lt] at h3
    obtain ⟨k, t, y, h5, rfl, h6, h7⟩ := (hX i).isEndTime_left.exists_map_eq
      (Φ := fun k => (W'.toEnd k).toEnd) W'.isEndSystem (by linarith [h3.1] : 0 < s x)
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rw [add_sub_add_left_eq_sub]
    norm_num

variable [∀ i, BoundarylessManifold I (M i)] [∀ i, SigmaCompactSpace (M i)]

/-- The connections on one half. -/
private theorem eventually_isClose_indicator {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
    (hr : Tendsto r l atTop)
    (hF' : ∀ i, F'.toMetricBundle.IsIdentification (F i).toMetricBundle (X i).left)
    {A B : ∀ i, M i → FormSpace} {δ δ₁ : ι → F'.imaginaryForms.jets} (hδ : Tendsto δ l (𝓝 0))
    (hA : ∀ ε > 0, ∀ᶠ i in l, (X i).IsNear (A i) a (δ i) ε) (hδ₁ : Tendsto δ₁ l (𝓝 0))
    (hB : ∀ ε > 0, ∀ᶠ i in l, (X i).IsNear (B i) a₁ (δ₁ i) ε) {g : L → ℍ[ℝ]}
    (hg : g ∈ F'.gaugeGroup) (hga : F'.gaugeTransform g a = a₁) {ε : ℝ≥0} (hε : 0 < ε) :
    ∀ᶠ i in l, (T i).IsClose univ
      ({y | (X i).time y < 1}.indicator ((F i).gaugeTransform (g ∘ (X i).left.symm) (A i)))
      ({y | (X i).time y < 1}.indicator (B i)) ε := by
  have h1 {δ : ι → F'.imaginaryForms.jets} (hδ : Tendsto δ l (𝓝 0)) :
      Tendsto (fun i => ‖F'.imaginaryForms.jetValue (δ i)‖ₑ) l (𝓝 0) := by
    simpa using ((F'.imaginaryForms.jetValue.continuous.tendsto 0).comp hδ).enorm
  have h2 := (h1 hδ).add (h1 hδ₁)
  rw [add_zero] at h2
  have h3 : (0 : ℝ≥0∞) < min ε (ε ^ 2) := by positivity
  filter_upwards [hA (1 / 2) (by norm_num), hB (1 / 2) (by norm_num), h2.eventually_le_const h3,
    hr.eventually_gt_atTop 2] with i hAi hBi hi hri
  obtain ⟨d, hd, -, hd1, hd2⟩ := hAi
  obtain ⟨d', hd', -, hd1', hd2'⟩ := hBi
  set f : L → ℝ := fun x => ‖d x‖ + ‖d' x‖
  set U : Set (M i) := {y | (X i).time y < 1}
  have hfm : AEStronglyMeasurable f T'.volume :=
    (hd.isSmooth.continuous_norm.add hd'.isSmooth.continuous_norm).aestronglyMeasurable
  have h4 (y : M i) : ‖U.indicator ((F i).gaugeTransform (g ∘ (X i).left.symm) (A i)) y -
      U.indicator (B i) y‖ ≤ (X i).left.symm.source.indicator (f ∘ (X i).left.symm) y := by
    by_cases hy : y ∈ U
    · have hy' : (X i).time y < 1 := hy
      have h5 : y ∈ (X i).left.target := by
        rw [(X i).isNeckHalf_left.target_eq]
        exact hy'.trans (by linarith)
      have h6 : (X i).left ((X i).left.symm y) = y := (X i).left.right_inv h5
      have h7 : s ((X i).left.symm y) < 7 / 4 * r i := by
        have h8 : (X i).left.symm y ∈ (X i).left.source := (X i).left.map_target h5
        rw [(X i).isNeckHalf_left.source_eq] at h8
        have h9 := (X i).isNeckHalf_left.apply_eq _ h8
        rw [h6] at h9
        linarith
      rw [indicator_of_mem hy, indicator_of_mem hy, indicator_of_mem (by exact h5),
        QuaternionBundle.gaugeTransform_comp (hF' i) hg h5]
      have h8 := hd2 _ h7
      have h9 := hd2' _ h7
      rw [h6, ← hga] at h9
      rw [h9, ← sub_sub]
      refine (norm_sub_le _ _).trans (add_le_add ?_ (toForm.norm_map _).le)
      rw [QuaternionBundle.norm_gaugeTransform_sub_gaugeTransform (hg.2 _), Function.comp_apply, h8,
        add_sub_cancel_left, toForm.norm_map]
    · rw [indicator_of_notMem hy, indicator_of_notMem hy, sub_zero, norm_zero]
      exact indicator_nonneg (fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) _
  have h5 (p : ℝ≥0∞) : eLpNorm (fun y => U.indicator ((F i).gaugeTransform
      (g ∘ (X i).left.symm) (A i)) y - U.indicator (B i) y) p (T i).volume ≤
        eLpNorm f p T'.volume :=
    (eLpNorm_mono_real h4).trans (((hF' i).symm.eLpNorm_indicator_comp hfm).trans_le
      (eLpNorm_indicator_le _))
  have h6 {δ : F'.imaginaryForms.jets} {d : L → ImaginaryForm 4}
      (hd : F'.imaginaryForms.IsJet δ.1 d) :
      eLpNorm (fun x => ‖d x‖) 2 T'.volume = ‖F'.imaginaryForms.jetValue δ‖ₑ := by
    rw [eLpNorm_norm, Lp.enorm_def]
    exact eLpNorm_congr_ae hd.fst_ae_eq.symm
  have h7 : eLpNorm f 2 T'.volume ≤ min ε (ε ^ 2) :=
    (eLpNorm_add_le hd.isSmooth.continuous_norm.aestronglyMeasurable
      hd'.isSmooth.continuous_norm.aestronglyMeasurable one_le_two).trans
        ((congrArg₂ _ (h6 hd) (h6 hd')).trans_le hi)
  have h8 (x : L) : f x ≤ 1 := by linarith [hd1 x, hd1' x]
  refine ⟨⟨1, fun y => (h4 y).trans (indicator_le' (fun _ _ => h8 _) (fun _ _ => zero_le_one) y)⟩,
    fun p hp => (h5 p).trans ?_, fun x hx => absurd (mem_univ x) hx⟩
  rcases hp with rfl | rfl
  · exact h7.trans (ENNReal.coe_le_coe.2 (min_le_left _ _))
  · refine (eLpNorm_four_le fun x => ?_).trans
      ((ENNReal.rpow_le_rpow (h7.trans (ENNReal.coe_le_coe.2 (min_le_right _ _)))
        (by norm_num)).trans_eq ?_)
    · rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact h8 x
    · rw [ENNReal.coe_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num

/-- **Equivalent pairs give the same connections** on long necks. -/
theorem LongNeck.eventually_exists_isClose_glue [FiniteDimensional ℝ E₂] [MeasurableSpace E₂]
    [BorelSpace E₂] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I₁ L]
    [SigmaCompactSpace L] [T2Space L] [BoundarylessManifold I₂ R] [SigmaCompactSpace R] [T2Space R]
    [∀ i, T2Space (M i)] [J.Boundaryless] [Finite η] [Finite κ] (hr : Tendsto r l atTop)
    (hX : ∀ i, (X i).JoinsEnds (F i) W' W'') (ha : F'.IsConnection a) (hb : F''.IsConnection b)
    (hab : W'.AreMatched W'' a b) (hab₁ : W'.AreMatched W'' a₁ b₁)
    (h : W'.IsJointlyEquivalent W'' (a, b) (a₁, b₁)) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∀ᶠ i in l, ∃ u ∈ (F i).gaugeGroup,
      (T i).IsClose univ ((F i).gaugeTransform u ((X i).glue a b)) ((X i).glue a₁ b₁) δ := by
  obtain ⟨g, hg, h, hh, hgh, hga, hhb⟩ := h
  change F'.gaugeTransform g a = a₁ at hga
  change F''.gaugeTransform h b = b₁ at hhb
  obtain ⟨V, hV⟩ := exists_volume_le hX
  obtain ⟨⟨δ₁, h1, h1'⟩, δ₂, h2, h2'⟩ := hab.exists_isNear_glue hr hX
  obtain ⟨⟨δ₃, h3, h3'⟩, δ₄, h4, h4'⟩ := hab₁.exists_isNear_glue hr hX
  have hε : 0 < δ / 8 := by positivity
  set δ' : ℝ≥0 := min (1 / 2) (δ / (16 * (1 + V)))
  have hδ' : 0 < δ' := by positivity
  obtain ⟨c, hc⟩ := hgh δ' hδ'
  have ha₁ : F'.IsConnection a₁ := hga ▸ ha.gaugeTransform hg
  have hb₁ : F''.IsConnection b₁ := hhb ▸ hb.gaugeTransform hh
  filter_upwards [eventually_isClose_indicator hr (fun i => (hX i).isIdentification_left) h1 h1' h3
    h3' hg hga hε, eventually_isClose_indicator (X := fun i => (X i).swap) hr
      (fun i => (hX i).isIdentification_right) h2 h2' h4 h4' hh hhb hε,
    hr.eventually_gt_atTop (max 1 c)] with i hi hi' hri
  obtain ⟨hr1, hrc⟩ := max_lt_iff.1 hri
  have h5 {y : M i} (hy : (X i).time y < r i) : y ∈ (X i).left.target := by
    rwa [(X i).isNeckHalf_left.target_eq]
  have h6 {y : M i} (hy : -(X i).time y < r i) : y ∈ (X i).right.target := by
    rwa [(X i).isNeckHalf_right.target_eq]
  have h7 (y : M i) (hy : |(X i).time y - 0| < 1) :
      ‖(g ∘ (X i).left.symm) y - (h ∘ (X i).right.symm) y‖ ≤ δ' := by
    rw [sub_zero, abs_lt] at hy
    have h8 := h5 (hy.2.trans hr1)
    have h9 : (X i).left ((X i).left.symm y) = y := (X i).left.right_inv h8
    have h10 : (X i).left.symm y ∈ (X i).left.source := (X i).left.map_target h8
    rw [(X i).isNeckHalf_left.source_eq] at h10
    have h11 := (X i).isNeckHalf_left.apply_eq _ h10
    rw [h9] at h11
    obtain ⟨k, t, z, ht, h12, h13, h14⟩ := (hX i).exists_map_eq
      (x := (X i).left.symm y) (by linarith) h10
    rw [h9] at h14
    rw [Function.comp_apply, Function.comp_apply, h14, ← h12]
    exact hc k t _ z (by linarith) (by linarith)
  have h8 : {y | (X i).swap.time y < 1} = {y | 0 - 1 < (X i).time y} := by
    ext y
    show -(X i).time y < 1 ↔ 0 - 1 < (X i).time y
    rw [neg_lt, zero_sub]
  rw [h8] at hi'
  obtain ⟨u, hu, hu'⟩ := QuaternionBundle.exists_isClose_of_halves (c := 0)
    (u := g ∘ (X i).left.symm) (v := h ∘ (X i).right.symm) (X i).isNeckTime
    ((X i).isConnection_glue (hX i).isIdentification_left (hX i).isIdentification_right ha hb)
    ((X i).isConnection_glue (hX i).isIdentification_left (hX i).isIdentification_right ha₁ hb₁)
    (fun y hy => QuaternionBundle.isSmoothAt_comp_symm (hX i).isIdentification_left hg
      (h5 (by linarith)))
    (fun y hy => QuaternionBundle.isSmoothAt_comp_symm (hX i).isIdentification_right hh
      (h6 (by linarith)))
    (min_le_left _ _ : δ' ≤ 1 / 2) h7 (by simpa using hi) hi' (hV i hr1)
  refine ⟨u, hu, hu'.mono subset_rfl ?_⟩
  have h9 : δ' * (1 + V) ≤ δ / 16 := by
    refine (mul_le_mul_left (min_le_right _ _) _).trans_eq ?_
    field_simp
  norm_cast
  calc 4 * (δ / 8) + 8 * (δ' * (1 + V)) ≤ 4 * (δ / 8) + 8 * (δ / 16) := by gcongr
    _ = δ := by ring

end FurtherProofs.InstantonKnot
