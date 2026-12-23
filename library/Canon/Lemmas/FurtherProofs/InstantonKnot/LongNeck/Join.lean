/-
A gauge transformation of a manifold with a neck from those of both halves.
-/
import Canon.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.Close
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.Patching
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Connection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Basic

/-!
# Joining gauge transformations on a neck

On a manifold with a neck let gauge transformations of the halves carry a connection `A` nearly to a
connection `B`, and let them nearly agree somewhere in the neck.  Then a gauge transformation of the
whole manifold carries `A` nearly to `B`.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_section_of_halves`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.exists_gauge_of_halves`: the gauge transformation.
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_isClose_of_halves`: the distance in `L²`
  and in `L⁴`.
* `FurtherProofs.InstantonKnot.QuaternionBundle.gaugeTransform_comp`: gauge transformations of the
  halves on the whole manifold.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {σ : M → ℝ}

/-- Functions of the time do not change faster than on the line. -/
theorem MetricFrame.IsNeckTime.norm_gradient_comp_le (hσ : T.IsNeckTime σ) {p : ℝ → ℝ} {y : M}
    (hp : DifferentiableAt ℝ p (σ y)) :
    ‖(MetricBundle.trivial T ℝ).gradient (fun y => p (σ y)) y‖ ≤ |deriv p (σ y)| := by
  refine (abs_le_of_sq_le_sq' ?_ (abs_nonneg _)).2
  rw [PiLp.norm_sq_eq_of_L2, sq_abs]
  have h1 (i : Fin n) : ‖(MetricBundle.trivial T ℝ).gradient (fun y => p (σ y)) y i‖ ^ 2 =
      deriv p (σ y) ^ 2 * frameDeriv T.frame i σ y ^ 2 := by
    rw [MetricBundle.gradient_apply, MetricBundle.deriv_trivial, PropertyP.frameDeriv_comp_real hp
      (hσ.contMDiff.mdifferentiableAt (by simp)), Real.norm_eq_abs, sq_abs, mul_pow]
  simp only [h1, ← Finset.mul_sum]
  exact mul_le_of_le_one_right (sq_nonneg _) (hσ.sum_sq_frameDeriv_le y)

namespace QuaternionBundle

variable {F : QuaternionBundle T} {A B : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u v : M → ℍ[ℝ]}
  {c δ : ℝ}

/-- **Gauge transformations of the halves of a set which nearly agree in the neck** give one of the
whole set. -/
theorem exists_section_of_halves {S : Set M} (hσ : T.IsNeckTime σ) (hA : ∀ x i, (A x i).re = 0)
    (hB : ∀ x i, (B x i).re = 0) (hu : ∀ y ∈ S, σ y < c + 1 → F.IsSmoothAt u y ∧ ‖u y‖ = 1)
    (hv : ∀ y ∈ S, c - 1 < σ y → F.IsSmoothAt v y ∧ ‖v y‖ = 1) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    (huv : ∀ y ∈ S, |σ y - c| < 1 → ‖u y - v y‖ ≤ δ) :
    ∃ g : M → ℍ[ℝ], ∀ y ∈ S, (F.IsSmoothAt g y ∧ ‖g y‖ = 1) ∧ ‖F.gaugeTransform g A y - B y‖ ≤
      2 * {y | σ y < c + 1}.indicator (fun y => ‖F.gaugeTransform u A y - B y‖) y +
      2 * {y | c - 1 < σ y}.indicator (fun y => ‖F.gaugeTransform v A y - B y‖) y +
      {y | |σ y - c| < 1}.indicator (fun _ => 8 * δ) y := by
  have hσc := hσ.contMDiff.continuous
  -- the partition of unity
  set p : ℝ → ℝ := fun t => Real.smoothTransition (c + 1 / 2 - t)
  have hps : ContDiff ℝ ∞ p := Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have hp1 {t : ℝ} (ht : t ≤ c - 1 / 2) : p t = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have hp0 {t : ℝ} (ht : c + 1 / 2 ≤ t) : p t = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hpd (t : ℝ) : |deriv p t| ≤ {t | |t - c| < 1}.indicator (fun _ => 2) t := by
    by_cases ht : |t - c| < 1
    · rw [indicator_of_mem (by exact ht), show p = fun t => Real.smoothTransition (c + 1 / 2 - t)
        from rfl, deriv_comp_const_sub, abs_neg,
        abs_of_nonneg Real.smoothTransition.monotone.deriv_nonneg]
      exact Real.deriv_smoothTransition_le_two _
    · rw [indicator_of_notMem (by exact ht)]
      have h1 : ∃ b, p =ᶠ[𝓝 t] fun _ => b := by
        rcases lt_or_ge t c with h2 | h2
        · refine ⟨1, ?_⟩
          have h3 : t < c - 1 / 2 := by
            rw [abs_of_neg (by linarith)] at ht
            linarith
          filter_upwards [Iio_mem_nhds h3] with r hr using hp1 (le_of_lt hr)
        · refine ⟨0, ?_⟩
          have h3 : c + 1 / 2 < t := by
            rw [abs_of_nonneg (by linarith)] at ht
            linarith
          filter_upwards [Ioi_mem_nhds h3] with r hr using hp0 (le_of_lt hr)
      obtain ⟨b, hb⟩ := h1
      rw [hb.deriv_eq, deriv_const, abs_zero]
  set w : Bool → M → ℝ := fun b y => cond b (p (σ y)) (1 - p (σ y)) with hw
  have hpσ : ContMDiff I 𝓘(ℝ) ∞ fun y => p (σ y) := hps.comp_contMDiff hσ.contMDiff
  have hwl : tsupport (w true) ⊆ {y | σ y ≤ c + 1 / 2} :=
    closure_minimal (fun y hy => le_of_not_ge fun h' => hy (hp0 h'))
      (isClosed_le hσc continuous_const)
  have hwr : tsupport (w false) ⊆ {y | c - 1 / 2 ≤ σ y} :=
    closure_minimal (fun y hy => le_of_not_ge fun h' => hy (sub_eq_zero.2 (hp1 h').symm))
      (isClosed_le continuous_const hσc)
  have h01 (b : Bool) (y : M) : 0 ≤ w b y ∧ w b y ≤ 1 := by
    have h1 := Real.smoothTransition.nonneg (c + 1 / 2 - σ y)
    have h2 := Real.smoothTransition.le_one (c + 1 / 2 - σ y)
    cases b
    · exact ⟨sub_nonneg.2 h2, sub_le_self _ h1⟩
    · exact ⟨h1, h2⟩
  have hu1 (y : M) (hyS : y ∈ S) (hy : y ∈ tsupport (w true)) :=
    hu y hyS (by linarith [show σ y ≤ _ from hwl hy])
  have hv1 (y : M) (hyS : y ∈ S) (hy : y ∈ tsupport (w false)) :=
    hv y hyS (by linarith [show _ ≤ σ y from hwr hy])
  have h1 {a b : ℍ[ℝ]} (ha : ‖a‖ = 1) : ‖(1 : ℍ[ℝ])⁻¹ * 1 - a⁻¹ * b‖ = ‖a - b‖ := by
    have h0 : a ≠ 0 := norm_ne_zero_iff.1 (by rw [ha]; exact one_ne_zero)
    rw [inv_one, one_mul, show 1 - a⁻¹ * b = a⁻¹ * (a - b) by rw [mul_sub, inv_mul_cancel₀ h0],
      norm_mul, norm_inv, ha, inv_one, one_mul]
  have h2 (y : M) (hyS : y ∈ S) (hy : y ∈ tsupport (w true) ∩ tsupport (w false)) :
      ‖u y - v y‖ ≤ δ := by
    have h3 : σ y ≤ c + 1 / 2 := hwl hy.1
    have h4 : c - 1 / 2 ≤ σ y := hwr hy.2
    exact huv y hyS (abs_lt.2 ⟨by linarith, by linarith⟩)
  obtain ⟨g, hg⟩ := exists_section_of_pieces (F := F) (S := S) (w := w) (A := A) (B := B)
    (u := fun b => cond b u v) (v := fun _ _ => 1) hA hB (fun b => ⟨by
      cases b
      · exact contMDiff_const.sub hpσ
      · exact hpσ, fun y => (h01 b y).1⟩) (fun y => by simp [hw]) (fun b y hyS hy => ⟨by
        cases b
        · exact hv1 y hyS hy
        · exact hu1 y hyS hy, isSmooth_one.isSmoothAt y, norm_one⟩) hδ (fun a b y hyS hy => by
          cases a <;> cases b
          · exact (h1 (hv1 y hyS hy.1).2).trans_le (by simpa using hδ0)
          · exact ((h1 (hv1 y hyS hy.1).2).trans (norm_sub_rev _ _)).trans_le (h2 y hyS hy.symm)
          · exact (h1 (hu1 y hyS hy.1).2).trans_le (h2 y hyS hy)
          · exact (h1 (hu1 y hyS hy.1).2).trans_le (by simpa using hδ0))
  have h3 (b : Bool) (y : M) : ‖(MetricBundle.trivial T ℝ).gradient (w b) y‖ ≤
      {t | |t - c| < 1}.indicator (fun _ => 2) (σ y) := by
    have hpd' := hps.differentiable (by simp)
    cases b
    · refine (hσ.norm_gradient_comp_le (p := fun t => 1 - p t) ((hpd' _).const_sub 1)).trans ?_
      rw [deriv_const_sub, abs_neg]
      exact hpd _
    · exact (hσ.norm_gradient_comp_le (hpd' _)).trans (hpd _)
  refine ⟨g, fun y hyS => (hg y hyS).imp_right fun hgle => hgle.trans ?_⟩
  have h4 : F.gaugeTransform (fun _ => 1) B = B := gaugeTransform_one B
  have h5 : w true y * ‖F.gaugeTransform u A y - B y‖ ≤
      {y | σ y < c + 1}.indicator (fun y => ‖F.gaugeTransform u A y - B y‖) y := by
    by_cases hy : σ y < c + 1
    · rw [indicator_of_mem (by exact hy)]
      exact mul_le_of_le_one_left (norm_nonneg _) (h01 true y).2
    · rw [indicator_of_notMem (by exact hy), show w true y = 0 from hp0 (by linarith), zero_mul]
  have h6 : w false y * ‖F.gaugeTransform v A y - B y‖ ≤
      {y | c - 1 < σ y}.indicator (fun y => ‖F.gaugeTransform v A y - B y‖) y := by
    by_cases hy : c - 1 < σ y
    · rw [indicator_of_mem (by exact hy)]
      exact mul_le_of_le_one_left (norm_nonneg _) (h01 false y).2
    · rw [indicator_of_notMem (by exact hy), show w false y = 0 from
        sub_eq_zero.2 (hp1 (by linarith)).symm, zero_mul]
  rw [Fintype.sum_bool, Fintype.sum_bool, h4]
  have h7 := h3 true y
  have h8 := h3 false y
  have h9 : {y | |σ y - c| < 1}.indicator (fun _ => 8 * δ) y =
      2 * (2 * {t | |t - c| < 1}.indicator (fun _ => 2) (σ y) * δ) := by
    by_cases hy : |σ y - c| < 1
    · rw [indicator_of_mem (by exact hy), indicator_of_mem (by exact hy)]
      ring
    · rw [indicator_of_notMem (by exact hy), indicator_of_notMem (by exact hy), mul_zero, zero_mul,
        mul_zero]
  have h10 := mul_le_mul_of_nonneg_right (add_le_add h7 h8) hδ0
  rw [h9]
  simp only [cond_true, cond_false]
  linarith

/-- **Gauge transformations of the halves which nearly agree in the neck** give one of the whole
manifold. -/
theorem exists_gauge_of_halves (hσ : T.IsNeckTime σ) (hA : ∀ x i, (A x i).re = 0)
    (hB : ∀ x i, (B x i).re = 0) (hu : ∀ y, σ y < c + 1 → F.IsSmoothAt u y ∧ ‖u y‖ = 1)
    (hv : ∀ y, c - 1 < σ y → F.IsSmoothAt v y ∧ ‖v y‖ = 1) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    (huv : ∀ y, |σ y - c| < 1 → ‖u y - v y‖ ≤ δ) :
    ∃ g ∈ F.gaugeGroup, ∀ y, ‖F.gaugeTransform g A y - B y‖ ≤
      2 * {y | σ y < c + 1}.indicator (fun y => ‖F.gaugeTransform u A y - B y‖) y +
      2 * {y | c - 1 < σ y}.indicator (fun y => ‖F.gaugeTransform v A y - B y‖) y +
      {y | |σ y - c| < 1}.indicator (fun _ => 8 * δ) y := by
  obtain ⟨g, hg⟩ := exists_section_of_halves (S := univ) hσ hA hB (fun y _ => hu y)
    (fun y _ => hv y) hδ0 hδ fun y _ => huv y
  exact ⟨g, ⟨MetricBundle.isSmooth_iff.2 fun x => (hg x trivial).1.1, fun x =>
    (hg x trivial).1.2⟩, fun x => (hg x trivial).2⟩

/-- The norms in `L²` and in `L⁴` of a sum, one of whose terms is constant on a set. -/
theorem eLpNorm_le_of_halves {M V : Type*} [MeasurableSpace M] [NormedAddCommGroup V]
    {μ : Measure M} {f : M → V} {f₁ f₂ : M → ℝ} {S : Set M} {δ : ℝ≥0} {ε v p : ℝ≥0∞}
    (hp : p ∈ ({2, 4} : Set ℝ≥0∞)) (hf₁ : AEStronglyMeasurable f₁ μ)
    (hf₂ : AEStronglyMeasurable f₂ μ) (hS : MeasurableSet S)
    (h : ∀ y, ‖f y‖ ≤ 2 * f₁ y + 2 * f₂ y + S.indicator (fun _ => 8 * (δ : ℝ)) y)
    (h₁ : eLpNorm f₁ p μ ≤ ε) (h₂ : eLpNorm f₂ p μ ≤ ε) (hv : μ S ≤ v) :
    eLpNorm f p μ ≤ 4 * ε + 8 * (δ * (1 + v)) := by
  have hp1 : 1 ≤ p := by rcases hp with rfl | rfl <;> norm_num
  have h4 {f : M → ℝ} (h : eLpNorm f p μ ≤ ε) : eLpNorm (fun y => 2 * f y) p μ ≤ 2 * ε :=
    (eLpNorm_const_smul (2 : ℝ) _ p _).trans_le (mul_le_mul' (by simp [enorm]) h)
  have h5 : eLpNorm (S.indicator fun _ => 8 * (δ : ℝ)) p μ ≤ 8 * (δ * (1 + v)) := by
    have h6 {x : ℝ≥0∞} {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : x ^ r ≤ 1 + x := by
      rcases le_total x 1 with hx | hx
      · exact (ENNReal.rpow_le_one hx h0).trans le_self_add
      · exact (ENNReal.rpow_le_rpow_of_exponent_le hx h1).trans
          ((ENNReal.rpow_one x).trans_le le_add_self)
    have h7 : ‖8 * (δ : ℝ)‖ₑ = 8 * (δ : ℝ≥0∞) := by
      rw [enorm_mul, Real.enorm_of_nonneg δ.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      simp [enorm]
    refine (eLpNorm_indicator_const_le _ p).trans ?_
    rw [h7, mul_assoc]
    gcongr
    refine (h6 (by positivity) ?_).trans (add_le_add le_rfl hv)
    rcases hp with rfl | rfl <;> norm_num
  refine (eLpNorm_mono_real h).trans ((eLpNorm_add_le ((hf₁.const_mul 2).add (hf₂.const_mul 2))
    (aestronglyMeasurable_const.indicator hS) hp1).trans
      ((add_le_add ((eLpNorm_add_le (hf₁.const_mul 2) (hf₂.const_mul 2) hp1).trans
        (add_le_add (h4 h₁) (h4 h₂))) h5).trans_eq ?_))
  ring

section Close

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M]

/-- The distance of the transform from a connection on an open set is measurable. -/
theorem aestronglyMeasurable_indicator_norm_sub (hA : F.IsConnection A) (hB : F.IsConnection B)
    {S : Set M} (hS : IsOpen S) (hu : ∀ y ∈ S, F.IsSmoothAt u y ∧ ‖u y‖ = 1) :
    AEStronglyMeasurable (S.indicator fun y => ‖F.gaugeTransform u A y - B y‖) T.volume := by
  refine (aestronglyMeasurable_indicator_iff hS.measurableSet).2
    (ContinuousOn.aestronglyMeasurable (fun y hy => ?_) hS.measurableSet)
  have h1 := (hA.isSmoothAt_gaugeTransform ((hS.eventually_mem hy).mono hu)).1.add
    ((hB.1.isSmoothAt y).smul (contMDiffAt_const (c := -1)))
  have h2 := h1.continuousAt_norm.continuousWithinAt (s := S)
  simpa only [neg_smul, one_smul, ← sub_eq_add_neg] using h2

/-- **Connections which are close to each other on both halves** modulo gauge transformations are
so on the whole manifold, if the gauge transformations nearly agree in the neck. -/
theorem exists_isClose_of_halves (hσ : T.IsNeckTime σ) (hA : F.IsConnection A)
    (hB : F.IsConnection B) (hu : ∀ y, σ y < c + 1 → F.IsSmoothAt u y ∧ ‖u y‖ = 1)
    (hv : ∀ y, c - 1 < σ y → F.IsSmoothAt v y ∧ ‖v y‖ = 1) {δ : ℝ≥0} (hδ : δ ≤ 1 / 2)
    (huv : ∀ y, |σ y - c| < 1 → ‖u y - v y‖ ≤ δ) {ε V : ℝ≥0∞}
    (h₁ : T.IsClose univ ({y | σ y < c + 1}.indicator (F.gaugeTransform u A))
      ({y | σ y < c + 1}.indicator B) ε)
    (h₂ : T.IsClose univ ({y | c - 1 < σ y}.indicator (F.gaugeTransform v A))
      ({y | c - 1 < σ y}.indicator B) ε)
    (hV : T.volume {y | |σ y - c| < 1} ≤ V) :
    ∃ g ∈ F.gaugeGroup, T.IsClose univ (F.gaugeTransform g A) B (4 * ε + 8 * (δ * (1 + V))) := by
  obtain ⟨g, hg, hgle⟩ := exists_gauge_of_halves hσ hA.2 hB.2 hu hv δ.coe_nonneg hδ huv
  have hσc := hσ.contMDiff.continuous
  set S₁ := {y | σ y < c + 1}
  set S₂ := {y | c - 1 < σ y}
  set S₃ := {y | |σ y - c| < 1}
  have hS₁ : IsOpen S₁ := isOpen_lt hσc continuous_const
  have hS₂ : IsOpen S₂ := isOpen_lt continuous_const hσc
  have hS₃ : IsOpen S₃ := isOpen_lt (hσc.sub continuous_const).abs continuous_const
  have hm₁ := aestronglyMeasurable_indicator_norm_sub hA hB hS₁ hu
  have hm₂ := aestronglyMeasurable_indicator_norm_sub hA hB hS₂ hv
  have h3 {S : Set M} {w : M → ℍ[ℝ]} (y : M) :
      S.indicator (fun y => ‖F.gaugeTransform w A y - B y‖) y =
        ‖S.indicator (F.gaugeTransform w A) y - S.indicator B y‖ := by
    by_cases hy : y ∈ S
    · simp only [indicator_of_mem hy]
    · simp only [indicator_of_notMem hy, sub_zero, norm_zero]
  obtain ⟨C₁, hC₁⟩ := h₁.exists_norm_le
  obtain ⟨C₂, hC₂⟩ := h₂.exists_norm_le
  refine ⟨g, hg, ⟨2 * C₁ + 2 * C₂ + 8 * δ, fun y => (hgle y).trans ?_⟩, fun p hp => ?_,
    fun x hx => absurd (mem_univ x) hx⟩
  · rw [h3, h3]
    gcongr
    · exact hC₁ y
    · exact hC₂ y
    · exact indicator_le_self' (fun _ _ => by positivity) y
  · have h4 {S : Set M} {w : M → ℍ[ℝ]} (h : T.IsClose univ (S.indicator (F.gaugeTransform w A))
        (S.indicator B) ε) : eLpNorm (S.indicator fun y => ‖F.gaugeTransform w A y - B y‖) p
          T.volume ≤ ε :=
      (congrArg (eLpNorm · p _) (funext h3)).trans_le
        ((eLpNorm_norm _).trans_le (h.eLpNorm_le p hp))
    exact eLpNorm_le_of_halves hp hm₁ hm₂ hS₃.measurableSet hgle (h4 h₁) (h4 h₂) hV

end Close

section Piece

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] {T' : MetricFrame I' L n} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph L M} {u : L → ℍ[ℝ]} {y : M}

/-- **A gauge transformation of a piece** is a gauge transformation near the points of its image. -/
theorem isSmoothAt_comp_symm (h : F'.IsIdentification F.toMetricBundle j) (hu : u ∈ F'.gaugeGroup)
    (hy : y ∈ j.target) : F.IsSmoothAt (u ∘ j.symm) y ∧ ‖(u ∘ j.symm) y‖ = 1 :=
  ⟨(h.symm.isSmoothAt_comp_iff hy).2 (hu.1.isSmoothAt _), hu.2 _⟩

/-- **Transforms by a gauge transformation of a piece.** -/
theorem gaugeTransform_comp (h : F'.IsIdentification F.toMetricBundle j) (hu : u ∈ F'.gaugeGroup)
    (hy : y ∈ j.target) :
    F.gaugeTransform (u ∘ j.symm) A y = F'.gaugeTransform u (A ∘ j) (j.symm y) := by
  ext i : 1
  have h1 := h.symm.deriv_comp hy (hu.1.isDiffAt (j.symm y)) i
  rw [gaugeTransform_apply, gaugeTransform_apply, h1, Function.comp_apply, Function.comp_apply,
    j.right_inv hy]

end Piece

end QuaternionBundle

end FurtherProofs.InstantonKnot
