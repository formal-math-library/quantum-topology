/-
Cut-off functions on a wide strip with barriers.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.EdgeCutoffs
import Canon.Lemmas.FloerAnalysis.SquareStrip.PageCutoffs
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.HighBarrier

/-!
# Cut-off functions on wide strips

A function on a wide strip can be cut off near finitely many points, and behind the barriers of the
walls. The operator of the strip controls the errors.

## Main results

* `FloerAnalysis.exists_integral_sub_cutStrip_le`: the part that is cut off.
* `FloerAnalysis.exists_cutoffs_wideOperator`: cut-off functions with small derivatives.
-/

open MeasureTheory Set Filter Complex Topology
open scoped BoundedContinuousFunction ContDiff
open FurtherProofs.InstantonKnot

noncomputable section

namespace FloerAnalysis

/-- Cut-off functions of one variable with bounds for the derivative. -/
private theorem exists_cutoff : ∃ M : ℝ, 0 ≤ M ∧ ∀ r > 0, ∀ x y : ℝ, ∃ η : ℝ → ℝ,
    ContDiff ℝ ∞ η ∧ (∀ s, η s ∈ Icc 0 1) ∧ (∀ s ∈ Icc x y, η s = 1) ∧
      (∀ s ∉ Icc (x - r) (y + r), η s = 0) ∧ ∀ s, |deriv η s| ≤ M / r := by
  have hχ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨M, hM⟩ : ∃ M, ∀ s, |deriv Real.smoothTransition s| ≤ M := by
    have h1 : HasCompactSupport (deriv Real.smoothTransition) := by
      refine .intro (K := Icc 0 1) isCompact_Icc fun s hs => ?_
      rcases lt_or_ge s 0 with h | h
      · have h2 : Real.smoothTransition =ᶠ[𝓝 s] fun _ => 0 :=
          eventually_of_mem (Iio_mem_nhds h) fun t ht =>
            Real.smoothTransition.zero_of_nonpos ht.le
        rw [h2.deriv_eq, deriv_const]
      · have h2 : Real.smoothTransition =ᶠ[𝓝 s] fun _ => 1 :=
          eventually_of_mem (Ioi_mem_nhds (not_le.1 fun h' => hs ⟨h, h'⟩)) fun t ht =>
            Real.smoothTransition.one_of_one_le ht.le
        rw [h2.deriv_eq, deriv_const]
    exact (hχ.continuous_deriv (by simp)).bounded_above_of_compact_support h1
  refine ⟨2 * M, mul_nonneg zero_le_two ((abs_nonneg _).trans (hM 0)), fun r hr x y =>
    ⟨fun s => Real.smoothTransition ((s - x) / r + 1) * Real.smoothTransition ((y - s) / r + 1),
      (hχ.comp (by fun_prop)).mul (hχ.comp (by fun_prop)), fun s => ⟨?_, ?_⟩, fun s hs => ?_,
        fun s hs => ?_, fun s => ?_⟩⟩
  · exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  · exact mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)
  · have h1 := div_nonneg (sub_nonneg.2 hs.1) hr.le
    have h2 := div_nonneg (sub_nonneg.2 hs.2) hr.le
    beta_reduce
    rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith), one_mul]
  · rcases le_or_gt (x - r) s with h | h
    · have h1 : (y - s) / r ≤ -1 :=
        (div_le_iff₀ hr).2 (by linarith [lt_of_not_ge fun h' => hs ⟨h, h'⟩])
      beta_reduce
      rw [Real.smoothTransition.zero_of_nonpos (x := (y - s) / r + 1) (by linarith), mul_zero]
    · have h1 : (s - x) / r ≤ -1 := (div_le_iff₀ hr).2 (by linarith)
      beta_reduce
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · have h1 (t : ℝ) := (hχ.differentiable (by simp) t).hasDerivAt
    have h2 : HasDerivAt (fun s => Real.smoothTransition ((s - x) / r + 1) *
        Real.smoothTransition ((y - s) / r + 1)) _ s :=
      ((h1 _).comp s ((((hasDerivAt_id' s).sub_const x).div_const r).add_const 1)).mul
        ((h1 _).comp s ((((hasDerivAt_id' s).const_sub y).div_const r).add_const 1))
    have h3 {t u v : ℝ} (ht : |t| ≤ 1 / r) (hv : |v| ≤ 1) (hu : |u| ≤ M) : |u * t * v| ≤ M / r := by
      rw [abs_mul, abs_mul, ← mul_one (M / r), div_eq_mul_one_div]
      have h4 := (abs_nonneg u).trans hu
      exact mul_le_mul (mul_le_mul hu ht (abs_nonneg _) h4) hv (abs_nonneg _) (by positivity)
    have h4 (t : ℝ) : |Real.smoothTransition t| ≤ 1 := by
      rw [abs_of_nonneg (Real.smoothTransition.nonneg t)]
      exact Real.smoothTransition.le_one t
    have h5 : |1 / r| ≤ 1 / r := (abs_of_pos (by positivity)).le
    rw [h2.deriv, Function.comp_apply, mul_comm (Real.smoothTransition _) (_ * _), mul_div_assoc,
      two_mul]
    refine (abs_add_le _ _).trans (add_le_add (h3 h5 (h4 _) (hM _)) (h3 ?_ (h4 _) (hM _)))
    rwa [neg_div, abs_neg]

/-- The part that is cut off. -/
private theorem norm_sub_cutStrip_sq_le {d : ℕ} {η : Fin d → ℝ → ℝ} {τ : ℂ → ℝ}
    (a : ℂ → EuclideanSpace ℂ (Fin d)) {z : ℂ} {C : ℝ} (h : ∀ j, |1 - η j z.re * τ z| ≤ C) :
    ‖a z - cutStrip η τ a z‖ ^ 2 ≤ C ^ 2 * ‖a z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 : (a z - cutStrip η τ a z) j = (1 - η j z.re * τ z) • a z j := by
    simp [cutStrip, sub_smul]
  rw [h1, norm_smul, Real.norm_eq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (h j) 2) (sq_nonneg _)

/-- A continuous function that vanishes where a test function does is integrable. -/
private theorem integrable_of_test {d : ℕ} {α β : ℝ} {a : ℂ → EuclideanSpace ℂ (Fin d)}
    (ha : IsStripTest α β a) {f : ℂ → ℝ} (hf : Continuous f) (h : ∀ z, a z = 0 → f z = 0) :
    Integrable f :=
  hf.integrable_of_hasCompactSupport (.intro ha.hasCompactSupport fun z hz =>
    h z (image_eq_zero_of_notMem_tsupport hz))

/-- The function that measures a cut-off function is integrable. -/
private theorem integrable_cutoff {d : ℕ} {α β : ℝ} {a : ℂ → EuclideanSpace ℂ (Fin d)}
    (ha : IsStripTest α β a) {θ : ℂ → ℝ} (hθ : ContDiff ℝ ∞ θ) :
    Integrable fun z => (‖fderiv ℝ θ z‖ ^ 2 + (1 - θ z) ^ 2) * ‖a z‖ ^ 2 := by
  have h1 := hθ.continuous_fderiv (by simp)
  have h2 := hθ.continuous
  have h3 := ha.contDiff.continuous
  exact integrable_of_test ha (by fun_prop) fun z hz => by simp [hz]

/-- What holds near finitely many points holds at small distances from them. -/
private theorem exists_forall_mem_thickening {Z : Set ℂ} (hZ : Z.Finite) {P : ℂ → Prop}
    (h : ∀ z ∈ Z, ∀ᶠ x in 𝓝 z, P x) : ∃ ρ > 0, ∀ z ∈ Metric.thickening ρ Z, P z := by
  obtain ⟨ρ, hρ, hρP⟩ := hZ.isCompact.exists_thickening_subset_open
    (isOpen_interior (s := {z | P z})) fun z hz => mem_interior_iff_mem_nhds.2 (h z hz)
  exact ⟨ρ, hρ, fun z hz => (interior_subset (hρP hz) : z ∈ {z | P z})⟩

/-- **Functions that are cut off** near finitely many points of the page, and behind the edges,
change little in the mean square. -/
theorem exists_integral_sub_cutStrip_le (d : ℕ) {K κ A ε : ℝ} (hK : 0 < K) (hκ : 0 < κ) (hA : 0 ≤ A)
    (hε : 0 < ε) : ∃ L₀ > 0, ∀ Z : Set ℂ, Z.Finite → (∀ z ∈ Z, z.re ∈ Ioo (0 : ℝ) 1) → ∃ δ > 0,
    ∀ {r α β : ℝ} {B : Fin d → Set ℝ} {m m' c c' : Fin d → ℝ × ℝ →ᵇ ℝ}
      {S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
      {p q : Fin d → Bool → ℝ} {η : Fin d → ℝ → ℝ} {τ : ℂ → ℝ} {a : ℂ → EuclideanSpace ℂ (Fin d)},
      0 < r → α ∈ Icc (-L₀) 0 → β ∈ Icc 1 (1 + L₀) →
      (∀ j, IsSlowWall K κ r α β (B j) (m j) (m' j) (c j) (c' j)) → ‖S‖ ≤ A →
      (∀ j, p j false ≤ 0 ∧ 1 ≤ p j true) → IsEdgeCutoff p q η → IsPointCutoff δ Z τ →
      IsStripTest α β a →
        ∫ z in {z : ℂ | z.re ∈ Icc α β}, ‖a z - cutStrip η τ a z‖ ^ 2 ≤
          ε * ∫ z in {z : ℂ | z.re ∈ Icc α β}, (‖wideOperator S m c a z‖ ^ 2 + ‖a z‖ ^ 2) := by
  obtain ⟨C₁, -, h1⟩ := exists_integral_timeDeriv_le d hK hκ hA
  obtain ⟨L₁, hL₁, h1⟩ := h1 (ε / 2) (half_pos hε)
  refine ⟨L₁, hL₁, fun Z hZ hZ1 => ?_⟩
  obtain ⟨θ, hθ, -, hθZ, -, h3⟩ := exists_cutoff_wideOperator d hZ hZ1 A one_pos (half_pos hε)
  obtain ⟨δ, hδ, hδθ⟩ := exists_forall_mem_thickening hZ hθZ
  refine ⟨δ, hδ, fun {r α β B m m' c c' S p q η τ a} hr hα hβ hw hS hp hη hτ ha => ?_⟩
  replace h3 := h3 hα.2 hβ.1 hS (fun j s hs t => ((hw j).isThinWall t).page hs) ha
  have hτθ (z : ℂ) : (1 - τ z) ^ 2 ≤ (1 - θ z) ^ 2 := by
    by_cases hz : z ∈ Metric.thickening δ Z
    · have h4 := hτ.mem_Icc z
      rw [hδθ z hz, sub_zero, one_pow]
      exact pow_le_one₀ (by linarith [h4.2]) (by linarith [h4.1])
    · rw [hτ.eq_one hz, sub_self, zero_pow two_ne_zero]
      exact sq_nonneg _
  have hmeas {s : Set ℝ} (hs : MeasurableSet s) : MeasurableSet {z : ℂ | z.re ∈ s} :=
    hs.preimage measurable_re
  have h5 := (h1 hr le_rfl hα hβ hw hS ha).2
  have hac := ha.contDiff.continuous
  have h6 : Integrable ({z : ℂ | z.re ∈ Icc α β \ Icc 0 1}.indicator fun z => ‖a z‖ ^ 2) :=
    (integrable_of_test ha (f := fun z => ‖a z‖ ^ 2) (by fun_prop)
      fun z hz => by simp [hz]).indicator (hmeas (measurableSet_Icc.diff measurableSet_Icc))
  refine (integral_mono_of_nonneg (.of_forall fun z => sq_nonneg _)
    (h6.add (integrable_cutoff ha hθ)).integrableOn
      ((ae_restrict_mem (hmeas measurableSet_Icc)).mono fun z hz => ?_)).trans
        ((setIntegral_le_integral (h6.add (integrable_cutoff ha hθ)) (.of_forall fun z => ?_)).trans
          ?_)
  · by_cases hz1 : z.re ∈ Icc (0 : ℝ) 1
    · have h7 := norm_sub_cutStrip_sq_le (η := η) (τ := τ) a (z := z) (C := |1 - τ z|)
        fun j => by rw [hη.eq_one ⟨(hp j).1.trans hz1.1, hz1.2.trans (hp j).2⟩, one_mul]
      rw [sq_abs] at h7
      refine h7.trans (le_trans ?_ (le_add_of_nonneg_left (indicator_nonneg
        (fun _ _ => sq_nonneg _) z)))
      exact mul_le_mul_of_nonneg_right ((hτθ z).trans (le_add_of_nonneg_left (sq_nonneg _)))
        (sq_nonneg _)
    · have h7 := norm_sub_cutStrip_sq_le (η := η) (τ := τ) a (z := z) (C := 1) fun j => by
        have h8 := hη.mem_Icc j z.re
        have h9 := mul_nonneg h8.1 (hτ.mem_Icc z).1
        have h10 := mul_le_one₀ h8.2 (hτ.mem_Icc z).1 (hτ.mem_Icc z).2
        rw [abs_le]
        constructor <;> linarith
      rw [one_pow, one_mul] at h7
      refine h7.trans (le_trans (le_of_eq ?_) (le_add_of_nonneg_right (by positivity)))
      exact (indicator_of_mem (show z ∈ {z : ℂ | z.re ∈ Icc α β \ Icc 0 1} from ⟨hz, hz1⟩)
        fun z => ‖a z‖ ^ 2).symm
  · exact add_nonneg (indicator_nonneg (fun _ _ => sq_nonneg _) z) (by positivity)
  · rw [integral_add' h6 (integrable_cutoff ha hθ), integral_indicator
      (hmeas (measurableSet_Icc.diff measurableSet_Icc))]
    linarith

/-- **Cut-off functions on a wide strip** that change the operator little, up to the values of the
operator behind the barriers. The barriers are as high as `ε` needs, whatever the scale `r` is. -/
theorem exists_cutoffs_wideOperator (d : ℕ) {K κ A : ℝ} (hK : 0 < K) (hκ : 0 < κ) :
    ∃ L₀ > 0, ∀ ε > 0, ∃ h₀ r₀ : ℝ, 0 < r₀ ∧ ∀ {δ : ℝ} {Z : Set ℂ} {τ : ℂ → ℝ}, Z.Finite →
      (∀ z ∈ Z, z.re ∈ Ioo (0 : ℝ) 1) → IsPointCutoff δ Z τ → ∀ ε' > 0, ∃ τ₂ : ℂ → ℝ,
        (ContDiff ℝ ∞ τ₂ ∧ (∀ z, τ₂ z ∈ Icc 0 1) ∧ (∀ z ∈ Z, ∀ᶠ x in 𝓝 z, τ₂ x = 0) ∧
          (∀ z, τ z ≠ 0 → τ₂ z = 1) ∧ ∀ z : ℂ, z.re ∉ Ioo 0 1 → τ₂ z = 1) ∧
      ∀ {r α β : ℝ} {B : Fin d → Set ℝ} {m m' c c' : Fin d → ℝ × ℝ →ᵇ ℝ}
        {S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
        {p q q' : Fin d → Bool → ℝ}, 0 < r → r ≤ r₀ → α ∈ Icc (-L₀) 0 → β ∈ Icc 1 (1 + L₀) →
        (∀ j, IsSlowWall K κ r α β (B j) (m j) (m' j) (c j) (c' j)) →
        (∀ j, IsHighWall r α β (B j) (m j) (q j) (q' j)) → ‖S‖ ≤ A →
        HasBarriers r α β h₀ m c p q q' → ∃ (η₂ : Fin d → ℝ → ℝ) (C : ℝ),
          (∀ j, ContDiff ℝ ∞ (η₂ j) ∧ (∀ s, η₂ j s ∈ Icc 0 1) ∧
            (∀ s ∈ Icc (q' j false) (q' j true), η₂ j s = 1) ∧
            ∀ s ∉ Icc (q' j false - r / 2) (q' j true + r / 2), η₂ j s = 0) ∧
          ∀ a : ℂ → EuclideanSpace ℂ (Fin d), IsStripTest α β a →
            let E := ∫ z in {z : ℂ | z.re ∈ Icc α β}, (‖wideOperator S m c a z‖ ^ 2 + ‖a z‖ ^ 2)
            ∫ z in {z : ℂ | z.re ∈ Icc α β}, ∑ j, deriv (η₂ j) z.re ^ 2 * ‖a z j‖ ^ 2 ≤
              ε * E + C * ∑ j, ∫ z in {z : ℂ | z.re ∈ Icc α β \ Ioo (q j false) (q j true)},
                ‖wideOperator S m c a z j‖ ^ 2 ∧
            ∫ z in {z : ℂ | z.re ∈ Icc α β}, ‖fderiv ℝ τ₂ z‖ ^ 2 * ‖a z‖ ^ 2 ≤ ε' * E := by
  obtain ⟨L₀, hL₀, h1⟩ := exists_integral_behind_le d (A := A) hK hκ
  obtain ⟨M, hM, hη⟩ := exists_cutoff
  refine ⟨L₀, hL₀, fun ε hε => ?_⟩
  obtain ⟨h₀, r₀, hr₀, h1⟩ := h1 (ε / (4 * (d * M ^ 2) + 1)) (by positivity)
  refine ⟨h₀, r₀, hr₀, fun {δ Z τ} hZ hZ1 hτ ε' hε' => ?_⟩
  obtain ⟨ρ, hρ, hρτ⟩ := exists_forall_mem_thickening hZ fun z hz =>
    (hτ.eventually_eq_zero hz).and ((isOpen_Ioo.preimage continuous_re).mem_nhds (hZ1 z hz))
  obtain ⟨τ₂, hτ₂, hτ₂1, hτ₂Z, hτ₂ρ, h2⟩ := exists_cutoff_wideOperator d hZ hZ1 A hρ hε'
  refine ⟨τ₂, ⟨hτ₂, hτ₂1, hτ₂Z, fun z hz => hτ₂ρ z fun h => hz (hρτ z h).1,
    fun z hz => hτ₂ρ z fun h => hz (hρτ z h).2⟩,
    fun {r α β B m m' c c' S p q q'} hr hr' hα hβ hw hm hS hb => ?_⟩
  choose η₂ hη₂ hη₂1 hη₂q hη₂r hη₂M using fun j : Fin d =>
    hη (r / 2) (half_pos hr) (q' j false) (q' j true)
  refine ⟨η₂, 16 * M ^ 2, fun j => ⟨hη₂ j, hη₂1 j, hη₂q j, hη₂r j⟩, fun a ha => ?_⟩
  intro E
  have hE : 0 ≤ E := integral_nonneg fun z => by positivity
  have hmeas {s : Set ℝ} (hs : MeasurableSet s) : MeasurableSet {z : ℂ | z.re ∈ s} :=
    hs.preimage measurable_re
  have hac := ha.contDiff.continuous
  refine ⟨?_, ?_⟩
  · let F (j : Fin d) : ℝ := ∫ z in {z : ℂ | z.re ∈ Icc α β \ Ioo (q j false) (q j true)},
      ‖wideOperator S m c a z j‖ ^ 2
    have h3 (j : Fin d) : Integrable fun z => deriv (η₂ j) z.re ^ 2 * ‖a z j‖ ^ 2 := by
      have h4 := (hη₂ j).continuous_deriv (by simp)
      exact integrable_of_test ha (by fun_prop) fun z hz => by simp [hz]
    have h4 (j : Fin d) : ∫ z in {z : ℂ | z.re ∈ Icc α β}, deriv (η₂ j) z.re ^ 2 * ‖a z j‖ ^ 2 ≤
        4 * M ^ 2 * (ε / (4 * (d * M ^ 2) + 1) * E + 4 * F j) := by
      have h5 : MeasurableSet {z : ℂ | z.re ∈ Icc α β \ Ioo (q' j false) (q' j true)} :=
        hmeas (measurableSet_Icc.diff measurableSet_Ioo)
      have h6 : Integrable fun z => (M / (r / 2)) ^ 2 * ‖a z j‖ ^ 2 :=
        integrable_of_test ha (by fun_prop) fun z hz => by simp [hz]
      have h7 : ∫ z in {z : ℂ | z.re ∈ Icc α β}, deriv (η₂ j) z.re ^ 2 * ‖a z j‖ ^ 2 ≤
          ∫ z in {z : ℂ | z.re ∈ Icc α β \ Ioo (q' j false) (q' j true)},
            (M / (r / 2)) ^ 2 * ‖a z j‖ ^ 2 := by
        rw [← integral_indicator h5]
        refine (setIntegral_mono_on (h3 j).integrableOn (h6.indicator h5).integrableOn
          (hmeas measurableSet_Icc) fun z hz => ?_).trans
            (setIntegral_le_integral (h6.indicator h5) (.of_forall fun z =>
              indicator_nonneg (fun _ _ => by positivity) z))
        by_cases hz' : z.re ∈ Ioo (q' j false) (q' j true)
        · have h8 : η₂ j =ᶠ[𝓝 z.re] fun _ => 1 :=
            eventually_of_mem (Icc_mem_nhds hz'.1 hz'.2) (hη₂q j)
          rw [h8.deriv_eq, deriv_const, zero_pow two_ne_zero, zero_mul]
          exact indicator_nonneg (fun _ _ => by positivity) z
        · rw [indicator_of_mem (show z ∈ {z : ℂ | z.re ∈ Icc α β \ Ioo (q' j false) (q' j true)}
            from ⟨hz, hz'⟩)]
          exact mul_le_mul_of_nonneg_right
            (sq_le_sq' (abs_le.1 (hη₂M j z.re)).1 (abs_le.1 (hη₂M j z.re)).2) (sq_nonneg _)
      rw [integral_const_mul] at h7
      refine h7.trans ((mul_le_mul_of_nonneg_left (h1 hr hr' hα hβ hw hm hS hb ha j)
        (sq_nonneg _)).trans_eq ?_)
      field_simp
      ring
    rw [integral_finsetSum _ fun j _ => (h3 j).integrableOn]
    refine (Finset.sum_le_sum fun j _ => h4 j).trans ?_
    have h5 : ∑ j, 4 * M ^ 2 * (ε / (4 * (d * M ^ 2) + 1) * E + 4 * F j) =
        4 * (d * M ^ 2) / (4 * (d * M ^ 2) + 1) * (ε * E) + 16 * M ^ 2 * ∑ j, F j := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum _ F 4]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring
    rw [h5]
    exact add_le_add_left (mul_le_of_le_one_left (by positivity)
      ((div_le_one (by positivity)).2 (by linarith))) _
  · refine (integral_mono_of_nonneg (.of_forall fun z => by positivity)
      (integrable_cutoff ha hτ₂).integrableOn (.of_forall fun z => ?_)).trans
        ((setIntegral_le_integral (integrable_cutoff ha hτ₂) (.of_forall fun z => ?_)).trans
          (h2 hα.2 hβ.1 hS (fun j s hs t => ((hw j).isThinWall t).page hs) ha))
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
    · positivity

end FloerAnalysis
