/-
Products of sections over the cylinder with functions of the time.
-/
import Canon.Lemmas.InstantonFloer.Admissible.SobolevSections.FirstOrder

/-!
# Functions of the time on the weighted Sobolev spaces

The product with a function of the time carries one weighted Sobolev space over the cylinder to
another one if the function is bounded, with its derivative, after the change of the weight.

## Main definitions

* `InstantonFloer.Admissible.timeMul`, `InstantonFloer.Admissible.classMul`: the products.
* `InstantonFloer.Admissible.IsWeightChange`: the functions that change the weight.

## Main results

* `InstantonFloer.Admissible.IsWeightChange.isImage`: the products and the extensions of operators.
* `InstantonFloer.Admissible.isWeightChange_exp`: exponential functions change the weight.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory
open InstantonWeb FurtherProofs.InstantonKnot.Official

noncomputable section

set_option maxSynthPendingDepth 3

namespace InstantonFloer.Admissible

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {P : BifoldBundle A} {ε ε' B : ℝ} {k : ℕ} {θ : ℝ → ℝ}

/-- The product of a section over the cylinder with the function `θ` of the time. -/
def timeMul (θ : ℝ → ℝ) : (ℝ → FramePair A) →ₗ[ℝ] ℝ → FramePair A where
  toFun u t := θ t • u t
  map_add' u v := funext fun t => smul_add (θ t) (u t) (v t)
  map_smul' c u := funext fun t => smul_comm (θ t) c (u t)

theorem valueAt_timeMul (θ : ℝ → ℝ) (u : ℝ → FramePair A) (i : A.Index) (q : ℝ × Coord 3) :
    valueAt (timeMul θ u) i q = θ q.1 • valueAt u i q := rfl

/-- The product of a section over the cylinder with a function of the time, up to null sets. -/
def classMul (θ : ℝ → ℝ) : SectionClass A →ₗ[ℝ] SectionClass A :=
  (nullPaths A).mapQ (nullPaths A) (timeMul θ) fun u hu i => by
    filter_upwards [hu i] with p hp
    rw [valueAt_timeMul, hp, smul_zero]

/-- Products with two functions whose product is one cancel. -/
theorem classMul_classMul {θ η : ℝ → ℝ} (h : ∀ t, η t * θ t = 1) (u : SectionClass A) :
    classMul η (classMul θ u) = u := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  refine congrArg Submodule.Quotient.mk (funext fun t => ?_)
  exact (smul_smul (η t) (θ t) (v t)).trans (by rw [h, one_smul])

theorem timeMul_mem_testSections (hθ : ContDiff ℝ ∞ θ) {φ : ℝ → FramePair A}
    (hφ : φ ∈ testSections P) : timeMul θ φ ∈ testSections P := by
  obtain ⟨R, hR⟩ := hφ.2.2
  exact ⟨fun t => (GaugeAnalysis.pairForms P).smul_mem _ (hφ.1 t), fun i =>
    ContDiffOn.smul (f := fun q : ℝ × Coord 3 => θ q.1) (hθ.comp contDiff_fst).contDiffOn
      (hφ.2.1 i), R, fun t ht => (congrArg (θ t • ·) (hR t ht)).trans (smul_zero _)⟩

/-- The function `θ` and its derivative are bounded by `B` after the change of the weight from `ε`
to `ε'`. -/
structure IsWeightChange (ε ε' : ℝ) (θ : ℝ → ℝ) (B : ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ θ
  abs_le : ∀ t, |Real.exp ((ε' - ε) * t) * θ t| ≤ B
  abs_deriv_le : ∀ t, |deriv (fun t => Real.exp ((ε' - ε) * t) * θ t) t| ≤ B

namespace IsWeightChange

variable (hθ : IsWeightChange ε ε' θ B)

include hθ

omit hθ in
private theorem enorm_sq_eq {F : Type*} [NormedAddCommGroup F] (x : F) :
    ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

/-- The product with the function is bounded for the norms with at most one derivative. -/
theorem normSq_timeMul_le (hk : k ≤ 1) {φ : ℝ → FramePair A} (hφ : φ ∈ testSections P)
    {i : A.Index} {C : Set (Coord 3)} (hC : IsCompact C) (hCi : C ⊆ A.domain i) :
    normSq ε' k i C (timeMul θ φ) ≤ ENNReal.ofReal (3 * B ^ 2) * normSq ε k i C φ := by
  have ho := isOpen_univ.prod (A.isOpen_domain i) (X := ℝ)
  have hS : MeasurableSet ((univ : Set ℝ) ×ˢ C) := MeasurableSet.univ.prod hC.measurableSet
  have hB : 0 ≤ B := (abs_nonneg _).trans (hθ.abs_le 0)
  let G (t : ℝ) := Real.exp ((ε' - ε) * t) * θ t
  have hG : ContDiff ℝ ∞ G := (contDiff_const.mul contDiff_id).exp.mul hθ.contDiff
  let f (q : ℝ × Coord 3) := Real.exp (ε * q.1) • valueAt φ i q
  have hf : ContDiffOn ℝ ∞ f (univ ×ˢ A.domain i) := contDiffOn_weighted (hφ.2.1 i)
  have h0 : (fun q : ℝ × Coord 3 => Real.exp (ε' * q.1) • valueAt (timeMul θ φ) i q) =
      fun q => G q.1 • f q := funext fun q => by
    simp only [valueAt_timeMul, f, G, smul_smul]
    congr 1
    rw [mul_right_comm, ← Real.exp_add, ← add_mul, sub_add_cancel]
  have h1 (p : ℝ × Coord 3) : ‖G p.1 • f p‖ₑ ^ 2 ≤ ENNReal.ofReal (B ^ 2) * ‖f p‖ₑ ^ 2 := by
    rw [enorm_sq_eq, enorm_sq_eq, ← ENNReal.ofReal_mul (by positivity), norm_smul, mul_pow]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (hθ.abs_le p.1) 2) (by positivity))
  have h2 (p : ℝ × Coord 3) (hp : p ∈ (univ : Set ℝ) ×ˢ C) :
      ‖fderiv ℝ (fun q : ℝ × Coord 3 => G q.1 • f q) p‖ₑ ^ 2 ≤
        ENNReal.ofReal (2 * B ^ 2) * (‖f p‖ₑ ^ 2 + ‖fderiv ℝ f p‖ₑ ^ 2) := by
    have hd : DifferentiableAt ℝ f p :=
      (hf.contDiffAt (ho.mem_nhds ⟨trivial, hCi hp.2⟩)).differentiableAt (by simp)
    have h3 : HasFDerivAt (fun q : ℝ × Coord 3 => G q.1)
        (deriv G p.1 • ContinuousLinearMap.fst ℝ ℝ (Coord 3)) p :=
      ((hG.differentiable (by simp)) p.1).hasDerivAt.comp_hasFDerivAt p hasFDerivAt_fst
    rw [(h3.fun_smul hd.hasFDerivAt).fderiv, enorm_sq_eq, enorm_sq_eq, enorm_sq_eq,
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 : ‖G p.1 • fderiv ℝ f p + (deriv G p.1 •
        ContinuousLinearMap.fst ℝ ℝ (Coord 3)).smulRight (f p)‖ ≤
          B * ‖fderiv ℝ f p‖ + B * ‖f p‖ := by
      refine norm_add_le_of_le ?_ ?_
      · rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hθ.abs_le p.1) (norm_nonneg _)
      · rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact (mul_le_of_le_one_right (norm_nonneg _)
          (ContinuousLinearMap.norm_fst_le ℝ ℝ (Coord 3))).trans (hθ.abs_deriv_le p.1)
    refine (pow_le_pow_left₀ (norm_nonneg _) h4 2).trans ?_
    nlinarith [mul_nonneg (sq_nonneg B) (sq_nonneg (‖f p‖ - ‖fderiv ℝ f p‖))]
  have h3 : ∫⁻ p in univ ×ˢ C, ‖G p.1 • f p‖ₑ ^ 2 ≤
      ENNReal.ofReal (B ^ 2) * ∫⁻ p in univ ×ˢ C, ‖f p‖ₑ ^ 2 := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono h1
  have h4 : ENNReal.ofReal (B ^ 2) + ENNReal.ofReal (2 * B ^ 2) = ENNReal.ofReal (3 * B ^ 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    ring_nf
  interval_cases k
  · simp only [normSq, zero_add, Finset.sum_range_one, enorm_iteratedFDeriv_zero, h0]
    exact h3.trans (mul_le_mul' (h4 ▸ le_self_add) le_rfl)
  · have h5 : ∫⁻ p in univ ×ˢ C, ‖fderiv ℝ (fun q : ℝ × Coord 3 => G q.1 • f q) p‖ₑ ^ 2 ≤
        ENNReal.ofReal (2 * B ^ 2) *
          ((∫⁻ p in univ ×ˢ C, ‖f p‖ₑ ^ 2) + ∫⁻ p in univ ×ˢ C, ‖fderiv ℝ f p‖ₑ ^ 2) := by
      have h6 := aemeasurable_derivs (ε := ε) (hφ.2.1 i) hC hCi 0
      simp only [enorm_iteratedFDeriv_zero] at h6
      rw [← lintegral_add_left' h6, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact setLIntegral_mono' hS h2
    simp only [normSq, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      enorm_iteratedFDeriv_zero, enorm_iteratedFDeriv_one, h0]
    refine (add_le_add h3 h5).trans ?_
    rw [← h4, add_mul]
    exact add_le_add (mul_le_mul' le_rfl le_self_add) le_rfl

/-- The product with the function carries limits to limits. -/
theorem tendsToIn [CompactSpace M] (hk : k ≤ 1) {φ : ℕ → ℝ → FramePair A} {u : ℝ → FramePair A}
    (hφ : ∀ n, φ n ∈ testSections P) (h : TendsToIn ε k φ u) :
    TendsToIn ε' k (fun n => timeMul θ (φ n)) (timeMul θ u) := by
  refine tendsToIn_iff.2 ⟨fun i => ?_, fun i C hC hCi => ?_⟩
  · filter_upwards [h.1 i] with p hp
    exact hp.const_smul (θ p.1)
  · have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (3 * B ^ 2))
      (h.tendsto_normSq hC hCi) (.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun n => ?_
    rw [← LinearMap.map_sub]
    exact hθ.normSq_timeMul_le hk ((testSubmodule P).sub_mem (hφ n.1) (hφ n.2)) hC hCi

/-- The product with the function carries one Sobolev space to the other one. -/
theorem classMul_mem [CompactSpace M] (hk : k ≤ 1) {u : SectionClass A}
    (hu : u ∈ sobolevSpace P ε k) : classMul θ u ∈ sobolevSpace P ε' k := by
  obtain ⟨v, φ, rfl, hφ, h⟩ := hu
  exact ⟨_, _, rfl, fun n => timeMul_mem_testSections hθ.contDiff (hφ n), hθ.tendsToIn hk hφ h⟩

/-- The product with the function carries images to images. -/
theorem isImage [CompactSpace M] {D D' : (ℝ → FramePair A) → ℝ → FramePair A}
    (hD : ∀ φ ∈ testSections P, D φ ∈ testSections P)
    (hD' : ∀ φ ∈ testSections P, D' (timeMul θ φ) = timeMul θ (D φ)) {u w : SectionClass A}
    (h : IsImage P ε D u w) : IsImage P ε' D' (classMul θ u) (classMul θ w) := by
  obtain ⟨v, v', φ, rfl, rfl, hφ, h1, h2⟩ := h
  refine ⟨timeMul θ v, timeMul θ v', fun n => timeMul θ (φ n), rfl, rfl, fun n =>
    timeMul_mem_testSections hθ.contDiff (hφ n), hθ.tendsToIn le_rfl hφ h1, ?_⟩
  simpa only [hD' _ (hφ _)] using hθ.tendsToIn zero_le_one (fun n => hD _ (hφ n)) h2

end IsWeightChange

variable (A) in
/-- A function of the time that is one on a long interval does not change a form that integrates
against functions with compact support. -/
theorem exists_apply_eq_of_testForms {r : (ℝ → FramePair A) → ℝ} (hr : r ∈ testForms A) :
    ∃ R, ∀ θ : ℝ → ℝ, (∀ t, |t| ≤ R → θ t = 1) → ∀ u v : ℝ → FramePair A,
      (Submodule.Quotient.mk v : SectionClass A) = classMul θ (Submodule.Quotient.mk u) →
        r v = r u := by
  induction hr using Submodule.span_induction with
  | mem r hr =>
    obtain ⟨i, η, -, hη, -, rfl⟩ := hr
    obtain ⟨R, hR⟩ := hη.isBounded.subset_closedBall 0
    refine ⟨R, fun θ hθ u v h => integral_congr_ae ?_⟩
    filter_upwards [(Submodule.Quotient.eq _).1 h i] with p hp
    by_cases h0 : η p = 0
    · simp [h0, innerEnd]
    · have h1 : ‖p‖ ≤ R := mem_closedBall_zero_iff.1 (hR (subset_tsupport η h0))
      have h2 : valueAt v i p = θ p.1 • valueAt u i p := sub_eq_zero.1 hp
      rw [h2, hθ p.1 ((norm_fst_le p).trans h1), one_smul]
  | zero => exact ⟨0, fun _ _ _ _ _ => rfl⟩
  | add r s _ _ hr hs =>
    obtain ⟨R, hR⟩ := hr
    obtain ⟨R', hR'⟩ := hs
    exact ⟨max R R', fun θ hθ u v h => congrArg₂ (· + ·)
      (hR θ (fun t ht => hθ t (ht.trans (le_max_left _ _))) u v h)
      (hR' θ (fun t ht => hθ t (ht.trans (le_max_right _ _))) u v h)⟩
  | smul a r _ hr =>
    obtain ⟨R, hR⟩ := hr
    exact ⟨R, fun θ hθ u v h => congrArg (a * ·) (hR θ hθ u v h)⟩

/-- A smooth function of the time that vanishes on a long interval and grows as the absolute value
at both ends. -/
theorem exists_growth (R : ℝ) : ∃ (h : ℝ → ℝ) (B c : ℝ), ContDiff ℝ ∞ h ∧
    (∀ t, |t| ≤ R → h t = 0) ∧ (∀ t, |t| ≤ h t + c) ∧ ∀ t, |deriv h t| ≤ B := by
  set r := max R 0
  let s := Real.smoothTransition
  let h (t : ℝ) := s (t - r) * t - s (-t - r) * t
  have hr : 0 ≤ r := le_max_right R 0
  have hs : ContDiff ℝ ∞ h :=
    ((Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul contDiff_id).sub
      ((Real.smoothTransition.contDiff.comp (contDiff_neg.sub contDiff_const)).mul contDiff_id)
  have h1 {t : ℝ} (ht : 0 ≤ t) : h t = s (t - r) * t := by
    simp only [h, s, Real.smoothTransition.zero_of_nonpos (show -t - r ≤ 0 by linarith), zero_mul,
      sub_zero]
  have h2 {t : ℝ} (ht : t ≤ 0) : h t = -(s (-t - r) * t) := by
    simp only [h, s, Real.smoothTransition.zero_of_nonpos (show t - r ≤ 0 by linarith), zero_mul,
      zero_sub]
  have h3 {t : ℝ} (ht : r + 1 ≤ t) : h t = t := by
    rw [h1 (by linarith)]
    simp only [s, Real.smoothTransition.one_of_one_le (show 1 ≤ t - r by linarith), one_mul]
  have h4 {t : ℝ} (ht : t ≤ -(r + 1)) : h t = -t := by
    rw [h2 (by linarith)]
    simp only [s, Real.smoothTransition.one_of_one_le (show 1 ≤ -t - r by linarith), one_mul]
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -(r + 1)) (b := r + 1)).exists_bound_of_continuousOn
    (hs.continuous_deriv (by simp)).continuousOn
  refine ⟨h, max B 1, r + 1, hs, fun t ht => ?_, fun t => ?_, fun t => ?_⟩
  · have ht' := abs_le.1 (ht.trans (le_max_left R 0))
    simp only [h, s, Real.smoothTransition.zero_of_nonpos (show t - r ≤ 0 by linarith [ht'.2]),
      Real.smoothTransition.zero_of_nonpos (show -t - r ≤ 0 by linarith [ht'.1]), zero_mul,
      sub_self]
  · rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
      rcases le_total (r + 1) t with ht' | ht'
      · rw [h3 ht']
        linarith
      · rw [h1 ht]
        linarith [mul_nonneg (Real.smoothTransition.nonneg (t - r)) ht]
    · rw [abs_of_nonpos ht]
      rcases le_total t (-(r + 1)) with ht' | ht'
      · rw [h4 ht']
        linarith
      · rw [h2 ht]
        linarith [mul_nonpos_of_nonneg_of_nonpos (Real.smoothTransition.nonneg (-t - r)) ht]
  · by_cases ht : t ∈ Icc (-(r + 1)) (r + 1)
    · exact (hB t ht).trans (le_max_left _ _)
    · rw [mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with ht | ht
      · have h5 : deriv h t = -1 := (((hasDerivAt_id t).neg).congr_of_eventuallyEq
          ((eventually_lt_nhds ht).mono fun x hx => h4 hx.le)).deriv
        simp [h5]
      · have h5 : deriv h t = 1 := ((hasDerivAt_id t).congr_of_eventuallyEq
          ((eventually_gt_nhds ht).mono fun x hx => h3 hx.le)).deriv
        simp [h5]

/-- The exponential of such a function changes the weight by small numbers. -/
theorem isWeightChange_exp {h : ℝ → ℝ} {B c δ : ℝ} (hs : ContDiff ℝ ∞ h)
    (hc : ∀ t, |t| ≤ h t + c) (hB : ∀ t, |deriv h t| ≤ B) (hδ : |ε' - ε| ≤ δ) :
    IsWeightChange ε ε' (fun t => Real.exp (-(δ * h t)))
      ((1 + δ + δ * B) * Real.exp (δ * c)) := by
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hδ
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have h1 (t : ℝ) : |Real.exp ((ε' - ε) * t) * Real.exp (-(δ * h t))| ≤ Real.exp (δ * c) := by
    rw [← Real.exp_add, Real.abs_exp, Real.exp_le_exp]
    have h2 : (ε' - ε) * t ≤ δ * |t| :=
      (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right hδ (abs_nonneg t)))
    nlinarith [hc t]
  have h2 : 0 ≤ δ * B := mul_nonneg hδ0 hB0
  refine ⟨(contDiff_const.mul hs).neg.exp, fun t => (h1 t).trans
    (le_mul_of_one_le_left (Real.exp_pos _).le (by linarith)), fun t => ?_⟩
  have h3 : HasDerivAt (fun t => Real.exp ((ε' - ε) * t) * Real.exp (-(δ * h t)))
      ((ε' - ε - δ * deriv h t) * (Real.exp ((ε' - ε) * t) * Real.exp (-(δ * h t)))) t := by
    have h4 := (((hasDerivAt_id t).const_mul (ε' - ε)).exp).mul
      (((hs.differentiable (by simp) t).hasDerivAt.const_mul δ).neg.exp)
    refine h4.congr_deriv ?_
    simp only [id, Pi.neg_apply]
    ring
  rw [h3.deriv, abs_mul]
  refine mul_le_mul ?_ (h1 t) (abs_nonneg _) (by linarith)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hδ0]
  linarith [mul_le_mul_of_nonneg_left (hB t) hδ0]

end InstantonFloer.Admissible
