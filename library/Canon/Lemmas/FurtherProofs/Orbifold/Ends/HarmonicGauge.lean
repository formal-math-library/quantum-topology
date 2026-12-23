/-
Harmonic gauges between close connections on a closed orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Eigensection
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.NearlyParallel
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Between
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothCongr
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.DefectForm

/-!
# Harmonic gauges

Let `A` and `B` be close connections on a closed orbifold.  The lowest eigensection of the
Laplacian between them has no zeros.  It carries `A` to `B + a`, where `a` is small and solves the
elliptic equations `div a = -μ - ∑ i, a i * a i` and `d a = F_A' - F_B - [a, a]`, where `A'` is the
transform and `μ` a number.  The real part of `a` comes from the length of the section.

This works in the dimensions in which one-forms have the bounds `HasFormBound` and in which lowest
eigensections exist, for example on three-orbifolds.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_harmonicGauge_of_hasFormBound`: the gauge
  transformation.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_harmonicGauge`: three-orbifolds.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (mapForm mapForm_apply)

/-- **The Leibniz rule for the divergence.** -/
theorem IsParallelPairing.divergence {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}
    {V V' V'' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
    [NormedAddCommGroup V''] [InnerProductSpace ℝ V''] [FiniteDimensional ℝ V'']
    {F : MetricBundle T V} {F' : MetricBundle T V'} {F'' : MetricBundle T V''}
    {B : V →ₗ[ℝ] V' →ₗ[ℝ] V''} (hB : IsParallelPairing F F' F'' B) {f : X → V}
    {b : X → PiLp 2 fun _ : Fin n => V'} {x : X} (hf : F.IsDiffAt f x)
    (hb : F'.forms.IsDiffAt b x) : F''.divergence (fun y => mapForm n (B (f y)) (b y)) x =
      ∑ i, B (F.deriv i f x) (b x i) + B (f x) (F'.divergence b x) := by
  have h (i : Fin n) := hB.forms.deriv hf hb i
  simp only [LinearMap.comp_apply] at h
  simp only [MetricBundle.divergence, h, PiLp.add_apply, mapForm_apply, map_sum,
    Finset.sum_add_distrib]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [I.Boundaryless] [MeasurableSpace N]
  [BorelSpace N] [T2Space N] [CompactSpace N] {n : ℕ}

namespace QuaternionBundle

/-- **The harmonic gauge**, on an orbifold with bounds for one-forms and with lowest
eigensections. -/
theorem exists_harmonicGauge_of_hasFormBound [ConnectedSpace N] {T : MetricFrame I N n} {C : ℝ}
    (hC : 0 < C) (hT : T.HasFormBound ℍ[ℝ] C)
    (hE : ∀ F : MetricBundle T ℍ[ℝ], ∃ μ f, F.IsLowestEigensection μ f) (K : ℝ) {η : ℝ}
    (hη : 0 < η) : ∃ ε > 0,
    ∀ (F : QuaternionBundle T) (A B : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (_ : F.IsConnection A)
      (hB : F.IsConnection B), (∀ i j x, ‖F.curvature A i j x‖ ≤ K) →
      (∀ i j x, ‖F.curvature B i j x‖ ≤ K) → (∀ x, ‖A x - B x‖ ≤ ε) →
      ∃ u ∈ F.gaugeGroup, ∃ a, ∃ μ ∈ Icc (0 : ℝ) 1, F.forms.IsSmooth a ∧ (∀ x, ‖a x‖ ≤ η) ∧
        (∀ x i, F.gaugeTransform u A x i = B x i + (a x i).im) ∧
        (∀ x, (F.recentre hB.1).divergence a x = -(μ : ℍ[ℝ]) - ∑ i, a x i * a x i) ∧
        ∀ i j x, (F.recentre hB.1).extDeriv a i j x =
          F.curvature (F.gaugeTransform u A) i j x - F.curvature B i j x - ⁅a x i, a x j⁆ := by
  obtain ⟨ε, hε, h⟩ := hT.exists_norm_gradient_le hC (2 * K) hη
  refine ⟨min ε 1, lt_min hε one_pos, fun F A B hA hB hAK hBK hAB => ?_⟩
  obtain ⟨μ, f, ⟨hf, hf1, hfμ, hμ⟩⟩ := hE (F.between hA hB)
  have hfF : F.IsSmooth f := hf
  have hμ1 : μ ≤ min ε 1 := by
    have h1 := hμ 1 (isSmooth_one (Q := F))
    have h2 (x : N) : ‖F.defect A B 1 x‖ ^ 2 ≤ min ε 1 := by
      have h3 : F.defect A B 1 x = A x - B x := PiLp.ext fun i => by
        have h4 : F.deriv i (1 : N → ℍ[ℝ]) x = 0 := deriv_one
        simp [defect_apply, h4]
      have h4 : ‖A x - B x‖ ≤ 1 := (hAB x).trans (min_le_right _ _)
      rw [h3, sq]
      exact (mul_le_of_le_one_right (norm_nonneg _) h4).trans (hAB x)
    have h3 : ∫ x, ‖F.defect A B 1 x‖ ^ 2 ∂T.volume ≤ ∫ x : N, min ε 1 ∂T.volume :=
      integral_mono_of_nonneg (.of_forall fun x => by positivity) (integrable_const _)
        (.of_forall h2)
    rw [gradient_between] at h1
    have h4 := h1.trans h3
    simp only [Pi.one_apply, norm_one, one_pow, integral_const, smul_eq_mul, mul_one,
      mul_comm μ] at h4
    exact le_of_mul_le_mul_left h4 measureReal_univ_pos
  have hμ0 : 0 ≤ μ := MetricBundle.integral_norm_sq_gradient hf hf1 hfμ ▸
    integral_nonneg fun x => by positivity
  have hK : ∀ i j x, ‖(F.between hA hB).curvatureMap i j x‖ ≤ 2 * K := fun i j x => by
    have hK0 : 0 ≤ K := (norm_nonneg _).trans (hAK i j x)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => ?_
    rw [curvatureMap_between]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    nlinarith [mul_le_mul_of_nonneg_right (hAK i j x) (norm_nonneg p),
      mul_le_mul_of_nonneg_right (hBK i j x) (norm_nonneg p)]
  have h1 := h (F.between hA hB) f μ hf hK hf1 hfμ (hμ1.trans (min_le_left _ _))
  rw [gradient_between] at h1
  have h0 (x : N) : f x ≠ 0 := (h1 x).1
  set a : N → PiLp 2 fun _ : Fin n => ℍ[ℝ] := fun x => F.gaugeTransform f A x - B x with ha
  have haf (x : N) (i : Fin n) : a x i = (f x)⁻¹ * F.defect A B f x i :=
    gaugeTransform_sub_apply (h0 x) i
  have has : F.forms.IsSmooth a := by
    have h2 : F.IsSmooth fun x => (f x)⁻¹ := MetricBundle.isSmooth_iff.2 fun x =>
      isSmoothAt_inv (hfF.isSmoothAt x) (h0 x)
    have h3 := F.isParallelPairing_mul.forms.isSmooth h2 (isSmooth_defect hA.1 hB.1 hfF)
    exact (congrArg F.forms.IsSmooth (funext fun x => PiLp.ext fun i => haf x i)).mpr h3
  have ha1 (x : N) : ‖a x‖ ≤ η := by
    refine le_of_sq_le_sq ?_ hη.le
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (h1 x).2 2
    rw [mul_comm η, mul_pow, PiLp.norm_sq_eq_of_L2] at h2
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [haf, norm_mul, norm_inv, mul_pow, ← Finset.mul_sum]
    rwa [inv_pow, inv_mul_le_iff₀ (by have := h0 x; positivity)]
  set u : N → ℍ[ℝ] := fun x => ‖f x‖⁻¹ • f x with hu
  have huG : u ∈ F.gaugeGroup := ⟨MetricBundle.isSmooth_iff.2 fun x =>
    (isSmoothAt_inv_norm_smul (hfF.isSmoothAt x) (h0 x)).2, fun x => by
      rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (h0 x))]⟩
  refine ⟨u, huG, a, μ, ⟨hμ0, hμ1.trans (min_le_right _ _)⟩, has, ha1, fun x i => ?_, fun x => ?_,
    fun i j x => ?_⟩
  · have h5 : ‖f x‖ ≠ 0 := norm_ne_zero_iff.2 (h0 x)
    obtain ⟨c, hc⟩ : ∃ c : ℝ, F.gaugeTransform u A x i = F.gaugeTransform f A x i + c • 1 := by
      have h2 := (isSmoothAt_inv_norm_smul (hfF.isSmoothAt x) (h0 x)).1
      refine ⟨T.frameDeriv i (fun y => ‖f y‖⁻¹) x * ‖f x‖, ?_⟩
      rw [gaugeTransform_apply, gaugeTransform_apply, hu,
        MetricBundle.deriv_smul h2.isDiffFunctionAt (hfF.isDiffAt x)]
      simp only [smul_inv₀, inv_inv, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
        inv_mul_cancel₀ h5, inv_mul_cancel₀ (h0 x), one_smul]
      abel
    have h3 := (hA.gaugeTransform huG).2 x i
    have h4 : a x i = F.gaugeTransform u A x i - c • 1 - B x i := by
      rw [hc, add_sub_cancel_right]
      rfl
    rw [h4]
    ext <;> simp [h3, hB.2 x i]
  · have h2 := (isParallelPairing_between hA hB).divergence (hf.isDiffAt x)
      (b := a) (((isSmooth_forms_recentre hB.1).2 has).isDiffAt x)
    have h3 : (fun y => mapForm n (LinearMap.mul ℝ ℍ[ℝ] (f y)) (a y)) =
        (F.between hA hB).gradient f := by
      rw [gradient_between]
      funext y
      refine PiLp.ext fun i => ?_
      rw [mapForm_apply, LinearMap.mul_apply', haf, mul_inv_cancel_left₀ (h0 y)]
    rw [h3, hfμ] at h2
    simp only [deriv_between, LinearMap.mul_apply'] at h2
    have h4 (i : Fin n) : F.defect A B f x i * a x i = f x * (a x i * a x i) := by
      rw [← mul_assoc, haf, mul_inv_cancel_left₀ (h0 x)]
    simp only [h4, ← Finset.mul_sum] at h2
    refine mul_left_cancel₀ (h0 x) ((eq_sub_of_add_eq' h2.symm).trans ?_)
    rw [mul_sub, mul_neg, ← Quaternion.coe_commutes, Quaternion.coe_mul_eq_smul]
  · have h2 := curvature_add (hB.1.isDiffAt x) (has.isDiffAt x) i j
    have h3 : (fun y => B y + a y) = F.gaugeTransform f A := funext fun y => add_sub_cancel _ _
    rw [h3, curvature_gaugeTransform (hA.1.isDiffAt x) (hfF.isSmoothAt x) (h0 x)] at h2
    rw [extDeriv_recentre, curvature_gaugeTransform (hA.1.isDiffAt x) (huG.1.isSmoothAt x)
      (ne_zero_of_mem_gaugeGroup huG x)]
    have h4 : (u x)⁻¹ * F.curvature A i j x * u x = (f x)⁻¹ * F.curvature A i j x * f x := by
      have h5 : ‖f x‖ ≠ 0 := norm_ne_zero_iff.2 (h0 x)
      simp only [hu, smul_inv₀, inv_inv, smul_mul_assoc, mul_smul_comm, smul_smul,
        inv_mul_cancel₀ h5, one_smul]
    rw [h4, h2]
    abel

/-- The harmonic gauge on a closed three-orbifold. -/
theorem exists_harmonicGauge_le [ConnectedSpace N] (T : MetricFrame I N 3) (K : ℝ) {η : ℝ}
    (hη : 0 < η) : ∃ ε > 0,
    ∀ (F : QuaternionBundle T) (A B : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (_ : F.IsConnection A)
      (hB : F.IsConnection B), (∀ i j x, ‖F.curvature A i j x‖ ≤ K) →
      (∀ i j x, ‖F.curvature B i j x‖ ≤ K) → (∀ x, ‖A x - B x‖ ≤ ε) →
      ∃ u ∈ F.gaugeGroup, ∃ a, ∃ μ ∈ Icc (0 : ℝ) 1, F.forms.IsSmooth a ∧ (∀ x, ‖a x‖ ≤ η) ∧
        (∀ x i, F.gaugeTransform u A x i = B x i + (a x i).im) ∧
        (∀ x, (F.recentre hB.1).divergence a x = -(μ : ℍ[ℝ]) - ∑ i, a x i * a x i) ∧
        ∀ i j x, (F.recentre hB.1).extDeriv a i j x =
          F.curvature (F.gaugeTransform u A) i j x - F.curvature B i j x - ⁅a x i, a x j⁆ :=
  have ⟨_, hC, hT⟩ := T.exists_hasFormBound ℍ[ℝ]
  exists_harmonicGauge_of_hasFormBound hC hT (fun F => F.exists_isLowestEigensection) K hη

/-- The harmonic gauge with a form that is at most one. -/
theorem exists_harmonicGauge [ConnectedSpace N] (T : MetricFrame I N 3) (K : ℝ) : ∃ ε > 0,
    ∀ (F : QuaternionBundle T) (A B : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (_ : F.IsConnection A)
      (hB : F.IsConnection B), (∀ i j x, ‖F.curvature A i j x‖ ≤ K) →
      (∀ i j x, ‖F.curvature B i j x‖ ≤ K) → (∀ x, ‖A x - B x‖ ≤ ε) →
      ∃ u ∈ F.gaugeGroup, ∃ a, ∃ μ ∈ Icc (0 : ℝ) 1, F.forms.IsSmooth a ∧ (∀ x, ‖a x‖ ≤ 1) ∧
        (∀ x i, F.gaugeTransform u A x i = B x i + (a x i).im) ∧
        (∀ x, (F.recentre hB.1).divergence a x = -(μ : ℍ[ℝ]) - ∑ i, a x i * a x i) ∧
        ∀ i j x, (F.recentre hB.1).extDeriv a i j x =
          F.curvature (F.gaugeTransform u A) i j x - F.curvature B i j x - ⁅a x i, a x j⁆ :=
  exists_harmonicGauge_le T K one_pos

end QuaternionBundle

end FurtherProofs.Orbifold
