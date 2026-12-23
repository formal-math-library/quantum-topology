/-
The integral of a differential over the trajectories.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrix
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.SmallTrajectories
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Boundary
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.CompactOrbits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.CompactStokes
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.ContinuousValue
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.CylinderForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.SolutionNumbers

/-!
# The integral of a differential over the trajectories

A function of the connections over a closed three-manifold is constant near each critical class.
Its differential is integrated over the trajectories of dimension one from one class to another, at
the time zero.  The result is the difference of the values, times the number of the trajectories
with their signs.  For the function at the time zero differs from a smooth function of a clock only
on a compact set of trajectories.

## Main result

* `FurtherProofs.InstantonKnot.SliceDatum.integral_differential_eq`.
-/

open scoped ContDiff Quaternion
open Set Module MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.SliceDatum

/-- A smooth step. -/
private theorem exists_step (ρ : ℝ) : ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ c ≤ ρ, φ c = 0) ∧
    (∀ c, ρ + 1 ≤ c → φ c = 1) ∧ (∀ c, deriv φ c ≠ 0 → c ∈ Icc ρ (ρ + 1)) ∧
      ∫ c, deriv φ c = 1 := by
  have h1 : ContDiff ℝ ∞ fun c => Real.smoothTransition (c - ρ) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have h2 (c : ℝ) (hc : c ≤ ρ) : Real.smoothTransition (c - ρ) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have h3 (c : ℝ) (hc : ρ + 1 ≤ c) : Real.smoothTransition (c - ρ) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have h4 (c : ℝ) (hc : deriv (fun c => Real.smoothTransition (c - ρ)) c ≠ 0) :
      c ∈ Icc ρ (ρ + 1) := by
    by_contra h
    refine hc ?_
    rw [mem_Icc, not_and_or, not_le, not_le] at h
    rcases h with h | h
    · rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ))
        ((eventually_lt_nhds h).mono fun x hx => h2 x hx.le), deriv_const]
    · rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ))
        ((eventually_gt_nhds h).mono fun x hx => h3 x hx.le), deriv_const]
  refine ⟨_, h1, h2, h3, h4, ?_⟩
  rw [integral_of_hasDerivAt_of_tendsto (m := 0) (n := 1) (fun c => (h1.differentiable
    (by simp)).differentiableAt.hasDerivAt) ?_ ?_ ?_, sub_zero]
  · exact (h1.continuous_deriv (by simp)).integrable_of_hasCompactSupport
      (.intro isCompact_Icc fun c hc => not_not.1 fun h => hc (h4 c h))
  · exact tendsto_const_nhds.congr' ((eventually_le_atBot ρ).mono fun c hc => (h2 c hc).symm)
  · exact tendsto_const_nhds.congr' ((eventually_ge_atTop (ρ + 1)).mono fun c hc => (h3 c hc).symm)

/-- The clock of the cylinder as a mean. -/
private theorem clock_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} {N : SliceDatum J} (S : SliceTerm N.bundle) (ρ R : ℝ)
    (A : ℝ × N.Slice → FormSpace) : N.cylinder.clock (k := .inr 0) S ρ R A =
      ∫ t, window ρ (t - 1 - R) * S.function (QuaternionBundle.sliceForm id t A) := by
  rw [← integral_add_right_eq_self _ (1 : ℝ)]
  refine integral_congr_ae (.of_forall fun t => ?_)
  have h1 : (N.cylinder.toEnd (.inr 0)).slice A (1 * t) =
      QuaternionBundle.sliceForm id (t + 1) A := by
    rw [one_mul]
    rfl
  exact congrArg₂ (fun a b => window ρ a * S.function b) (by ring) h1

/-- **The integral of a differential over the trajectories** is their number times the difference
of the values of the function at the limits. -/
theorem integral_differential_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} [J.Boundaryless] {N : SliceDatum J} (hE : finrank ℝ E = 3)
    (hN : N.cylinder.IsRegularUpTo N.perturbation (1 : ℕ)) (hP : N.perturbation.IsSmoothTerm)
    {o : N.Signs} {s t : N.CriticalClass} (ho : (o (limits s t)).IsInvariant)
    {n : N.CriticalClass → N.CriticalClass → ℂ} (hn : IsCount o n) {S : SliceTerm N.bundle}
    (hS : S.IsSmoothTerm) {Z : Set N.CriticalClass} (hZ : IsIndicator S Z) :
    SliceDatum.integral o S.differential s t =
      basisSign oneCoordinate * ((Z.indicator 1 s - Z.indicator 1 t) * n s t) := by
  have hM : N.IsMorse := hN.isMorse (.inl 0)
  have := hM.connectedSpace
  have hE4 : finrank ℝ (ℝ × E) = 4 := by simp [hE]
  obtain ⟨δ, hδ, hδS⟩ := id hZ
  obtain ⟨ρ, hρ, hρ3⟩ := ((hn.outgoing hZ).and (eventually_ge_atTop (3 : ℝ))).exists
  obtain ⟨φ, hφ, h0, h1, h2, h3⟩ := exists_step ρ
  set K := N.cylinder.solutions N.perturbation
  -- the clock
  set w : ℝ → ℝ := fun t => window ρ (t - 1 - (ρ + 1))
  have hw {t : ℝ} (ht : ρ ≤ |t - 1 - (ρ + 1)|) : w t = 0 := window_eq_zero ht
  have hws : ContDiff ℝ ∞ w := contDiff_window.comp (by fun_prop)
  have hwc : HasCompactSupport w := .intro (isCompact_Icc (a := 2) (b := 2 * ρ + 2)) fun t ht =>
    hw (not_lt.1 fun h => ht ⟨by linarith [(abs_lt.1 h).1], by linarith [(abs_lt.1 h).2]⟩)
  set f : (ℝ × N.Slice → FormSpace) → ℝ := fun A => N.cylinder.clock (k := .inr 0) S ρ (ρ + 1) A
  have hf : N.bundle.cylinder.IsIntegrand K (.ofFunction f)
      (S.differential.average id (tailForm 3 ℍ[ℝ]) w) := by
    rw [show f = _ from funext fun A => clock_eq S ρ (ρ + 1) A]
    exact isIntegrand_mean K hS hws hwc
  have hφf := hf.comp hφ
  -- the function at the time zero
  have hg : N.bundle.cylinder.IsIntegrand K
      (.ofFunction fun A => S.function (QuaternionBundle.sliceForm id 0 A))
        (S.differential.comap (QuaternionBundle.sliceForm id 0)) :=
    isIntegrand_comap_slice K (SliceTerm.isExtDeriv_function hS) SliceTerm.isBasic_function
      SliceTerm.isBasic_differential 0
  have h4 := hN.integrable_value hP hE4 N.exists_time_pos ho hφf.closed (by simp) hE
  have h5 := hN.integral_smul_eq hP hE4 N.exists_time_pos ho hf
    (N.cylinder.isCondition_clock (k := .inr 0) S (lt_add_one ρ) Unit)
      (hφ.continuous_deriv (by simp)) h4 (n := (Z.indicator 1 s - Z.indicator 1 t) * n s t)
        fun c hc => hρ c ⟨by linarith [(h2 c hc).1], (h2 c hc).2⟩ (ρ + 1) (lt_add_one ρ) s t
  have h6 := hN.integral_eq_zero_of_isCompact (k := 0) hP hE4 N.exists_time_pos ho
    (hg.add (hφf.const_smul (-1))) (Problem.SolutionSpace.isCompact_closure (S := {z | ∀ v, ¬∀ r,
      |r| ≤ 2 * ρ + 2 → N.IsNear δ (timeSlice z.field r) v}) fun z hz => ?_) fun z hz => ?_
  · rw [QuaternionBundle.Ends.IsIntegrable.integral_add (hN.integrable_value hP hE4
      N.exists_time_pos ho hg.closed (by simp) hE)
        (QuaternionBundle.Ends.IsIntegrable.const_smul h4 (-1))] at h6
    have h7 := QuaternionBundle.Ends.integral_const_smul (W := N.cylinder) (P := N.perturbation)
      (o (limits s t)) (-1) ((fun A => deriv φ (f A)) • S.differential.average id
        (tailForm 3 ℍ[ℝ]) w)
    rw [h5, h3] at h7
    refine (eq_neg_of_add_eq_zero_left (h6.symm.trans (congrArg _ h7)).symm).trans ?_
    push_cast
    ring
  · obtain ⟨ψ, hψ, z', hz', h7⟩ := exists_tendsto_of_not_isNear hE hN hδ (z := fun n => (z n).1)
      (fun n => (z n).2) hz
    exact ⟨ψ, hψ, ⟨z', hz'⟩, tendsto_const_nhds, h7⟩
  · obtain ⟨v, hv⟩ : ∃ v, ∀ r, |r| ≤ 2 * ρ + 2 → N.IsNear δ (timeSlice z.field r) v := by
      by_contra! h
      refine hz (subset_closure ⟨z, fun v hv => ?_, rfl⟩)
      obtain ⟨r, hr, hr'⟩ := h v
      exact hr' (hv r hr)
    have h7 (r : ℝ) (hr : |r| ≤ 2 * ρ + 2) :
        S.function (QuaternionBundle.sliceForm id r z.field) = Z.indicator 1 v :=
      hδS _ (QuaternionBundle.isConnection_slice
        N.bundle.cylinder.toMetricBundle.isIdentification_refl (fun y => mem_univ (r, y))
          z.isSolution.isField.1) v (hv r hr)
    have h8 : f z.field = (∫ t, window ρ t) * Z.indicator 1 v := by
      refine (clock_eq S ρ (ρ + 1) _).trans ?_
      rw [← integral_sub_right_eq_self (window ρ) (ρ + 1),
        ← integral_sub_right_eq_self (fun t => window ρ (t - (ρ + 1))) (1 : ℝ),
        ← integral_mul_const]
      refine integral_congr_ae (.of_forall fun t => ?_)
      by_cases ht : ρ ≤ |t - 1 - (ρ + 1)|
      · simp [window_eq_zero ht]
      · have ht := abs_lt.1 (not_le.1 ht)
        exact congrArg (_ * ·) (h7 t (abs_le.2 ⟨by linarith, by linarith⟩))
    have h9 : φ (f z.field) = Z.indicator 1 v := by
      have h9 := le_integral_window (ρ := ρ) (by linarith)
      by_cases hvZ : v ∈ Z
      · rw [h8, indicator_of_mem hvZ, Pi.one_apply, mul_one, h1 _ (by linarith)]
      · rw [h8, indicator_of_notMem hvZ, mul_zero, h0 _ (by linarith)]
    refine AlternatingMap.ext fun a => ?_
    show S.function _ + -1 * φ (f z.field) = 0
    rw [h9, h7 0 (by rw [abs_zero]; linarith)]
    ring

end FurtherProofs.InstantonKnot.SliceDatum
