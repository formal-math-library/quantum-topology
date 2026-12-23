/-
Solutions with little energy on a piece of a cylinder are close to constant connections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.FarGauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.NearCritical
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.QuietWindows
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.StaticGauge

/-!
# Calm pieces of a cylinder

A solution of the equation of anti-self-duality with a slice term on a piece of the cylinder over a
closed three-manifold has little energy there.  Then in one gauge it is close to one critical
connection, and closer and closer inside the piece.

## Main results

* `FurtherProofs.InstantonKnot.SliceTerm.exists_norm_sub_le_of_windows`: the critical connection.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Path

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f f' : ℝ → V} {a b C δ s t : ℝ}

/-- A path whose velocity decays exponentially moves little. -/
private theorem norm_sub_le_of_velocity (hδ : 0 < δ) (hC : 0 ≤ C) (hst : s ≤ t)
    (hf : ∀ r ∈ Icc s t, HasDerivAt f (f' r) r)
    (h : ∀ r ∈ Icc s t, ‖f' r‖ ≤ C * Real.exp (-δ * (r - a))) :
    ‖f t - f s‖ ≤ C / δ * Real.exp (-δ * (s - a)) := by
  set B : ℝ → ℝ := fun r => C / δ * (Real.exp (-δ * (s - a)) - Real.exp (-δ * (r - a)))
  have hB (r : ℝ) : HasDerivAt B (C * Real.exp (-δ * (r - a))) r := by
    have h1 := ((((hasDerivAt_id r).sub_const a).const_mul (-δ)).exp.const_sub
      (Real.exp (-δ * (s - a)))).const_mul (C / δ)
    refine h1.congr_deriv ?_
    field_simp
    simp
  have h1 := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := fun r => f r - f s)
    (fun r hr => ((hf r hr).continuousAt.sub continuousAt_const).continuousWithinAt)
    (fun r hr => ((hf r (Ico_subset_Icc_self hr)).sub_const (f s)).hasDerivWithinAt) (B := B)
    (by simp [B]) hB (fun r hr => h r (Ico_subset_Icc_self hr)) (right_mem_Icc.2 hst)
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  linarith [Real.exp_pos (-δ * (t - a))]

/-- In the middle of an interval a path is close to all its other points, if its velocity decays
exponentially into the interval. -/
private theorem norm_sub_middle_le (hδ : 0 < δ) (hC : 0 ≤ C)
    (hf : ∀ r ∈ Icc (a + 1) (b - 1), HasDerivAt f (f' r) r)
    (h : ∀ r ∈ Icc (a + 1) (b - 1), ‖f' r‖ ≤ C * Real.exp (-δ * min (r - a) (b - r)))
    (ht : t ∈ Icc (a + 1) (b - 1)) :
    ‖f t - f ((a + b) / 2)‖ ≤ C / δ * Real.exp (-δ * min (t - a) (b - t)) := by
  obtain ⟨ht1, ht2⟩ := ht
  rcases le_total t ((a + b) / 2) with htm | htm
  · rw [norm_sub_rev, min_eq_left (by linarith)]
    refine norm_sub_le_of_velocity hδ hC htm (fun r hr => hf r ⟨by linarith [hr.1],
      by linarith [hr.2]⟩) fun r hr => ?_
    have h1 := h r ⟨by linarith [hr.1], by linarith [hr.2]⟩
    rwa [min_eq_left (by linarith [hr.2])] at h1
  · rw [min_eq_right (by linarith)]
    have h1 := norm_sub_le_of_velocity (f := fun r => f (-r)) (f' := fun r => -f' (-r)) (a := -b)
      hδ hC (neg_le_neg htm) (fun r hr => ?_) fun r hr => ?_
    · simp only [neg_neg] at h1
      rw [norm_sub_rev] at h1
      refine h1.trans_eq ?_
      congr 3
      ring
    · have h2 := (hf (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩).scomp r (hasDerivAt_neg r)
      exact h2.congr_deriv (neg_one_smul ℝ _)
    · have h2 := h (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
      rw [norm_neg]
      rw [min_eq_right (by linarith [hr.2])] at h2
      refine h2.trans_eq ?_
      congr 3
      ring

end Path

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T}

namespace SliceTerm

variable (S : SliceTerm F)

/-- **Calm pieces of a cylinder.**  Solutions with little energy in each window of length one are
slow, and close to a constant critical connection in one gauge. -/
theorem exists_norm_sub_le_of_windows (hS : S.IsRegular) : ∃ ε > 0, ∃ δ > 0, ∃ C > 0, ∃ r : ℝ,
    ∀ A a b, S.IsSolutionOn (Ioo a b) A → a + r ≤ b → (∀ t, a ≤ t → t + 1 ≤ b →
      ∫ s in t..(t + 1), F.sliceEnergy A s ≤ ε) → ∃ X, S.IsCritical X ∧
        ∃ g ∈ F.cylinder.gaugeGroup, ∀ t ∈ Icc (a + 1) (b - 1), ∀ y,
          ‖S.gradient (timeSlice A t) y‖ ≤ C * Real.exp (-δ * min (t - a) (b - t)) ∧
            ‖F.cylinder.gaugeTransform g A (t, y) - liftForm (X y)‖ ≤
              C * Real.exp (-δ * min (t - a) (b - t)) := by
  obtain ⟨ε, hε, δ, hδ, C, hC, hvel⟩ := S.exists_velocity_le_of_windows hS
  obtain ⟨δ', hδ', C', hC', hnear⟩ := S.exists_norm_sub_le_gradient hS
  refine ⟨ε, hε, δ, hδ, C + C / δ + C' * C, by positivity, max 2 (2 * C / (δ * δ')),
    fun A a b h hab hwin => ?_⟩
  obtain ⟨u, hu, -, hu0⟩ := F.exists_temporalGauge h.isConnection
  have hB := h.gaugeTransform hu
  set B := F.cylinder.gaugeTransform u A
  have hflow : S.IsFlowLine (Ioo a b) (timeSlice B) :=
    S.isFlowLine_timeSlice hB.isConnection hu0 hB.selfDualCurvature_add
  have hgrad (t : ℝ) (y : N) : ‖S.gradient (timeSlice B t) y‖ = ‖S.gradient (timeSlice A t) y‖ := by
    rw [timeSlice_gaugeTransform hu.1, S.norm_gradient_gaugeTransform
      (h.isConnection.isConnectionPath_timeSlice.isConnection t)
      (QuaternionBundle.slice_mem_gaugeGroup hu t)]
  have hv := hvel (timeSlice B) a b hflow fun t hat htb => by
    refine (intervalIntegral.integral_congr_ae ?_).trans_le (hwin t hat htb)
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton b)] with s hs hs'
    rw [uIoc_of_le (by linarith)] at hs'
    simp only [hgrad]
    exact (h.sliceEnergy_eq ⟨hat.trans_lt hs'.1, lt_of_le_of_ne (hs'.2.trans htb) hs⟩).symm
  obtain ⟨hr2, hr⟩ := max_le_iff.1 (le_sub_iff_add_le'.2 hab)
  have hm : (a + b) / 2 ∈ Icc (a + 1) (b - 1) := ⟨by linarith, by linarith⟩
  set m := C * Real.exp (-δ * ((b - a) / 2))
  have hmid (t : ℝ) : min (t - a) (b - t) ≤ (b - a) / 2 := by
    rcases le_total t ((a + b) / 2) with ht | ht
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)
  have hm1 : min ((a + b) / 2 - a) (b - (a + b) / 2) = (b - a) / 2 := by
    rw [min_eq_left (by linarith)]
    ring
  have hmδ : m ≤ δ' := by
    have h1 := Real.add_one_le_exp (δ * ((b - a) / 2))
    have h2 : C ≤ δ' * Real.exp (δ * ((b - a) / 2)) := by
      rw [div_le_iff₀ (by positivity)] at hr
      nlinarith
    rw [← mul_le_mul_iff_left₀ (Real.exp_pos (δ * ((b - a) / 2))), mul_assoc, ← Real.exp_add]
    simpa using h2
  obtain ⟨X, hX, g, hg, hgX⟩ := hnear _ (hflow.isConnectionPath.isConnection _) m hmδ fun y =>
    (hv _ hm y).trans_eq (by rw [hm1])
  refine ⟨X, hX, u * fun p => g p.2, mul_mem hu (QuaternionBundle.static_mem_gaugeGroup hg),
    fun t ht y => ⟨?_, ?_⟩⟩
  · refine ((hgrad t y).symm.trans_le (hv t ht y)).trans (mul_le_mul_of_nonneg_right ?_
      (Real.exp_pos _).le)
    have h1 : 0 ≤ C / δ + C' * C := by positivity
    linarith
  have h1 := norm_sub_middle_le hδ hC.le (fun r hr => hflow.hasDerivAt r
    ⟨by linarith [hr.1], by linarith [hr.2]⟩ y) (fun r hr => (norm_neg _).trans_le (hv r hr y)) ht
  have h2 : liftForm (F.gaugeTransform g (timeSlice B t) y) - liftForm (X y) =
      liftForm (F.gaugeTransform g (timeSlice B t) y - X y) :=
    PiLp.ext (Fin.cases (sub_zero 0) fun _ => rfl)
  rw [QuaternionBundle.gaugeTransform_mul hu (QuaternionBundle.static_mem_gaugeGroup hg),
    QuaternionBundle.gaugeTransform_static hg hu0, h2, norm_liftForm]
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (F.gaugeTransform g (timeSlice B ((a + b) / 2)) y) _).trans ((add_le_add
      ((QuaternionBundle.norm_gaugeTransform_sub_gaugeTransform (hg.2 y) _ _).trans_le h1)
      (hgX y)).trans ?_)
  have h3 : m ≤ C * Real.exp (-δ * min (t - a) (b - t)) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [hmid t])) hC.le
  have h4 := mul_le_mul_of_nonneg_left h3 hC'.le
  have h5 : 0 ≤ C * Real.exp (-δ * min (t - a) (b - t)) := by positivity
  linarith

end SliceTerm

end FurtherProofs.InstantonKnot
