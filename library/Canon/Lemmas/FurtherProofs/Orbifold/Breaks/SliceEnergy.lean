/-
The energy of connections in the slices of a cylinder.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.FlowLine
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationCurvature
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.TemporalGauge

/-!
# The energy in the slices

The energy of a connection on the cylinder over a closed three-orbifold in a slice is the square of
the norm of its curvature in the direction of the time.  At the times at which the connection solves
the equation of anti-self-duality with a slice term, this is the square of the norm of the gradient
of the perturbed Chern-Simons function.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.sliceEnergy F A t`: the energy in a slice.
* `FurtherProofs.Orbifold.SliceTerm.IsSolutionOn S s A`: solutions at the times in `s`.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.IsSolutionOn.sliceEnergy_eq`: the energy of a solution.
* `FurtherProofs.Orbifold.SliceTerm.IsSolutionOn.exists_isFlowLine`: solutions are gradient
  lines after a gauge transformation.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (timeSlice translate)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [OrbifoldSpace I N] [I.Boundaryless]

omit [I.Boundaryless] in
/-- **The slices of a gauge transform.** -/
theorem timeSlice_gaugeTransform {n : ℕ} {T : MetricFrame I N n} {F : QuaternionBundle T}
    {u : ℝ × N → ℍ[ℝ]} (hu : F.cylinder.IsSmooth u)
    (A : ℝ × N → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]) (t : ℝ) :
    timeSlice (F.cylinder.gaugeTransform u A) t =
      F.gaugeTransform (fun y => u (t, y)) (timeSlice A t) :=
  funext fun y => PiLp.ext fun i =>
    congrArg (fun v => (u (t, y))⁻¹ * A (t, y) i.succ * u (t, y) + (u (t, y))⁻¹ * v)
      (MetricBundle.cylinder_deriv_succ (hu.isDiffAt (t, y)) i)

omit [I.Boundaryless] in
/-- The slices of a gauge transformation of the cylinder. -/
theorem QuaternionBundle.slice_mem_gaugeGroup {n : ℕ} {T : MetricFrame I N n}
    {F : QuaternionBundle T} {u : ℝ × N → ℍ[ℝ]} (hu : u ∈ F.cylinder.gaugeGroup) (t : ℝ) :
    (fun y => u (t, y)) ∈ F.gaugeGroup :=
  ⟨hu.1.slice t, fun y => hu.2 (t, y)⟩

/-- Translates of connections. -/
theorem QuaternionBundle.IsConnection.comp_translate {n : ℕ} {T : MetricFrame I N n}
    {F : QuaternionBundle T} {A : ℝ × N → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]}
    (hA : F.cylinder.IsConnection A) (c : ℝ) : F.cylinder.IsConnection (A ∘ translate N c) :=
  ⟨MetricBundle.isSmooth_iff.2 fun p => ((F.toMetricBundle.isIdentification_translate
    c).forms.isSmoothAt_comp_iff (mem_univ p)).2 (hA.1.isSmoothAt _), fun _ => hA.2 _⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T} {A : ℝ × N → FormSpace}

variable (F) in
/-- The energy of a connection on the cylinder in the slice of the time `t`. -/
def QuaternionBundle.sliceEnergy (A : ℝ × N → FormSpace) (t : ℝ) : ℝ :=
  ∫ y, ∑ i : Fin 3, ‖F.cylinder.curvature A 0 i.succ (t, y)‖ ^ 2 ∂T.volume

omit [I.Boundaryless] in
theorem QuaternionBundle.sliceEnergy_nonneg (A : ℝ × N → FormSpace) (t : ℝ) :
    0 ≤ F.sliceEnergy A t :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The energy depends continuously on the time. -/
theorem QuaternionBundle.IsConnection.continuous_sliceEnergy
    [CompactSpace N] (hA : F.cylinder.IsConnection A) : Continuous (F.sliceEnergy A) := by
  unfold QuaternionBundle.sliceEnergy
  simpa using continuous_parametric_integral_of_continuous (μ := T.volume)
    (f := fun t y => ∑ i : Fin 3, ‖F.cylinder.curvature A 0 i.succ (t, y)‖ ^ 2)
    hA.continuous_sum_sq_curvature_zero isCompact_univ

namespace SliceTerm

open FurtherProofs.InstantonKnot (timeSlice translate)

/-- The connection `A` on the cylinder solves the equation of anti-self-duality with the slice term
`S` at the times in `s`. -/
structure IsSolutionOn (S : SliceTerm F) (s : Set ℝ) (A : ℝ × N → FormSpace) : Prop where
  isConnection : F.cylinder.IsConnection A
  selfDualCurvature_add : ∀ t ∈ s, ∀ y i,
    F.cylinder.selfDualCurvature A i (t, y) + S.toFun (timeSlice A t) y i = 0

namespace IsSolutionOn

open FurtherProofs.InstantonKnot (timeSlice translate)

variable {S : SliceTerm F} {s s' : Set ℝ}

omit [I.Boundaryless] in
theorem mono (h : S.IsSolutionOn s A) (hs : s' ⊆ s) : S.IsSolutionOn s' A :=
  ⟨h.isConnection, fun t ht => h.selfDualCurvature_add t (hs ht)⟩

variable (h : S.IsSolutionOn s A)
include h

/-- The curvature of a solution in the direction of the time. -/
theorem curvature_eq {t : ℝ} (ht : t ∈ s) (y : N) (i : Fin 3) :
    F.cylinder.curvature A 0 i.succ (t, y) = -S.gradient (timeSlice A t) y i := by
  have h1 := h.selfDualCurvature_add t ht y i
  rw [QuaternionBundle.selfDualCurvature, PropertyP.selfDual,
    QuaternionBundle.curvature_cylinder_succ (h.isConnection.1.isDiffAt _), add_assoc] at h1
  exact eq_neg_of_add_eq_zero_left h1

/-- **The energy of a solution** in a slice is the square of the norm of the gradient. -/
theorem sliceEnergy_eq {t : ℝ} (ht : t ∈ s) :
    F.sliceEnergy A t = ∫ y, ‖S.gradient (timeSlice A t) y‖ ^ 2 ∂T.volume :=
  integral_congr_ae (ae_of_all _ fun y => by
    simp only [h.curvature_eq ht, norm_neg, PiLp.norm_sq_eq_of_L2])

/-- Transforms of solutions are solutions. -/
theorem gaugeTransform [T2Space N] {u : ℝ × N → ℍ[ℝ]} (hu : u ∈ F.cylinder.gaugeGroup) :
    S.IsSolutionOn s (F.cylinder.gaugeTransform u A) := by
  refine ⟨h.isConnection.gaugeTransform hu, fun t ht y i => ?_⟩
  rw [timeSlice_gaugeTransform hu.1, QuaternionBundle.selfDualCurvature_gaugeTransform
    (h.isConnection.1.isDiffAt _) (hu.1.isSmoothAt _)
      (QuaternionBundle.ne_zero_of_mem_gaugeGroup hu _), S.toFun_gaugeTransform
      (h.isConnection.isConnectionPath_timeSlice.isConnection t)
      (QuaternionBundle.slice_mem_gaugeGroup hu t), ← add_mul, ← mul_add,
    h.selfDualCurvature_add t ht, mul_zero, zero_mul]

/-- **Solutions are gradient lines** after a gauge transformation. -/
theorem exists_isFlowLine [T2Space N] :
    ∃ B, S.IsFlowLine s B ∧ ∀ t, ∃ g ∈ F.gaugeGroup, B t = F.gaugeTransform g (timeSlice A t) := by
  obtain ⟨u, hu, -, hu0⟩ := F.exists_temporalGauge h.isConnection
  refine ⟨_, S.isFlowLine_timeSlice (h.gaugeTransform hu).isConnection hu0
    (h.gaugeTransform hu).selfDualCurvature_add, fun t => ⟨_,
      QuaternionBundle.slice_mem_gaugeGroup hu t, timeSlice_gaugeTransform hu.1 A t⟩⟩

end IsSolutionOn

end SliceTerm

section Translate

/-- The energy of translates. -/
theorem QuaternionBundle.IsConnection.sliceEnergy_comp_translate (hA : F.cylinder.IsConnection A)
    (c t : ℝ) : F.sliceEnergy (A ∘ translate N c) t = F.sliceEnergy A (t + c) :=
  integral_congr_ae (ae_of_all _ fun y => by
    simp only [QuaternionBundle.curvature_comp (F' := F.cylinder) (F := F.cylinder)
      (F.toMetricBundle.isIdentification_translate c) (mem_univ (t, y)) (hA.1.isDiffAt _)]
    rfl)

/-- Translates of solutions. -/
theorem SliceTerm.IsSolutionOn.comp_translate {S : SliceTerm F} {s : Set ℝ}
    (h : S.IsSolutionOn s A) (c : ℝ) : S.IsSolutionOn ((· + c) ⁻¹' s) (A ∘ translate N c) :=
  ⟨h.isConnection.comp_translate c, fun t ht y i => by
    rw [QuaternionBundle.selfDualCurvature_comp (F' := F.cylinder) (F := F.cylinder)
      (F.toMetricBundle.isIdentification_translate c) (mem_univ (t, y))
        (h.isConnection.1.isDiffAt _)]
    exact h.selfDualCurvature_add (t + c) ht y i⟩

end Translate

end FurtherProofs.Orbifold
