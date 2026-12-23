/-
Sections over the left half of a long neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.HalfTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.WedgeForms

/-!
# Equations for sections over the left half

Connections and forms on a manifold with a long neck are cut off behind the middle of the neck.  On
the left half they satisfy the same equations and have the same norms.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.eLpNorm_leftSection_le`: Lebesgue norms.
* `FurtherProofs.InstantonKnot.LongNeck.IsHalfTerm.equation_leftSection`: the equation.
* `FurtherProofs.InstantonKnot.LongNeck.IsHalfTerm.deformation_add_deriv_leftSection`: the
  linearised equation.
-/

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter Manifold Function
open FurtherProofs.PropertyP (FormSpace halfCut_eq_zero abs_halfCut_le)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I' L]
  [SigmaCompactSpace L] {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*}
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R]
  [ChartedSpace H'' R] [IsManifold I'' ∞ R] {s : L → ℝ} {s' : R → ℝ} {r : ℝ}

section Norm

variable {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' L n} {T'' : MetricFrame I'' R n}
  (X : LongNeck T' s T'' s' T r) (hr : 2 ≤ r) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : M → V} {p : ℝ≥0∞}
include hr

/-- **The Lebesgue norms** of sections over the left half. -/
theorem eLpNorm_leftSection_le (f : M → V) (p : ℝ≥0∞) (U : Set L) :
    eLpNorm (X.leftSection V f) p (T'.volume.restrict U) ≤
      eLpNorm f p (T.volume.restrict (X.left '' (X.left.source ∩ U))) := by
  have h1 : support (X.leftSection V f) ⊆ X.left.source := fun x hx => by
    by_contra h
    rw [X.isNeckHalf_left.source_eq, mem_ofPred, not_lt] at h
    refine hx ?_
    show PropertyP.halfCut (s x - r) • f (X.left x) = 0
    rw [halfCut_eq_zero (by linarith), zero_smul]
  rw [← eLpNorm_restrict_eq_of_support_subset h1,
    Measure.restrict_restrict X.left.open_source.measurableSet,
    X.isNeckHalf_left.eLpNorm_image inter_subset_left]
  refine eLpNorm_mono fun x => ?_
  show ‖PropertyP.halfCut (s x - r) • f (X.left x)‖ ≤ _
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_halfCut_le _)

theorem eLpNorm_leftSection_ne_top (hf : eLpNorm f p T.volume ≠ ⊤) :
    eLpNorm (X.leftSection V f) p T'.volume ≠ ⊤ := by
  rw [← Measure.restrict_univ (μ := T'.volume)]
  exact (((X.eLpNorm_leftSection_le hr f p univ).trans
    (eLpNorm_mono_measure _ Measure.restrict_le_self)).trans_lt (lt_top_iff_ne_top.2 hf)).ne

end Norm

variable {T : MetricFrame I M 4} {T' : MetricFrame I' L 4} {T'' : MetricFrame I'' R 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {X : LongNeck T' s T'' s' T r}
  {P : Perturbation F} {P' : Perturbation F'} {A a : M → FormSpace} {x : L}

namespace IsHalfTerm

variable (h : X.IsHalfTerm P P') (hr : 2 ≤ r) (hA : F.IsConnection A)
include h hr hA

omit [BoundarylessManifold I' L] [SigmaCompactSpace L] in
/-- **Connections** over the left half. -/
theorem isConnection_leftSection : F'.IsConnection (X.leftSection FormSpace A) :=
  X.isNeckHalf_left.isConnection_toHalf h.isIdentification X.isNeckTime_left hr hA

variable [BoundarylessManifold I M]

omit [SigmaCompactSpace L] in
/-- **The equation** over the left half. -/
theorem equation_leftSection (hx : s x < r) :
    P'.equation (X.leftSection FormSpace A) x = P.equation A (X.left x) :=
  (h.equation_eq hA (h.isConnection_leftSection hr hA) (by linarith) (by linarith)
    (fun y hy => (X.leftSection_apply A (by linarith)).symm) hx).symm

/-- **The linearised equation** over the left half. -/
theorem deformation_add_deriv_leftSection [T2Space L] (ha : F.IsConnection a)
    (h2 : eLpNorm a 2 T.volume ≠ ⊤) (hx : s x < r) :
    F'.deformation (X.leftSection FormSpace A) (X.leftSection FormSpace a) x +
        P'.deriv (X.leftSection FormSpace A) (X.leftSection FormSpace a) x =
      F.deformation A a (X.left x) + P.deriv A a (X.left x) := by
  have h1 (f : M → FormSpace) {y : L} (hy : s y < r) : f (X.left y) = X.leftSection FormSpace f y :=
    (X.leftSection_apply f (by linarith)).symm
  refine congrArg₂ (· + ·) (QuaternionBundle.deformation_comp h.isIdentification ?_
    (ha.1.isDiffAt _) (h1 A hx).symm ?_).symm (h.deriv_eq hA (h.isConnection_leftSection hr hA)
      (by linarith) (by linarith) (fun y => h1 A) ha (h.isConnection_leftSection hr ha) h2
      (X.eLpNorm_leftSection_ne_top hr h2) (fun y => h1 a) hx).symm
  · rw [X.isNeckHalf_left.source_eq]
    exact hx.trans (by linarith)
  · filter_upwards [(isOpen_lt X.isNeckTime_left.contMDiff.continuous continuous_const).mem_nhds hx]
      with y hy using (h1 a hy).symm

end IsHalfTerm

end FurtherProofs.InstantonKnot.LongNeck
