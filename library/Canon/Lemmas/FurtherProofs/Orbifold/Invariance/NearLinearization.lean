/-
The linearised problems at sums of a field and of small variations, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.Family
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.NearbySolutions
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.SliceLinearization
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.FieldOperator

/-!
# Linearised problems near a field over orbifolds

The linearised problems of a family of equations at the sums of a field and of small variations of
class `L²_1` are close to the one at the field.

## Main results

* `FurtherProofs.Orbifold.Family.stronglyMeasurable_equation`: the equation is measurable.
* `FurtherProofs.Orbifold.Family.exists_isSliceMap_of_isSolution`: the equation with gauge
  fixing near a solution.
* `FurtherProofs.Orbifold.Family.eventually_exists_isLinearization`: the linearised problems.
-/

open scoped Manifold ContDiff Topology NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.InstantonKnot (ImaginaryForm)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.Family

/-- Balls of operators. -/
private theorem setOf_norm_sub_le_mem_nhds {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L₀ : X →L[ℝ] Y) {ε : ℝ} (hε : 0 < ε) :
    {L | ‖L - L₀‖ ≤ ε} ∈ 𝓝 L₀ := by
  filter_upwards [Metric.closedBall_mem_nhds L₀ hε] with L hL
  exact mem_closedBall_iff_norm.1 hL

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ Φ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {P : Family F Λ}
  {c : Λ → (M → FormSpace) → Φ} {z y : Λ × (M → FormSpace)}
  {Ψ : Λ × F.imaginaryForms.jets → Lp (ImaginaryForm 4) 2 T.volume × Φ}
  {x : Λ × F.imaginaryForms.jets} {C : ℝ≥0}

omit [NormedSpace ℝ Φ] [NormedAddCommGroup Φ] in
/-- The equation is measurable. -/
theorem stronglyMeasurable_equation [I.Boundaryless] (hz : F.IsConnection z.2) :
    StronglyMeasurable ((P.problem c).equation z) := by
  obtain ⟨Q, -, hQ, -⟩ := P.exists_perturbation z.1
  have h := (Q.isSmooth hz).stronglyMeasurable
  rw [hQ] at h
  exact ((F.stretch (P.metric z.1)).isSmooth_selfDualCurvature
    ((F.isConnection_components (P.metric z.1)).2 hz).1).stronglyMeasurable.add h

variable [FiniteDimensional ℝ Λ]

/-- **The slice map at a solution** on an orbifold with ends. -/
theorem exists_isSliceMap_of_isSolution [T2Space M] [I.Boundaryless] {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
    [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    [J.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J} {ε : κ → ℝ} (W : F.Ends N ε)
    (hc : F.theory.IsCondition c) (hz : (P.problem c).IsSolution z) :
    ∃ Ψ : Λ × F.imaginaryForms.jets → Lp (ImaginaryForm 4) 2 T.volume × Φ,
      ContDiff ℝ 2 Ψ ∧ (P.problem c).IsSliceMap z Ψ ∧ Ψ 0 = 0 := by
  obtain ⟨C, hC⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨Ψ, hΨ, hΨ'⟩ := P.exists_isSliceMap hc hz.isField
    (by rw [hz.equation_eq_zero]; exact MemLp.zero) (F.imaginaryForms.isEmbedded hC)
  exact ⟨Ψ, hΨ, hΨ', hΨ'.apply_zero hz⟩

variable [I.Boundaryless] (hc : F.theory.IsCondition c) (hC : F.imaginaryForms.IsEmbedded C)
  (hΨ : (P.problem c).IsSliceMap z Ψ) (hz : F.IsConnection z.2)
include hc hC hΨ hz

/-- **The linearised problems at small variations** of a field are close to the one at the field. -/
theorem eventually_exists_isLinearization [T2Space M] (hd : ContDiff ℝ 1 Ψ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 0, ∀ y, F.theory.IsTranslate z x y → F.theory.IsField y.2 →
      ∃ L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ,
        (P.problem c).IsLinearization y L ∧ ‖L - fderiv ℝ Ψ 0‖ ≤ ε := by
  filter_upwards [hΨ.eventually_linearization_mem hd P.isSmoothFamily_metric P.isCompact_core
    (fun l _ hx => P.metric_eq_one l hx) hz.1 hC
      (setOf_norm_sub_le_mem_nhds (fderiv ℝ Ψ 0) hε)] with x hx y hy hy'
  obtain ⟨L, hL⟩ := exists_isLinearization (P := P) hc hy' hC
  obtain ⟨w, hw, rfl⟩ := hy
  exact ⟨L, hL, hx w L hw hL⟩

end FurtherProofs.Orbifold.Family
