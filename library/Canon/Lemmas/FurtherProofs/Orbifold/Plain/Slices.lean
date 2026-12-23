/-
Closed three-manifolds with perturbations as orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Breaks
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Breaks
import Canon.Lemmas.FurtherProofs.Orbifold.Plain.Terms

/-!
# Closed three-manifolds as slices

A closed three-manifold with a metric, a bundle and a perturbation of the Chern-Simons function is
an orbifold with such data.  The critical connections and their classes are the same.

## Main definitions

* `FurtherProofs.Orbifold.plainSlice N`: the slice as an orbifold.
* `FurtherProofs.Orbifold.plainClass`, `FurtherProofs.Orbifold.plainClassOf`: the classes of
  critical connections.

## Main results

* `FurtherProofs.Orbifold.isPlain_plainSlice`
* `FurtherProofs.Orbifold.isNear_plainSlice`: connections near a class.
-/

open scoped Manifold ContDiff Quaternion
open Set Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless]

attribute [local instance] plainSpace

/-- **A closed three-manifold** with a metric, a bundle and a perturbation, as an orbifold. -/
abbrev plainSlice (N : InstantonKnot.SliceDatum J) : SliceDatum J where
  Slice := N.Slice
  isNearlyDouble := haveI := isInvolutive_plainSpace J N.Slice; inferInstance
  frame := plainFrame N.frame
  bundle := plainQuaternions N.bundle
  term := (isPlain_plainBundle N.bundle.toMetricBundle).ofTerm N.term

variable {N : InstantonKnot.SliceDatum J}

theorem isPlain_plainSlice :
    (plainSlice N).bundle.toMetricBundle.IsPlain N.bundle.toMetricBundle :=
  isPlain_plainBundle N.bundle.toMetricBundle

/-- **The critical connections** are the same. -/
theorem isCritical_plainSlice {A : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} :
    (plainSlice N).term.IsCritical A ↔ N.term.IsCritical A :=
  isPlain_plainSlice.isCritical_iff fun A _ => isPlain_plainSlice.ofTerm_toFun N.term A

variable (N) in
/-- **The classes of critical connections** are the same. -/
def plainClass : N.CriticalClass ≃ (plainSlice N).CriticalClass :=
  Quotient.congr (Equiv.subtypeEquivRight fun _ => isCritical_plainSlice.symm) fun _ _ =>
    isPlain_plainSlice.isGaugeEquivalent_iff.symm

/-- The same classes, for a slice which is equal to the closed three-manifold. -/
def plainClassOf {N' : SliceDatum J} (h : plainSlice N = N') :
    N.CriticalClass ≃ N'.CriticalClass := h ▸ plainClass N

theorem isNear_plainSlice {δ : ℝ} {A : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    {s : N.CriticalClass} : (plainSlice N).IsNear δ A (plainClass N s) ↔ N.IsNear δ A s := by
  have h := isPlain_plainSlice (N := N)
  have h1 {g : N.Slice → ℍ[ℝ]} : g ∈ (plainSlice N).bundle.gaugeGroup ↔ g ∈ N.bundle.gaugeGroup :=
    SetLike.ext_iff.1 h.gaugeGroup_eq g
  constructor
  · rintro ⟨B, hB, g, hg, h2⟩
    exact ⟨⟨B.1, isCritical_plainSlice.1 B.2⟩, (plainClass N).injective hB, g, h1.1 hg,
      fun y => h.gaugeTransform_eq hg ▸ h2 y⟩
  · rintro ⟨B, hB, g, hg, h2⟩
    exact ⟨⟨B.1, isCritical_plainSlice.2 B.2⟩, congrArg (plainClass N) hB, g, h1.2 hg,
      fun y => (h.gaugeTransform_eq (h1.2 hg)).symm ▸ h2 y⟩

end FurtherProofs.Orbifold
