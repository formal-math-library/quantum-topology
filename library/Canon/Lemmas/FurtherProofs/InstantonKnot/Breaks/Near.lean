/-
Connections on closed three-manifolds which are near critical classes.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.SliceEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Breaks
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SliceMean

/-!
# Connections near critical classes

Whether a connection on a closed three-manifold is near a critical class depends continuously on the
connection, and only on its class modulo gauge transformations.  So does the function of the slice
term.

## Main definition

* `FurtherProofs.InstantonKnot.SliceDatum.value s`: the function of the slice term at a class.

## Main results

* `FurtherProofs.InstantonKnot.SliceDatum.IsNear.abs_function_sub_le`: the function near a class.
* `FurtherProofs.InstantonKnot.SliceDatum.eventually_norm_timeSlice_sub_le`: the slices of a
  connection on the cylinder.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.SliceDatum

open QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {N : SliceDatum J} {δ η : ℝ}
  {A B : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {s s' : N.CriticalClass}

theorem IsNear.mono (h : N.IsNear δ A s) (hδ : δ ≤ η) : N.IsNear η A s := by
  obtain ⟨X, hX, g, hg, h⟩ := h
  exact ⟨X, hX, g, hg, fun y => (h y).trans hδ⟩

/-- Connections near a connection which is near a class. -/
theorem IsNear.of_norm_sub_le (h : N.IsNear δ A s) (hB : ∀ y, ‖B y - A y‖ ≤ η) :
    N.IsNear (η + δ) B s := by
  obtain ⟨X, hX, g, hg, h⟩ := h
  refine ⟨X, hX, g, hg, fun y => (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add ?_ (h y))⟩
  exact (norm_gaugeTransform_sub_gaugeTransform (hg.2 y) B A).trans_le (hB y)

/-- Transforms are near the same classes. -/
theorem IsNear.of_gaugeTransform {g : N.Slice → ℍ[ℝ]} (hg : g ∈ N.bundle.gaugeGroup)
    (h : N.IsNear δ (N.bundle.gaugeTransform g A) s) : N.IsNear δ A s := by
  obtain ⟨X, hX, u, hu, h⟩ := h
  exact ⟨X, hX, g * u, mul_mem hg hu, by rwa [gaugeTransform_mul hg hu]⟩

variable [J.Boundaryless]

/-- The function of the slice term at a critical class. -/
def value (N : SliceDatum J) (s : N.CriticalClass) : ℝ := N.term.function s.out.1

/-- The function of the slice term near a critical class. -/
theorem IsNear.abs_function_sub_le (h : N.IsNear δ A s)
    (hA : N.bundle.IsConnection A) :
    |N.term.function A - N.value s| ≤ N.term.bound * δ * N.frame.volume.real univ := by
  obtain ⟨X, rfl, g, hg, h⟩ := h
  obtain ⟨u, hu, hX⟩ : N.bundle.IsGaugeEquivalent (⟦X⟧ : N.CriticalClass).out.1 X.1 :=
    Quotient.exact (Quotient.out_eq (⟦X⟧ : N.CriticalClass))
  have h1 := SliceTerm.abs_function_sub_le (S := N.term) X.2.1
    ((hA.gaugeTransform hg).sub X.2.1) h
  rw [add_sub_cancel, N.term.function_gaugeTransform hA hg] at h1
  rwa [value, ← N.term.function_gaugeTransform (⟦X⟧ : N.CriticalClass).out.2.1 hu, hX]

/-- The slices depend continuously on the time. -/
theorem eventually_norm_timeSlice_sub_le {A : ℝ × N.Slice → FormSpace}
    (hA : N.bundle.cylinder.IsConnection A) (t : ℝ) (hδ : 0 < δ) :
    ∀ᶠ t' in 𝓝 t, ∀ y, ‖timeSlice A t' y - timeSlice A t y‖ ≤ δ := by
  have h1 := hA.isConnectionPath_timeSlice
  have h2 := (h1.isSmooth.sub (h1.isConnection t).path.isSmooth).continuous_norm
  refine (isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ?_).mono
    fun t' h y => h y (mem_univ y)
  refine (h2.tendsto (t, y)).eventually_le_const ?_
  simpa using hδ

end FurtherProofs.InstantonKnot.SliceDatum
