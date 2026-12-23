/-
The charge of a connection on a piece of a cylinder over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Segment
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.Cylinder

/-!
# The charge on a piece of a cylinder

The charge of a connection on the cylinder over a closed three-orbifold between two times is the
difference of the values of the Chern-Simons function at the slices.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsConnection.intervalCharge_eq`
-/

open scoped Manifold Quaternion
open MeasureTheory
open FurtherProofs.InstantonKnot (pathForm timeSlice)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] [CompactSpace N] [T2Space N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {A : ℝ × N → FormSpace}

/-- **The charge between two times** is the difference of the values of the Chern-Simons function at
the slices. -/
theorem IsConnection.intervalCharge_eq (hA : F.cylinder.IsConnection A) (s t : ℝ) :
    F.intervalCharge A s t = F.chernSimonsDifference (timeSlice A s) (timeSlice A t) := by
  have ha := hA.isConnectionPath_timeSlice
  set c := timeSlice A s
  have hc : F.IsConnection c := ha.isConnection s
  have hc' := hc.path.isConnection_pathForm
  have h1 (t : ℝ) := hasDerivAt_integral_slice (isSmooth_transgression hc' hA) t
  obtain ⟨_, _, h0⟩ := hc.exists_energyDensity_pathForm_le
  simp only [divergence_transgression hc' hA, (h0 _).1, sub_zero] at h1
  have h2 (t : ℝ) : ∫ x, F.cylinder.transgression (pathForm fun _ => c) A (t, x) 0 ∂T.volume =
      ∫ x, F.cylinder.transgression (pathForm fun _ => c) (pathForm fun _ => timeSlice A t) (0, x) 0
        ∂T.volume := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have h3 {b : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hb : F.IsConnection b) (s : ℝ) (i j : Fin 3) :
        F.cylinder.curvature (pathForm fun _ => b) i.succ j.succ (s, x) = F.curvature b i j x :=
      F.curvature_cylinder_succ (hb.path.isConnection_pathForm.1.isDiffAt _) i j
    have h4 (i j : Fin 3) : F.cylinder.curvature A i.succ j.succ (t, x) =
        F.curvature (timeSlice A t) i j x := F.curvature_cylinder_succ (hA.1.isDiffAt _) i j
    simp only [transgression, PropertyP.wedgeField, Fin.cons_zero, h3 hc, h3 (ha.isConnection t),
      h4]
    rfl
  have h3 : Continuous fun t => ∫ x, F.cylinder.chargeDensity A (t, x) ∂T.volume := by
    simpa using continuous_parametric_integral_of_continuous (μ := T.volume)
      (f := fun t x => F.cylinder.chargeDensity A (t, x)) (continuous_chargeDensity hA)
        isCompact_univ
  rw [intervalCharge, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h1 t)
    (h3.intervalIntegrable s t), mul_sub, h2, h2]
  exact (congrArg (_ - ·) (F.chernSimonsDifference_self c)).trans (sub_zero _)

end FurtherProofs.Orbifold.QuaternionBundle
