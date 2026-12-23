/-
Gauge transformations on a cylinder which do not depend on the time.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.SliceEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.GaugeSequence
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Ends

/-!
# Static gauge transformations

The gauge transformations of a slice act on the cylinder.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.static_mem_gaugeGroup`: they are gauge
  transformations of the cylinder.
* `FurtherProofs.InstantonKnot.QuaternionBundle.gaugeTransform_static`: the transform of a path of
  connections.
* `FurtherProofs.InstantonKnot.QuaternionBundle.norm_gaugeTransform_static_sub`: the distance to
  constant connections.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {T : MetricFrame I N 3} {F : QuaternionBundle T} {g : N → ℍ[ℝ]}

/-- Gauge transformations of the slice act on the cylinder. -/
theorem static_mem_gaugeGroup (hg : g ∈ F.gaugeGroup) :
    (fun p : ℝ × N => g p.2) ∈ F.cylinder.gaugeGroup :=
  ⟨fun k => (hg.1 k).comp contMDiff_snd.contMDiffOn fun _ hp => hp, fun p => hg.2 p.2⟩

/-- The transform of a connection without component in the direction of the time. -/
theorem gaugeTransform_static [BoundarylessManifold I N] (hg : g ∈ F.gaugeGroup)
    {A : ℝ × N → FormSpace} (hA : ∀ p, A p 0 = 0) (t : ℝ) (y : N) :
    F.cylinder.gaugeTransform (fun p => g p.2) A (t, y) =
      liftForm (F.gaugeTransform g (timeSlice A t) y) := by
  have h1 := (static_mem_gaugeGroup hg).1
  refine PiLp.ext (Fin.cases ?_ fun i => ?_)
  · have h2 : F.cylinder.deriv 0 (fun p => g p.2) (t, y) = 0 :=
      (MetricBundle.cylinder_deriv_zero (h1.isDiffAt (t, y))).trans (deriv_const t (g y))
    rw [gaugeTransform_apply, hA]
    refine (congrArg (fun v => _ + _ * v) h2).trans ?_
    simp [liftForm]
  · exact congrArg (fun a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => a y i)
      (timeSlice_gaugeTransform h1 A t)

/-- They preserve distances to the connections of the slice. -/
theorem norm_gaugeTransform_static_sub [BoundarylessManifold I N]
    (hg : g ∈ F.gaugeGroup) (A : ℝ × N → FormSpace) (b : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])
    (t : ℝ) (y : N) : ‖F.cylinder.gaugeTransform (fun p => g p.2) A (t, y) -
      liftForm (F.gaugeTransform g b y)‖ = ‖A (t, y) - liftForm (b y)‖ := by
  rw [← norm_gaugeTransform_sub_gaugeTransform (F := F.cylinder) (u := fun p => g p.2)
    (x := (t, y)) (hg.2 y) A fun p => liftForm (b p.2)]
  exact congrArg (fun v => ‖_ - v‖)
    (gaugeTransform_static hg (A := fun p => liftForm (b p.2)) (fun _ => rfl) t y).symm

end FurtherProofs.InstantonKnot.QuaternionBundle
