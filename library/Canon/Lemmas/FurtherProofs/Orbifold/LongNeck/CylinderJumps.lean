/-
Gauge transformations of the halves of a neck one half of which is a cylinder.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.StaticGauge
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.AttachedCylinder
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Jumps

/-!
# Cylinders can be joined to an end

A gauge transformation of a slice extends to the cylinder over it.  So all gauge transformations of
the slice of an end are jumps on the neck between the end and a cylinder.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.canBeJoined_laterCylinder`: an outgoing end.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.canBeJoined_swap_laterCylinder`: an incoming end.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {N₀ : SliceDatum J}
  (c : ℝ) (a : M → FormSpace) (b : ℝ × N₀.Slice → FormSpace)

/-- **A cylinder can be joined** to an outgoing end. -/
theorem canBeJoined_laterCylinder
    (W : F.Ends (Sum.elim (fun _ : Fin 1 => N₀) N) (Sum.elim (fun _ => 1) ε)) :
    W.CanBeJoined (N₀.laterCylinder c) a b := fun _ _ _ _ _ _ _ _ h hh _ =>
  have h1 := inv_mem_gaugeGroup (hh 0)
  ⟨1, one_mem _, fun p => (h 0 p.2)⁻¹, static_mem_gaugeGroup h1, fun _ => 1,
    Sum.rec (fun _ y => (h 0 y)⁻¹) fun _ y => (h 0 y)⁻¹, 0, fun _ => one_mem _,
    Sum.rec (fun _ => h1) fun _ => h1, fun _ _ _ _ => rfl,
    Sum.rec (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl, fun k y => by
      obtain rfl := Subsingleton.elim k 0
      exact (mul_inv_cancel₀ (norm_ne_zero_iff.1 (((hh 0).2 y).trans_ne one_ne_zero))).symm⟩

omit [J.Boundaryless] in
/-- **A cylinder can be joined** to an incoming end. -/
theorem canBeJoined_swap_laterCylinder
    (W : F.Ends (Sum.elim (fun _ : Fin 1 => N₀) N) (Sum.elim (fun _ => -1) ε)) :
    (N₀.laterCylinder c).swap.CanBeJoined W b a := fun _ _ _ _ _ _ _ _ h hh _ =>
  ⟨fun p => h 0 p.2, static_mem_gaugeGroup (hh 0), 1, one_mem _,
    Sum.rec (fun _ => h 0) fun _ => h 0, fun _ => 1, 0, Sum.rec (fun _ => hh 0) fun _ => hh 0,
    fun _ => one_mem _, Sum.rec (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl, fun _ _ _ _ => rfl,
    fun k y => by
      obtain rfl := Subsingleton.elim k 0
      exact (mul_one _).symm⟩

end FurtherProofs.Orbifold.QuaternionBundle.Ends
