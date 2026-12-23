/-
The defect of a section under maps of the base.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.Defect
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Ends
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderConnection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Identification

/-!
# The defect of a section under maps of the base

The defect of a section with respect to two connections is compatible with identifications of
manifolds and with products with a line.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.defect_comp`: identifications.
* `FurtherProofs.InstantonKnot.QuaternionBundle.defect_liftForm`: cylinders.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N]

section General

variable {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph N M}
  {A B : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {f : M → ℍ[ℝ]}

/-- The defect under identifications. -/
theorem defect_comp (h : F'.toMetricBundle.IsIdentification F.toMetricBundle j) {x : N}
    (hx : x ∈ j.source) (hf : F.IsDiffAt f (j x)) :
    F'.defect (A ∘ j) (B ∘ j) (f ∘ j) x = F.defect A B f (j x) :=
  PiLp.ext fun i => by
    rw [defect_apply, defect_apply, h.deriv_comp hx hf]
    rfl

end General

variable {T : MetricFrame I M 3} {F : QuaternionBundle T} {A B : M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {f : M → ℍ[ℝ]} {p : ℝ × M}

/-- A section which does not depend on the time is smooth where it is so on the slices. -/
theorem isSmoothAt_comp_snd (hf : F.IsSmoothAt f p.2) : F.cylinder.IsSmoothAt (fun q => f q.2) p :=
  ContMDiffAt.comp p hf contMDiffAt_snd

/-- The defect on a cylinder. -/
theorem defect_liftForm (hf : F.IsSmoothAt f p.2) :
    F.cylinder.defect (fun q => liftForm (A q.2)) (fun q => liftForm (B q.2)) (fun q => f q.2) p =
      liftForm (F.defect A B f p.2) := by
  have h1 := (isSmoothAt_comp_snd hf).isDiffAt
  refine PiLp.ext (Fin.cases ?_ fun i => ?_)
  · rw [defect_apply, show F.cylinder.deriv 0 _ p = _ from MetricBundle.cylinder_deriv_zero h1]
    simp [liftForm]
  · rw [defect_apply,
      show F.cylinder.deriv i.succ _ p = _ from MetricBundle.cylinder_deriv_succ h1 i]
    simp [liftForm, defect_apply]

end FurtherProofs.InstantonKnot.QuaternionBundle
