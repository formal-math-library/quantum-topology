/-
Smooth sections and connections on the slices of a cylinder in an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.SliceGauge
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Connection
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationCurvature
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SliceForms

/-!
# Connections on slices over orbifolds

A part of an orbifold is identified with a part of a cylinder.  Smooth sections and connections
restrict to the slices of the cylinder.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsSmoothAt.slice`: smooth sections.
* `FurtherProofs.Orbifold.QuaternionBundle.isConnection_slice`: connections.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open FurtherProofs.InstantonKnot.QuaternionBundle (sliceForm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I' N] [I'.Boundaryless] {n : ℕ}
  {T : MetricFrame I M (n + 1)} {S : MetricFrame I' N n} {F : QuaternionBundle T}
  {G : QuaternionBundle S} {j : OpenPartialHomeomorph (ℝ × N) M}
  {A a : M → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]} {u ξ : M → ℍ[ℝ]} {t : ℝ}

omit [I'.Boundaryless] in
/-- The slices of a section which is smooth at a point are smooth there. -/
theorem _root_.FurtherProofs.Orbifold.MetricBundle.IsSmoothAt.slice {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {G : MetricBundle S V}
    {f : ℝ × N → V} {y : N} (hf : G.cylinder.IsSmoothAt f (t, y)) :
    G.IsSmoothAt (fun y => f (t, y)) y :=
  InstantonKnot.MetricBundle.IsSmoothAt.slice (G := G.cover) hf

variable (h : G.cylinder.IsIdentification F.toMetricBundle j) (ht : ∀ y, (t, y) ∈ j.source)
include h ht

/-- The restriction of a connection to a slice. -/
theorem isConnection_slice (ha : F.IsConnection a) : G.IsConnection (sliceForm j t a) :=
  ⟨MetricBundle.isSmooth_iff.2 fun y => (G.isParallel_tailForm.isSmoothAt
    ((h.forms.isSmoothAt_comp_iff (ht y)).2 (ha.1.isSmoothAt _))).slice, fun _ _ => ha.2 _ _⟩

end FurtherProofs.Orbifold.QuaternionBundle
