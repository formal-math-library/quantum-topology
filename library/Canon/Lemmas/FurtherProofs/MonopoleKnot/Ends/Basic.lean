/-
Necks and ends of four-manifolds with spin-c structures.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.End
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.OfficialPath
import Canon.MonopoleFloer.Perturbation

/-!
# Necks and ends

A neck of a four-manifold with a spin-c structure is a part which looks like a part of the cylinder
over a closed three-manifold, where the spin-c structure comes from the data of monopole Floer
theory: a frame, a vector field without zeros and a tame perturbation.  On a neck a field is a path
of pairs on the slices with one more function, the component of the connection along the path.  An
end is a neck which is one half of the cylinder.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum`: the data of monopole Floer theory on a closed
  connected three-manifold.
* `FurtherProofs.MonopoleKnot.SpincBundle.Neck`: the necks.
* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.slice`,
  `FurtherProofs.MonopoleKnot.SpincBundle.Neck.time`: a field on a neck as a path of pairs and a
  path of functions.
* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.term`: the perturbation of the slices as a term of
  the equation.
* `FurtherProofs.MonopoleKnot.SpincBundle.End`: the ends.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The data of monopole Floer theory on a closed connected three-manifold. -/
structure SliceDatum where
  /-- The three-manifold. -/
  Slice : Type
  [topologicalSpace : TopologicalSpace Slice]
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Slice]
  [isManifold : IsManifold (𝓡 3) ∞ Slice]
  [compactSpace : CompactSpace Slice]
  [connectedSpace : ConnectedSpace Slice]
  [t2Space : T2Space Slice]
  /-- The frame, which stands for the metric. -/
  frame : Fin 3 → (y : Slice) → TangentSpace (𝓡 3) y
  isLocalFrameOn : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ frame univ
  /-- The vector field, which stands for the spin-c structure. -/
  field : (y : Slice) → TangentSpace (𝓡 3) y
  contMDiff_field : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    fun y => (⟨y, field y⟩ : TangentBundle (𝓡 3) Slice)
  field_ne_zero (y : Slice) : field y ≠ 0
  /-- The perturbation of the gradient. -/
  perturbation : MonopoleFloer.Field Slice → MonopoleFloer.Field Slice
  isTame : letI : MeasurableSpace Slice := borel Slice
    haveI : BorelSpace Slice := ⟨rfl⟩
    IsTame isLocalFrameOn field perturbation
  /-- The allowed pairs: only these monopoles are generators. -/
  allowed : Set (MonopoleFloer.Field Slice) := univ
  gaugeField_mem (g : Slice → ℂ) (x : MonopoleFloer.Field Slice) : g ∈ gaugeGroup Slice →
    x ∈ allowed → gaugeField isLocalFrameOn field g x ∈ allowed := by exact fun _ _ _ _ => trivial

namespace SliceDatum

variable (D : SliceDatum)

instance : TopologicalSpace D.Slice := D.topologicalSpace

instance : ChartedSpace (EuclideanSpace ℝ (Fin 3)) D.Slice := D.chartedSpace

instance : IsManifold (𝓡 3) ∞ D.Slice := D.isManifold

instance : CompactSpace D.Slice := D.compactSpace

instance : ConnectedSpace D.Slice := D.connectedSpace

instance : T2Space D.Slice := D.t2Space

instance : MeasurableSpace D.Slice := borel _

instance : BorelSpace D.Slice := ⟨rfl⟩

/-- The metric of the slice. -/
def metric : MetricFrame (𝓡 3) D.Slice 3 :=
  (sliceCover D.isLocalFrameOn D.contMDiff_field D.field_ne_zero).toMetricFrame

/-- The spin-c structure of the cylinder over the slice. -/
def spinc : SpincBundle D.metric.cylinder :=
  cylinderSpinors D.isLocalFrameOn D.contMDiff_field D.field_ne_zero

/-- A path of functions and a path of pairs on the slice are a field on the cylinder. -/
def pathEquiv : (ℝ → D.Slice → ℝ) × (ℝ → MonopoleFloer.Field D.Slice) ≃
    (ℝ × D.Slice → PairSpace) :=
  Equiv.ofBijective _ (bijective_toPath D.isLocalFrameOn D.contMDiff_field D.field_ne_zero)

end SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}

/-- A neck of a four-manifold with a spin-c structure. -/
structure SpincBundle.Neck (S : SpincBundle T) where
  /-- The data of the slice. -/
  datum : SliceDatum
  /-- The times of the neck. -/
  times : Set ℝ
  /-- The identification of a part of the cylinder with the neck. -/
  map : OpenPartialHomeomorph (ℝ × datum.Slice) M
  source_map : map.source = times ×ˢ univ
  isIdentification_plus : datum.spinc.plus.IsIdentification S.plus map
  isIdentification_minus : datum.spinc.minus.IsIdentification S.minus map

namespace SpincBundle.Neck

variable {S : SpincBundle T} (N : S.Neck)

/-- The component of the connection along the neck. -/
def time (v : M → PairSpace) : ℝ → N.datum.Slice → ℝ :=
  (N.datum.pathEquiv.symm fun p => v (N.map p)).1

/-- A field on the neck as a path of pairs on the slice. -/
def slice (v : M → PairSpace) : ℝ → MonopoleFloer.Field N.datum.Slice :=
  (N.datum.pathEquiv.symm fun p => v (N.map p)).2

open Classical in
/-- The term of the equation given by the perturbation of the slices, with the weight `β`. -/
def term (β : ℝ → ℝ) (v : M → PairSpace) (x : M) : PairSpace :=
  if x ∈ N.map.target then β (N.map.symm x).1 •
    N.datum.pathEquiv (0, fun t => N.datum.perturbation (N.slice v t)) (N.map.symm x)
  else 0

end SpincBundle.Neck

/-- A cylindrical end of a four-manifold with a spin-c structure. -/
structure SpincBundle.End (S : SpincBundle T) extends S.Neck where
  /-- The sign of the times on the end. -/
  sign : ℝ
  sign_mul_self : sign * sign = 1
  mem_times (t : ℝ) : t ∈ times ↔ 0 < sign * t

namespace SpincBundle.End

variable {S : SpincBundle T} (e : S.End)

/-- The end of the Riemannian manifold. -/
def toMetricEnd : T.End (𝓡 3) where
  Slice := e.datum.Slice
  frame := e.datum.metric
  sign := e.sign
  sign_mul_self := e.sign_mul_self
  map := e.map
  mem_source_map p := by simp [e.source_map, e.mem_times]
  isIdentification := e.isIdentification_plus.toIsIdentification

end SpincBundle.End

end FurtherProofs.MonopoleKnot
