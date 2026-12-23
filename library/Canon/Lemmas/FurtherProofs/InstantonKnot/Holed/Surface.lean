/-
Closed surfaces without a disc, with a cylinder near the hole.
-/
import Canon.Lemmas.Manifold.ComplexModel
import Canon.Lemmas.Manifold.TorusFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.End
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GlobalFrame
import Canon.Geometry.Manifold.RiemannSurface.ConformalSewing

/-!
# Surfaces with a hole

A closed Riemann surface without the closed unit disc of a coordinate has metrics which are a
cylinder near the hole.  The circles of the cylinder are circles about the hole, of radius
`exp (a * holeRadius t)` at the time `t`.

## Main definitions

* `FurtherProofs.InstantonKnot.unitTorus`: the flat torus of volume one.
* `FurtherProofs.InstantonKnot.holedSurface`: the surface with a hole.
* `FurtherProofs.InstantonKnot.holeRadius`: the logarithm of the radius at a given time.
* `FurtherProofs.InstantonKnot.HoledMetric`: metrics which are a cylinder near the hole.
* `FurtherProofs.InstantonKnot.HoledMetric.toEnd`: the hole as an end.
-/

open scoped Manifold ContDiff
open Set Manifold Metric TopologicalSpace

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The flat torus of volume one. -/
def unitTorus (d : ℕ) : MetricFrame (𝓡 d) (FlatTorus d) d :=
  .ofFrame FlatTorus.isLocalFrameOn_torusFrame

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {m : ℕ}

/-- A surface without the closed unit disc of a coordinate. -/
def holedSurface (c : BoundaryCoordinates X m) (i : Fin m) : Opens X :=
  ⟨((c.coord i).symm '' closedBall 0 1)ᶜ, (c.isClosed_symm_image_closedBall i).isOpen_compl⟩

/-- The logarithm of the radius at the time `t`, up to the scale: a smooth odd function of
`1 / (1 + t)`. -/
def holeRadius (t : ℝ) : ℝ := √((1 + t) ^ 2 + 1) - (1 + t)

/-- A metric on the surface with a hole which is a cylinder of circumference one near the hole.  The
hole is at late times if `ε = 1`, and at early times if `ε = -1`. -/
structure HoledMetric (c : BoundaryCoordinates X m) (i : Fin m) (a ε : ℝ) where
  /-- The metric. -/
  frame : MetricFrame 𝓘(ℝ, ℂ) (holedSurface c i) 2
  /-- The identification of a part of the cylinder with the part near the hole. -/
  map : OpenPartialHomeomorph (ℝ × FlatTorus 1) (holedSurface c i)
  mem_source (p : ℝ × FlatTorus 1) : p ∈ map.source ↔ -2 < ε * p.1
  apply_eq (t : ℝ) (y : EuclideanSpace ℝ (Fin 1)) : -2 < ε * t →
    (map (t, FlatTorus.proj y) : X) = (c.coord i).symm
      (Complex.exp (a * holeRadius (ε * t) - ε * (2 * Real.pi * y 0) * Complex.I))
  isIdentification : (unitTorus 1).cylinder.IsIdentification frame map

/-- The hole as an end, from the time zero on. -/
def HoledMetric.toEnd {c : BoundaryCoordinates X m} {i : Fin m} {a ε : ℝ} (S : HoledMetric c i a ε)
    (hε : ε * ε = 1) : MetricFrame.End (𝓡 1) S.frame where
  Slice := FlatTorus 1
  frame := unitTorus 1
  sign := ε
  sign_mul_self := hε
  map := S.map.restrOpen {p | 0 < ε * p.1} (isOpen_lt continuous_const (by fun_prop))
  mem_source_map p := by
    rw [OpenPartialHomeomorph.restrOpen_source, mem_inter_iff, S.mem_source]
    exact and_iff_right_of_imp fun h => (by norm_num : (-2 : ℝ) < 0).trans h
  isIdentification :=
    { contMDiffOn := S.isIdentification.contMDiffOn.mono inter_subset_left
      contMDiffOn_symm := S.isIdentification.contMDiffOn_symm.mono inter_subset_left
      mfderiv_frame := fun i p hp => S.isIdentification.mfderiv_frame i p hp.1 }

end FurtherProofs.InstantonKnot
