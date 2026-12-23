/-
The bordism between a three-manifold and the one that arises from it by cutting and gluing crosswise.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Oriented
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Crossing
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Parts

/-!
# Traces

A closed three-manifold `Y` is cut along two copies of a surface and glued again crosswise.  The join
of the cylinder over `Y` has the new manifold as its slice at time zero.  So its halves are bordisms
from `Y` to the new manifold and back.

## Main definitions

* `FurtherProofs.MonopoleKnot.IsDivision o a`: a three-manifold consists of framed slices.
* `FurtherProofs.MonopoleKnot.Trace o o' u Ψ`: the join with its slices near time zero.
* `FurtherProofs.MonopoleKnot.Trace.IsPast J a a' W`,
  `FurtherProofs.MonopoleKnot.Trace.IsFuture J a a' W`: the halves.
-/

open scoped Manifold ContDiff
open Set Manifold Function
open Manifold3 (realLine)

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot InstantonKnot.Join

variable {S Y Y' : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
  [IsManifold (𝓡 3) ∞ Y']

/-- The oriented three-manifold `Y` consists of the framed slices `N i`, by the maps `a i`. -/
structure IsDivision {m : ℕ} {N : Fin m → FramedSlice} (o : Manifold.Orientation (𝓡 3) Y)
    (a : ∀ i, (N i).Slice → Y) : Prop where
  isLocalDiffeomorph (i : Fin m) : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (a i)
  exists_isOriented (i : Fin m) : ∃ o', (N i).metric.IsOriented o' ∧ o'.Preserves o (a i)
  bijective : Bijective fun p : Σ i, (N i).Slice => a p.1 p.2

/-- The join of the cylinder over `Y` along the tubes that the collars `u` give, with a metric.  Near
time zero it is a cylinder over the new manifold `Y'`. -/
structure Trace (o : Manifold.Orientation (𝓡 3) Y) (o' : Manifold.Orientation (𝓡 3) Y')
    (u : (S ⊕ S) × ℝ → Y) (Ψ : Y ≃ Y') where
  /-- The four-manifold. -/
  Space : Type
  [topologicalSpace : TopologicalSpace Space]
  [chartedSpace : ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) Space]
  [isManifold : IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Space]
  [t2Space : T2Space Space]
  [sigmaCompactSpace : SigmaCompactSpace Space]
  /-- The orientation. -/
  orientation : Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 3)) Space
  /-- The complement of the slits. -/
  left : OpenPartialHomeomorph (ℝ × Y) Space
  /-- The double covering. -/
  right : OpenPartialHomeomorph (S × ℂ) Space
  /-- The time. -/
  time : Space → ℝ
  isCylinderJoin : IsCylinderJoin o orientation u left right time
  /-- The slices near time zero. -/
  neck : OpenPartialHomeomorph (ℝ × Y') Space
  source_neck : neck.source = Ioo (-1) 1 ×ˢ univ
  target_neck : neck.target = {z | |time z| < 1}
  contMDiffOn_neck : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ neck neck.source
  contMDiffOn_symm_neck :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ neck.symm neck.target
  preservesAt_neck : ∀ q ∈ neck.source, (realLine.prod o').PreservesAt orientation neck q
  time_neck : ∀ q ∈ neck.source, time (neck q) = q.1
  neck_apply (t : ℝ) (y : Y) : |t| < 1 → y ∉ range (fun p => u (p, 0)) → neck (t, Ψ y) = left (t, y)
  /-- A metric. -/
  frame : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) Space 4
  isOriented : frame.IsOriented orientation

namespace Trace

variable {o : Manifold.Orientation (𝓡 3) Y} {o' : Manifold.Orientation (𝓡 3) Y'}
  {u : (S ⊕ S) × ℝ → Y} {Ψ : Y ≃ Y'} (J : Trace o o' u Ψ)

instance : TopologicalSpace J.Space := J.topologicalSpace

instance : ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) J.Space := J.chartedSpace

instance : IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ J.Space := J.isManifold

instance : T2Space J.Space := J.t2Space

instance : SigmaCompactSpace J.Space := J.sigmaCompactSpace

variable {m n : ℕ} {N : Fin m → FramedSlice} {N' : Fin n → FramedSlice}
  (a : ∀ i, (N i).Slice → Y) (a' : ∀ i, (N' i).Slice → Y')

/-- The bordism `W` is the part with negative times. -/
def IsPast (W : Bordism N N') : Prop :=
  ∃ f, W.IsEmbedded J.frame {z | J.time z < 0}
    (fun i p => J.left (p.1 - far - 2, a i p.2))
    (fun i p => J.neck (-(1 + p.1)⁻¹ / 2, a' i p.2)) f

/-- The bordism `W` is the part with positive times. -/
def IsFuture (W : Bordism N' N) : Prop :=
  ∃ f, W.IsEmbedded J.frame {z | 0 < J.time z}
    (fun i p => J.neck ((1 - p.1)⁻¹ / 2, a' i p.2))
    (fun i p => J.left (p.1 + far + 2, a i p.2)) f

end Trace

end FurtherProofs.MonopoleKnot
