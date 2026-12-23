/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.TopPart

/-!
# Webs with fewer points on the edges of a triangulation

The webs with the highest states are filtered by the number of their points on the edges of a
triangulation.

## Main definitions

* `FurtherTheorems.SLnInjective.fewerPoints`: the span of the webs with fewer points.
* `FurtherTheorems.SLnInjective.strandNumber`: the number of points for given directions at all sides.
-/

open scoped Manifold ContDiff
open Skein

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {F : Type*} [Fintype F]

/-- The span of the classes of the webs with the highest states that are transverse to the interior
edges and have fewer than `k` points on the sides of the faces. -/
def fewerPoints (n : ℕ) {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] {E : Type*} (o : Manifold.Orientation (𝓡∂ 2) S) {R : Type*} [CommRing R]
    (v : Rˣ) (lam : Surface.IdealTriangulation S F E) (k : ℕ) :
    Submodule R (StatedSLnSkein n o R v) :=
  Submodule.span R (StatedSLnSkein.mk o R v ''
    {W | W.IsTransverse lam.interiorEdgeSet ∧ HasHighestStates W ∧ sidePoints lam W < k})

/-- The number of points on the sides of the faces of a web which has the directions `w f k` at the
side `k` of the face `f`. -/
def strandNumber (w : F → Fin 3 → List Bool) : ℕ :=
  ∑ f, ∑ k, (w f k).length

end FurtherTheorems.SLnInjective
