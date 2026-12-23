/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Canon.Triangulation.TwistedBoundary
import Mathlib.Topology.Homotopy.Path

/-!
# Holonomies of a map along the edges of a triangulation

A map `g` into a pointed space `(X, x)` with an identification `φ` of its fundamental group with
`G` gives every path of the source a holonomy in `G` once paths to `x` are chosen at the images
of its ends.  With such paths at the vertices of a triangulation the edge from `u` to `v` gets
the degree `HQFT.StateSum.edgeDegree`, the inverse of the holonomy.  Two maps that agree on a
set have the same holonomy relative to it (`HQFT.StateSum.SameHolonomy`) if a family of paths
between their values, trivial on the set, intertwines their effects on paths; maps that are
homotopic relative to the set are of this kind.
-/

noncomputable section

namespace HQFT.StateSum

variable {X : Type*} [TopologicalSpace X] {x : X} {G : Type*} [Group G]
  {M : Type*} [TopologicalSpace M]

/-- The holonomy of `g` along a path `p`, closed up at `x` by paths from the images of the ends. -/
def holonomy (φ : FundamentalGroup.Concat X x ≃* G) (g : C(M, X)) {u v : M}
    (γu : Path (g u) x) (γv : Path (g v) x) (p : Path u v) : G :=
  φ (FundamentalGroup.Concat.mk ((γu.symm.trans (p.map g.continuous)).trans γv))

open Classical in
/-- The degree of the pair `(u, v)` of vertices: the inverse of the holonomy of the edge from `u`
to `v`, and one if the two span no face. -/
def edgeDegree (φ : FundamentalGroup.Concat X x ≃* G) (T : TriangulationB M) (g : C(M, X))
    (γ : ∀ v, Path (g (T.vertex v)) x) (u v : Fin T.numVertices) : G :=
  if h : {u, v} ∈ T.complex.faces then (holonomy φ g (γ u) (γ v) (T.edgePath h))⁻¹ else 1

/-- The maps `g` and `g'` have the same holonomy relative to the set `A`: there are paths from
the values of `g` to those of `g'`, null-homotopic on `A`, that carry the image under `g` of
every path to its image under `g'`. -/
def SameHolonomy (A : Set M) (g g' : C(M, X)) : Prop :=
  ∃ δ : ∀ m, Path (g m) (g' m),
    (∀ m ∈ A, ∃ h : g' m = g m, ((δ m).cast rfl h.symm).Homotopic (Path.refl (g m))) ∧
      ∀ (a b : M) (p : Path a b),
        ((p.map g.continuous).trans (δ b)).Homotopic ((δ a).trans (p.map g'.continuous))

end HQFT.StateSum

end
