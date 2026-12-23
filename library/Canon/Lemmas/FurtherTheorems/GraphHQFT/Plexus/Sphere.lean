/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Filling
import Canon.Lemmas.DefectTQFT.HQFT.SphereCobordism
import Canon.FurtherTheorems.GraphHQFT.Plexus

/-!
# The sphere without a graph

The boundary of the 4-simplex presents the 3-sphere without a graph, for every map that sends its
vertices to the base point.

## Main definitions

* `FurtherTheory.GraphHQFT.SpherePlexus.cobordism`: the sphere with a map.
* `FurtherTheory.GraphHQFT.SpherePlexus.presentation`: its presentation.
-/

open DefectTQFT.SphereCobordism
open scoped Manifold

universe v'

noncomputable section

namespace FurtherTheory.GraphHQFT.SpherePlexus

variable {X : Type v'} [TopologicalSpace X] (x : X) (f : C(Sphere, X))

/-- The sphere with the map `f`. -/
def cobordism : HQFT.XCobordism.{0} X x 2 :=
  { xCobordism x with
    charMap := f
    charMap_basepoint₀ := fun e => Empty.elim e
    charMap_basepoint₁ := fun e => Empty.elim e }

variable {x f} (hf : ∀ v, f (triangulation.vertex v) = x)

/-- Its presentation. -/
def presentation : PlexusPresentation (GGraph.ofXCobordism (cobordism x f)) where
  boundary_eq := ModelWithCorners.Boundaryless.boundary_eq_empty (I := 𝓡∂ 3) (M := Sphere)
  T := triangulation
  isOfClass := isOfClass_triangulation
  sign := sign
  isFundamentalCycle := isFundamentalCycle x
  vertex_mem _ h := (RibbonGraph.support_empty _).le h
  edge e := (e.elim Fin.elim0 Fin.elim0 : Empty).elim
  vertex_back e := (e.elim Fin.elim0 Fin.elim0 : Empty).elim
  vertex_front e := (e.elim Fin.elim0 Fin.elim0 : Empty).elim
  coupon_pos c := c.elim0
  number l := l.1.elim0
  strip l := l.1.elim0
  isRow l := l.1.elim0
  strip_eq l := l.1.elim0
  map := ⟨_, rfl⟩
  map_vertex := hf
  point e := (e.elim Fin.elim0 Fin.elim0 : Empty).elim
  track e := (e.elim Fin.elim0 Fin.elim0 : Empty).elim
  track_map e := (e.elim Fin.elim0 Fin.elim0 : Empty).elim

end FurtherTheory.GraphHQFT.SpherePlexus
