/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.RimInvarianceFree

/-!
# Regions with triangles on their boundary and their state sums

A region lies in an oriented manifold of dimension three.  Triangles in the manifold cover its
boundary, and off a graph there are a map to a space and paths to the base point.  A system of
tetrahedra in the region whose free faces are the triangles gives a state sum, with a weight of
the labels and states on the triangles.

## Main definitions

* `FurtherTheorems.GraphHQFT.Region`: regions with triangles.
* `FurtherTheorems.GraphHQFT.Region.Model`: smooth models of a region.
* `FurtherTheorems.GraphHQFT.Region.IsProper`: the triangles are different and lie in the region.
* `FurtherTheorems.GraphHQFT.Region.IsRegular`: the triangles are a closed pattern on the boundary of
  a smooth model.
* `FurtherTheorems.GraphHQFT.Region.IsWeight`: weights of labels and states on the triangles.
* `FurtherTheorems.GraphHQFT.Region.System`: systems of tetrahedra in a region, and their sums.
* `FurtherTheorems.GraphHQFT.Region.sum`: the state sum of a region.
-/

open Function Set CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum DefectTQFT
  DefectTQFT.SurgeryHQFT FieldTheoryResults.RimSystem FieldTheoryResults.DeltaSurface AlgebraicTopology
open scoped Manifold ContDiff

universe w w' v' v₁ u₁

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable (X : Type v') [TopologicalSpace X] (x : X) in
/-- **A region with triangles**, in an oriented manifold of dimension three, with a map to `X` and
paths to the base point off a graph. -/
structure Region where
  /-- The manifold around the region. -/
  around : HQFT.Cobordism.{0} 2
  /-- The points of the region. -/
  carrier : Set around.W
  /-- The graph. -/
  graph : Set around.W
  /-- The map off the graph. -/
  map : C(↥graphᶜ, X)
  /-- The paths to the base point. -/
  path : ∀ q, Path (map q) x
  /-- The indices of the triangles. -/
  Index : Type
  /-- The triangles. -/
  face : Index → C(stdSimplex ℝ (Fin 3), around.W)

namespace Region

variable {X : Type v'} [TopologicalSpace X] {x : X} (P : Region X x)

/-- The union of the triangles. -/
def rim : Set P.around.W :=
  ⋃ i, range (P.face i)

/-- A triangle in the union of the triangles. -/
def rimFace (i : P.Index) : C(stdSimplex ℝ (Fin 3), P.rim) :=
  ⟨fun q => ⟨P.face i q, mem_iUnion.2 ⟨i, mem_range_self q⟩⟩,
    (P.face i).continuous.subtype_mk _⟩

/-- The points that a map into the manifold sends off the graph. -/
def free {Y : Type} [TopologicalSpace Y] (f : C(Y, P.around.W)) : Set Y :=
  f ⁻¹' P.graphᶜ

/-- A map into the manifold where it misses the graph. -/
def freeMap {Y : Type} [TopologicalSpace Y] (f : C(Y, P.around.W)) : C(P.free f, ↥P.graphᶜ) :=
  ⟨fun y => ⟨f y.1, y.2⟩, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- **A smooth model of a region**: a cobordism without outgoing end, embedded as the region with
its boundary on the triangles, with its orientation, which is read in local homology. -/
structure Model where
  /-- The cobordism. -/
  cob : HQFT.Cobordism.{0} 2
  isEmpty_out : IsEmpty cob.base₁.M
  /-- The embedding. -/
  place : C(cob.W, P.around.W)
  injective_place : Injective place
  range_place : range place = P.carrier
  image_boundary : place '' (𝓡∂ (2 + 1)).boundary cob.W = P.rim
  isLocalCycleAt_iff : ∀ w, (𝓡∂ (2 + 1)).IsInteriorPoint w → ∀ c : singularChain cob.W 3,
    Manifold.IsLocalCycleAt cob.orientation.toOrientation c w ↔
      Manifold.IsLocalCycleAt P.around.orientation.toOrientation (singularChainPush 3 place c)
        (place w)

/-- The triangles are different and lie in the region. -/
structure IsProper : Prop where
  rim_subset : P.rim ⊆ P.carrier
  injective_face : Injective P.face

variable {P} in
theorem IsProper.face_mem (hP : P.IsProper) (i : P.Index) (q : stdSimplex ℝ (Fin 3)) :
    P.face i q ∈ P.carrier :=
  hP.rim_subset (mem_iUnion.2 ⟨i, mem_range_self q⟩)

/-- **A regular region**: it has a smooth model, the triangles are a closed pattern on its
boundary, and the graph meets it in the triangles only, away from their vertices. -/
structure IsRegular : Prop where
  nonempty_model : Nonempty P.Model
  isClosedPattern : ∃ (n : ℕ) (e : Fin n ≃ P.Index) (positive : Fin n → Bool)
    (mate : Fin n × Fin 3 → Fin n × Fin 3),
    IsClosedPattern (fun i => P.rimFace (e i)) positive mate
  inner_subset : P.carrier \ P.rim ⊆ (𝓡∂ (2 + 1)).interior P.around.W
  isOpen_inner : IsOpen (P.carrier \ P.rim)
  graph_inter_subset : P.graph ∩ P.carrier ⊆ P.rim
  vertex_notMem : ∀ i l, P.face i (stdSimplex.vertex l) ∉ P.graph

variable {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)

/-- **A system of tetrahedra in a region**: glued, on a space embedded as the region, with the
orientation of the manifold around and the triangles as free faces.  The degrees of paths are those
of the map off the graph, up to a gauge that is one at the vertices of the triangles. -/
structure System where
  /-- The space of the system. -/
  Space : Type
  [topologicalSpace : TopologicalSpace Space]
  /-- The embedding. -/
  place : C(Space, P.around.W)
  isEmbedding : Topology.IsEmbedding place
  range_place : range place = P.carrier
  /-- The system, with free faces over the triangles. -/
  system : TetraSystem Space (place ⁻¹' P.rim)
  isGlued : system.IsGlued
  isLocalCycleAt : ∀ z, place z ∉ P.rim → Manifold.IsLocalCycleAt
    P.around.orientation.toOrientation (singularChainPush 3 place system.chain) (place z)
  mem_freeFaces : ∀ f, f ∈ FieldTheoryResults.Orbifold.freeFaces system ↔
    ∃ i, ∀ q, place (f q) = P.face i q
  /-- The degrees of paths. -/
  degree : PathDegree Space G
  /-- The gauge. -/
  gauge : Space → G
  gauge_vertex : ∀ z i l, place z = P.face i (stdSimplex.vertex l) → gauge z = 1
  degree_free : ∀ {a b : P.free place} (p : Path a b), degree.deg (p.map continuous_subtype_val) =
    (gauge a)⁻¹ * (pathsDegree φ P.map P.path).deg (p.map (P.freeMap place).continuous) * gauge b

instance (S : P.System φ) : TopologicalSpace S.Space :=
  S.topologicalSpace

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C} (R : Reps k γ)
  [Nonempty R.Label]

/-- **A weight of labels and states** on the triangles of a region: it sees the labels at the
middles of their sides and the states at their barycentres only. -/
def IsWeight (Ψ : (P.around.W → R.Label) → (P.around.W → ℕ) → k) : Prop :=
  ∀ ⦃χ χ' s s'⦄, (∀ i m, χ (P.face i (sideMiddlePoint m)) = χ' (P.face i (sideMiddlePoint m))) →
    (∀ i, s (P.face i stdSimplex.barycenter) = s' (P.face i stdSimplex.barycenter)) →
      Ψ χ s = Ψ χ' s'

variable {P φ} in
/-- **The state sum of a system in a region**, with a weight of labels and states. -/
def System.value (S : P.System φ) (Ψ : (P.around.W → R.Label) → (P.around.W → ℕ) → k) : k :=
  systemSumWith S.degree S.system R.gp R.gn R.labelsOfDegree
    (fun a b e => Finset.range (R.rank a b e)) R.weight (PivotalCategoryB.categoryDim k (R.S 1))
    fun χ s => Ψ (extend S.place χ fun _ => Classical.arbitrary R.Label)
      (extend S.place s fun _ => 0)

open scoped Classical in
/-- **The state sum of a region** with a weight of labels and states: that of any system in it. -/
def sum (Ψ : (P.around.W → R.Label) → (P.around.W → ℕ) → k) : k :=
  if h : Nonempty (P.System φ) then h.some.value R Ψ else 0

end Region

end FurtherTheorems.GraphHQFT

end
