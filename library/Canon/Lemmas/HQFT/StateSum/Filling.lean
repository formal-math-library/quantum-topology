/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum
import Canon.EulerStructure.Canonical
import Canon.Lemmas.HQFT.StateSum.Holonomy
import Canon.Lemmas.HQFT.StateSum.Labels
import Canon.Lemmas.StateSum.Graded.Positional
import Canon.Lemmas.Triangulation.SignedChain

/-!
# Marked surfaces, fillings and their state sums

A mark of an X-surface is a `C¹` triangulation with paths to the base point at the images of its
vertices; it has a finite set of colourings.  A filling of an X-cobordism between marked bases is
a `C¹` triangulation with signs and paths that extends the marks.  Its value is the matrix whose
entry at a colouring of either base is the state sum with these colours frozen: the outgoing
edges keep the dimensions of their labels, the incoming ones do not, and the inverse dimension
of the neutral component is taken once for every vertex outside the incoming base, so that
gluing is the product of matrices.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex
open scoped Manifold

universe u w w' v₁ u₁ v'

noncomputable section

namespace HQFT.StateSum

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {X : Type v'} [TopologicalSpace X] {x : X}

variable (x) in
/-- A mark of an X-surface: a `C¹` triangulation and paths to the base point at the images of
its vertices. -/
structure Mark (M : XManifold.{u} X x 2) where
  /-- The triangulation. -/
  T : TriangulationB M.M
  isOfClass : T.IsOfClass (𝓡 2) 1
  /-- The paths at the vertices. -/
  path : ∀ v, Path (M.charMap (T.vertex v)) x

variable {M : XManifold.{u} X x 2} (φ : FundamentalGroup.Concat X x ≃* G) (R : Reps k γ)

/-- The degree of a pair of vertices of a marked surface. -/
def Mark.deg (m : Mark x M) (u v : Fin m.T.numVertices) : G :=
  edgeDegree φ m.T M.charMap m.path u v

/-- A labelling of the edges of a marked surface by representatives of their degrees. -/
abbrev Mark.EdgeColouring (m : Mark x M) : Type :=
  ∀ e : m.T.complex.toPreAbstractSimplicialComplex.OrdEdge, Fin (R.n (m.deg φ e.1.1 e.1.2))

/-- The label of an edge in a labelling. -/
def Mark.label (m : Mark x M) (ℓ : m.EdgeColouring φ R)
    (e : m.T.complex.toPreAbstractSimplicialComplex.OrdEdge) : R.Label :=
  ⟨m.deg φ e.1.1 e.1.2, ℓ e⟩

/-- A colouring of a marked surface: representatives of the degrees of the edges and a state of
every triangle. -/
abbrev Mark.Col (m : Mark x M) : Type :=
  Σ ℓ : m.EdgeColouring φ R, ∀ t : m.T.complex.toPreAbstractSimplicialComplex.OrdTriangle,
    Fin (R.rank (m.label φ R ℓ t.edge0) (m.label φ R ℓ t.edge1) (m.label φ R ℓ t.edge2))

/-- A marked surface has finitely many colourings. -/
instance Mark.fintypeCol (m : Mark x M) : Fintype (m.Col φ R) := by
  have : Finite m.T.complex.toPreAbstractSimplicialComplex.OrdEdge :=
    Subtype.finite
  have : Finite m.T.complex.toPreAbstractSimplicialComplex.OrdTriangle :=
    Subtype.finite
  exact Fintype.ofFinite _

/-- A filling of an X-cobordism between marked bases: a `C¹` triangulation with signs whose
chain is a fundamental cycle, containing the triangulations of the bases with the same order on
every edge, and paths at its vertices that extend those of the marks up to homotopy. -/
structure Filling (W : XCobordism.{u} X x 2) (m₀ : Mark x W.xBase₀) (m₁ : Mark x W.xBase₁) where
  /-- The triangulation. -/
  T : TriangulationB W.W
  isOfClass : T.IsOfClass (𝓡∂ 3) 1
  /-- The signs of the tetrahedra. -/
  sign : T.Simplex 3 → ℤˣ
  isFundamentalCycle :
    Manifold.IsFundamentalCycle W.orientation.toOrientation (T.signedChain sign)
  /-- The vertices of the incoming base. -/
  ι₀ : Fin m₀.T.numVertices → Fin T.numVertices
  /-- The vertices of the outgoing base. -/
  ι₁ : Fin m₁.T.numVertices → Fin T.numVertices
  injective₀ : Function.Injective ι₀
  injective₁ : Function.Injective ι₁
  lt₀ : ∀ u v, u < v → {u, v} ∈ m₀.T.faces → ι₀ u < ι₀ v
  lt₁ : ∀ u v, u < v → {u, v} ∈ m₁.T.faces → ι₁ u < ι₁ v
  mem₀ : ∀ s ∈ m₀.T.faces, s.image ι₀ ∈ T.faces
  mem₁ : ∀ s ∈ m₁.T.faces, s.image ι₁ ∈ T.faces
  apply₀ : ∀ (y : m₀.T.complex.stdRealization) (y' : T.complex.stdRealization),
    (∀ v, (y' : Fin T.numVertices → ℝ) (ι₀ v) = (y : Fin m₀.T.numVertices → ℝ) v) →
      T.toHomeomorph y' = W.incl₀ (m₀.T.toHomeomorph y)
  apply₁ : ∀ (y : m₁.T.complex.stdRealization) (y' : T.complex.stdRealization),
    (∀ v, (y' : Fin T.numVertices → ℝ) (ι₁ v) = (y : Fin m₁.T.numVertices → ℝ) v) →
      T.toHomeomorph y' = W.incl₁ (m₁.T.toHomeomorph y)
  /-- The paths at the vertices. -/
  path : ∀ v, Path (W.charMap (T.vertex v)) x
  path₀ : ∀ v, ∃ h : W.xBase₀.charMap (m₀.T.vertex v) = W.charMap (T.vertex (ι₀ v)),
    ((path (ι₀ v)).cast h rfl).Homotopic (m₀.path v)
  path₁ : ∀ v, ∃ h : W.xBase₁.charMap (m₁.T.vertex v) = W.charMap (T.vertex (ι₁ v)),
    ((path (ι₁ v)).cast h rfl).Homotopic (m₁.path v)

namespace Filling

variable {W : XCobordism.{u} X x 2} {m₀ : Mark x W.xBase₀} {m₁ : Mark x W.xBase₁}
  (F : Filling W m₀ m₁)

/-- The degree of a pair of vertices of a filling. -/
def deg (u v : Fin F.T.numVertices) : G :=
  edgeDegree φ F.T W.charMap F.path u v

open Classical in
/-- The weights of the labels by position: on an edge of either base the label of the colouring,
with weight one at the incoming and the dimension at the outgoing base; elsewhere the labels of
the degree of the edge, with their dimensions. -/
def edgeWeight (c₀ : m₀.Col φ R) (c₁ : m₁.Col φ R) (u v : Fin F.T.numVertices) :
    R.Label → k :=
  Function.extend
    (fun e : m₀.T.complex.toPreAbstractSimplicialComplex.OrdEdge => (F.ι₀ e.1.1, F.ι₀ e.1.2))
    (fun e j => if j = m₀.label φ R c₀.1 e then 1 else 0)
    (Function.extend
      (fun e : m₁.T.complex.toPreAbstractSimplicialComplex.OrdEdge => (F.ι₁ e.1.1, F.ι₁ e.1.2))
      (fun e j => if j = m₁.label φ R c₁.1 e then R.weight j else 0)
      (fun p j => if j.1 = F.deg φ p.1 p.2 then R.weight j else 0)) (u, v)

open Classical in
/-- The weights of the states by position: on a triangle of either base the state of the
colouring, elsewhere one. -/
def triangleWeight (c₀ : m₀.Col φ R) (c₁ : m₁.Col φ R) (a b c : Fin F.T.numVertices) : ℕ → k :=
  Function.extend
    (fun t : m₀.T.complex.toPreAbstractSimplicialComplex.OrdTriangle =>
      (F.ι₀ t.1.1, F.ι₀ t.1.2.1, F.ι₀ t.1.2.2))
    (fun t i => if i = (c₀.2 t : ℕ) then 1 else 0)
    (Function.extend
      (fun t : m₁.T.complex.toPreAbstractSimplicialComplex.OrdTriangle =>
        (F.ι₁ t.1.1, F.ι₁ t.1.2.1, F.ι₁ t.1.2.2))
      (fun t i => if i = (c₁.2 t : ℕ) then 1 else 0)
      (fun _ _ => 1)) (a, b, c)

/-- The value of a filling, a matrix from the colourings of the incoming base to those of the
outgoing base.  The tetrahedra have the signs opposite to those of the filling, as in the closed
state sum `HQFT.gradedStateSum`. -/
def value : Matrix (m₁.Col φ R) (m₀.Col φ R) k := fun c₁ c₀ =>
  (PivotalCategoryB.categoryDim k (R.S 1))⁻¹ ^ (F.T.numVertices - m₀.T.numVertices) *
    _root_.StateSum.positionalSum R.gp R.gn ∅ (F.edgeWeight φ R c₀ c₁)
      (F.triangleWeight φ R c₀ c₁) F.T.complex.toPreAbstractSimplicialComplex
      (F.T.signedOrderings fun s => -F.sign s)

end Filling

end HQFT.StateSum

end
