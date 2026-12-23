/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.Filling
import Canon.Lemmas.SimplicialComplex.CollarCylinder

/-!
# The collar of a marked surface

The collar of a marked surface is the cone cylinder over its triangulation with the triangulation
itself at the top.  Its value is the matrix from the colourings of the bottom to those of the top
that the state sum gives; the edges of the top keep the dimensions of their labels, those of the
bottom do not, and every vertex off the bottom takes one inverse dimension of the neutral
component, as for a filling with the bottom as incoming base.  The orientation is the one of the
product with the interval: a triangle of the bottom continues inward to a positive tetrahedron of
the state sum when it is negative on the surface.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex
open scoped Manifold

universe u w w' v₁ u₁ v'

noncomputable section

namespace HQFT.StateSum

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {X : Type v'} [TopologicalSpace X] {x : X} {M : XManifold.{u} X x 2}
  (φ : FundamentalGroup.Concat X x ≃* G) (R : Reps k γ) (m : Mark x M)

/-- The ordered triangles of a marked surface whose order is negative on the surface, for signs
whose chain is a fundamental cycle. -/
def Mark.negativeTriangles : Set (Fin 3 → Fin m.T.numVertices) :=
  {p | ∃ ε : m.T.Simplex 2 → ℤˣ,
    Manifold.IsFundamentalCycle M.orientation.toOrientation (m.T.signedChain ε) ∧
      ∃ (s : m.T.Simplex 2) (π : Equiv.Perm (Fin 3)),
        p = s.vertex ∘ π ∧ Equiv.Perm.sign π = -ε s}

/-- The complex of the collar of a marked surface. -/
def Mark.collarComplex : PreAbstractSimplicialComplex
    (CollarVertex (Fin m.T.numVertices) (Fin m.T.numVertices)) :=
  collar m.T.complex.toPreAbstractSimplicialComplex m.T.complex.faces singleton id

/-- The degree of a pair of vertices of the collar: that of their feet, one if these agree. -/
def Mark.collarDeg (a b : CollarVertex (Fin m.T.numVertices) (Fin m.T.numVertices)) : G :=
  if a.foot = b.foot then 1 else m.deg φ a.foot b.foot

open Classical in
/-- The weights of the labels on the edges of the collar for colourings of its two ends. -/
def Mark.collarEdgeWeight (c₀ c₁ : m.Col φ R)
    (a b : CollarVertex (Fin m.T.numVertices) (Fin m.T.numVertices)) : R.Label → k :=
  Function.extend
    (fun e : m.T.complex.toPreAbstractSimplicialComplex.OrdEdge =>
      (CollarVertex.bottom e.1.1, CollarVertex.bottom e.1.2))
    (fun e j => if j = m.label φ R c₀.1 e then 1 else 0)
    (Function.extend
      (fun e : m.T.complex.toPreAbstractSimplicialComplex.OrdEdge =>
        (CollarVertex.top e.1.1, CollarVertex.top e.1.2))
      (fun e j => if j = m.label φ R c₁.1 e then R.weight j else 0)
      (fun p j => if j.1 = m.collarDeg φ p.1 p.2 then R.weight j else 0)) (a, b)

open Classical in
/-- The weights of the states on the triangles of the collar for colourings of its two ends. -/
def Mark.collarTriangleWeight (c₀ c₁ : m.Col φ R)
    (a b c : CollarVertex (Fin m.T.numVertices) (Fin m.T.numVertices)) : ℕ → k :=
  Function.extend
    (fun t : m.T.complex.toPreAbstractSimplicialComplex.OrdTriangle =>
      (CollarVertex.bottom t.1.1, CollarVertex.bottom t.1.2.1, CollarVertex.bottom t.1.2.2))
    (fun t i => if i = (c₀.2 t : ℕ) then 1 else 0)
    (Function.extend
      (fun t : m.T.complex.toPreAbstractSimplicialComplex.OrdTriangle =>
        (CollarVertex.top t.1.1, CollarVertex.top t.1.2.1, CollarVertex.top t.1.2.2))
      (fun t i => if i = (c₁.2 t : ℕ) then 1 else 0)
      (fun _ _ => 1)) (a, b, c)

/-- The value of the collar of a marked surface, with the bottom as incoming end. -/
def Mark.collarValue : Matrix (m.Col φ R) (m.Col φ R) k := fun c₁ c₀ =>
  (PivotalCategoryB.categoryDim k (R.S 1))⁻¹ ^
      (m.T.numVertices + m.T.complex.faces.ncard) *
    _root_.StateSum.positionalSum R.gp R.gn ∅ (m.collarEdgeWeight φ R c₀ c₁)
      (m.collarTriangleWeight φ R c₀ c₁) m.collarComplex
      (collarOrderings id m.negativeTriangles)

end HQFT.StateSum

end
